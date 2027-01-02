{-# LANGUAGE GADTs           #-}
{-# LANGUAGE RankNTypes      #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}

-- | Load a dense sequence of declarations in order. Plan the whole
-- reservation once. Resolve the type and body of an ordinary declaration
-- before calling 'withNext'. For a mutually visible group, use 'withGroup'
-- and choose which fields can refer to the new names.
module Control.Monad.Free.Foil.Relocation (
  Plan, plan, Prefix, initial, prefixScope,
  Problem (..), resolve, withNext, withGroup,
  relocateTerm,
) where

import           Data.Bitraversable                (Bitraversable, bitraverse)
import qualified Data.IntSet                       as IntSet
import           Data.Type.Equality                ((:~:) (Refl))
import           Unsafe.Coerce                     (unsafeCoerce)
import           Data.List                         (find, foldl')
import           Data.Map                          (Map)
import qualified Data.Map.Strict                   as Map

import           Control.Monad.Foil
import           Control.Monad.Foil.Blocks         (ExtWithin, emptyReservations,
                                                    reserveRanges, withExtendScopeRange)
import           Control.Monad.Foil.Internal       (FreshBinder (UnsafeFreshBinder),
                                                    FreshPattern (UnsafeFreshPattern),
                                                    Name (UnsafeName), NameBinders (UnsafeNameBinders))
import           Control.Monad.Free.Foil           (AST (..), ScopedAST (..))
import           Control.Monad.Free.Foil.Artifact

-- | A checked reservation and the imported names in the base scope.
--
-- @since 0.7.0
newtype Plan c = Plan (Prefix c)
type role Plan nominal

-- | The imports and the initial segment of the unit allocated so far.
--
-- @since 0.7.0
data Prefix n = Prefix
  { currentScope :: Scope n
  , layout      :: StoredLayout
  , destination :: RawName
  , count       :: !Int
  , used        :: !Int
  , referenced  :: IntSet.IntSet
  , visible     :: Map RawName (Name n)
  }
type role Prefix nominal

-- | The scope in which references can be resolved.
--
-- @since 0.7.0
prefixScope :: Prefix n -> Scope n
prefixScope = currentScope

-- | Check the stored layout and the entire destination, including unused
-- space. Resolve imported keys in the loading world. The caller checks
-- dependency versions and disjointness from other pending reservations.
--
-- @since 0.7.0
plan
  :: Ord key
  => Scope c -> StoredLayout -> Int -> NameRange
  -> Map RawName key      -- ^ References in the artifact.
  -> Map key (Name c)     -- ^ Imported declarations in the loading world.
  -> Either (ArtifactError key) (Plan c)
plan scope stored size target table globals = do
  checkStoredLayout stored table size
  let locals = storedLocals stored
      external i _ = not (nameRangeContains (storedConstants stored) i)
      imported key = case Map.lookup key globals of
        Nothing -> Left (UnknownConstant key)
        Just x
          | nameRangeContains locals (nameId x) -> Left (ConstantAmongLocals key (nameId x))
          | otherwise -> Right x
  case reserveRanges scope emptyReservations [target] of
    Left _ -> Left (UnavailableDestination target)
    Right _
      | nameRangeSize target < toInteger size -> Left (UnavailableDestination target)
      | nameRangesOverlap target locals -> Left (OverlappingRegions target locals)
      | otherwise -> do
          imports <- traverse imported (Map.filterWithKey external table)
          let refs = IntSet.fromDistinctAscList (Map.keys table)
          pure (Plan (Prefix scope stored (nameRangeLo target) size 0 refs imports))

-- | Before the first declaration only imported names are available.
--
-- @since 0.7.0
initial :: Plan c -> Prefix c
initial (Plan p) = p

-- | An unavailable reference, invalid group size or misplaced binder.
--
-- @since 0.7.0
data Problem
  = NotYet RawName
  | Unknown RawName
  | InvalidGroupSize Int
  | LocalOutsideRange RawName
  deriving (Eq, Show)

-- | Resolve a stored constant in the current prefix, even when its id
-- stays unchanged. For example, in @x = p@ followed by @y = x@ the
-- imported @p@ is available initially, and @x@ only after the first step.
--
-- @since 0.7.0
resolve :: Prefix n -> RawName -> Either Problem (Name n)
resolve p i = case Map.lookup i (visible p) of
  Just name -> Right name
  Nothing
    | nameRangeContains (storedConstants (layout p)) i -> Left (NotYet i)
    | otherwise -> Left (Unknown i)

-- | Introduce one declaration. The continuation sees its fresh binder,
-- the extension by that name and the new prefix.
--
-- @since 0.7.0
withNext
  :: Distinct n => Prefix n
  -> (forall l. DExt n l => FreshBinder n l -> ExtWithin n l -> Prefix l -> r)
  -> Either Problem r
withNext p k = do
  result <- withGroup 1 p $ \fresh ext next ->
    case patternOf fresh of
      NameBinderListCons b NameBinderListEmpty -> Right (k (UnsafeFreshBinder b) ext next)
      _ -> Left (InvalidGroupSize 1)
  result

-- | Introduce a nonempty group in declaration order. The extension covers
-- exactly the newly allocated interval. For linking, retain the original
-- reservation too, including its unused suffix.
--
-- @since 0.7.0
withGroup
  :: Distinct n => Int -> Prefix n
  -> (forall l. DExt n l => FreshPattern NameBinderList n l -> ExtWithin n l -> Prefix l -> r)
  -> Either Problem r
withGroup size p k
  | size <= 0 || size > count p - used p = Left (InvalidGroupSize size)
  | otherwise =
      -- Both endpoints fit by the capacity check in plan. The bulk
      -- allocator checks freshness and introduces consecutive binders.
      maybe (Left (InvalidGroupSize size)) Right $
        withExtendScopeRange (prefixScope p) interval size $ \scope bs ext ->
          let add names x = Map.insert (start + (nameId x - first)) x names
              names' = foldl' add (sink1 (visible p)) (namesOfPattern bs)
              next = p { currentScope = scope, used = used p + size, visible = names' }
           in k (UnsafeFreshPattern bs) ext next
  where
    first = destination p + used p
    start = nameRangeLo (storedConstants (layout p)) + used p
    interval = NameRange first (first + (size - 1))

-- | Relocate a decoded term into the chosen prefix. Every free occurrence
-- must be recorded in the reference table and available at this point,
-- even when all ids stay unchanged. A local occurrence must be bound on
-- the path to it. An id in the locals range alone does not suffice.
--
-- Patterns are copied, so they cannot contain scoped payloads. The
-- signature must traverse every child and the pattern must report every
-- binder. The client still checks the meaning and types of declarations.
--
-- @since 0.7.0
relocateTerm
  :: forall binder sig old n.
     (Bitraversable sig, HasNameBinders binder, Payload binder ~ NoPayload)
  => Prefix n -> AST binder sig old -> Either Problem (AST binder sig n)
relocateTerm p = walk IntSet.empty
  where
    locals = storedLocals (layout p)

    -- The output scope consists of the prefix and exactly the binders
    -- on this path. Planning excludes every target from the locals range.
    walk :: IntSet.IntSet -> AST binder sig i -> Either Problem (AST binder sig o)
    walk bound (Var x)
      | IntSet.member i bound = Right (Var (UnsafeName i))
      | otherwise = do
          y <- resolve p i
          if IntSet.member i (referenced p)
            then Right (Var (UnsafeName (nameId y)))
            else Left (Unknown i)
      where
        i = nameId x
    walk bound (Node node) = Node <$> bitraverse (scoped bound) (walk bound) node

    scoped :: IntSet.IntSet -> ScopedAST binder sig i -> Either Problem (ScopedAST binder sig o)
    scoped bound (ScopedAST pat body) =
      let UnsafeNameBinders ids = getNameBinders pat
       in case find (not . nameRangeContains locals) (IntSet.toList ids) of
            Just i -> Left (LocalOutsideRange i)
            -- The same payload-free pattern binds the same ids in the
            -- output. Only its scope indices change.
            Nothing -> ScopedAST (copy Refl pat) <$> walk (IntSet.union ids bound) body

    copy :: Payload binder :~: NoPayload -> binder i l -> binder o k
    copy Refl = unsafeCoerce
