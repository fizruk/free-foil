{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE KindSignatures  #-}
{-# LANGUAGE MonoLocalBinds  #-}
{-# LANGUAGE RankNTypes      #-}
{-# LANGUAGE RoleAnnotations #-}

-- | Restrict a value to a smaller scope with 'restrictTo' or 'restrictToAll'.
-- For example, restricting @f x x@ to the scope of @f@ fails with @x@.
-- Restricting it to the empty scope reports either name or both, respectively.
--
-- @since 0.7.0
module Control.Monad.Foil.Restriction
  ( Restrictable (..)
  , restrictTo
  , restrictToAll
  , Target
  , project
  , scopeOf
  ) where

import qualified Data.IntSet as IntSet

import Control.Monad.Foil.Internal
  ( DExt, Name (UnsafeName), NameSet (UnsafeNameSet), S, Scope (UnsafeScope)
  , emptyNameSet, nameId, nameSetInsert, nameSetMember, nameSetSingleton
  , nameSetToList, scopeToNameSet, sink
  )

-- | A choice of visible names from scope @l@, represented in scope @n@.
-- Inside @λx₀. x₀@ in the scope of @a₀@, selecting id 0 selects @x₀@.
-- A target gives no evidence that weakening an outer reference is safe.
--
-- @since 0.7.0
data Target (n :: S) l = Target (NameSet l)
type role Target nominal nominal

-- | The scope in which to rebuild the value.
--
-- @since 0.7.0
scopeOf :: Target n l -> Scope n
scopeOf (Target (UnsafeNameSet kept)) = UnsafeScope kept

-- | Keep the name if it is visible in the target. Otherwise return the
-- missing name in the source scope.
--
-- @since 0.7.0
project :: Target n l -> Name l -> Either (Name l) (Name n)
project (Target kept) x
  | nameSetMember x kept = Right (UnsafeName (nameId x))
  | otherwise = Left x

-- | Restriction succeeds exactly when the target contains every name
-- required by the retained representation. This set of names must be
-- independent of the target. Both methods must agree on
-- success and preserve the value up to the instance's documented changes.
-- For example, a disposable cache may be dropped if it mentions a missing
-- name. Its contents then contribute nothing to 'supportOf'.
--
-- Implement either method. For instance, a list of occurrences can stop
-- at the first missing name.
--
-- > newtype Uses n = Uses [Name n]
-- > instance Restrictable Uses where
-- >   restrictOne t (Uses xs) = Uses <$> traverse (project t) xs
--
-- @since 0.7.0
class Restrictable e where
  -- | Report any one of the missing names. The default chooses a member
  -- of the failure set from 'restrictAll'.
  --
  -- @since 0.7.0
  restrictOne :: Target n l -> e l -> Either (Name l) (e n)
  restrictOne t x = case restrictAll t x of
    Right y -> Right y
    Left missing -> case nameSetToList missing of
      a : _ -> Left a
      [] -> error "restrictAll reported an empty failure set"

  -- | Report exactly the required names missing from the target.
  -- With @k@ missing names the default calls 'restrictOne' @k + 1@ times,
  -- adding one missing name to the target on each retry.
  --
  -- @since 0.7.0
  restrictAll :: Target n l -> e l -> Either (NameSet l) (e n)
  restrictAll t@(Target original) x = case restrictOne t x of
    Right y -> Right y
    Left a -> Left (retry original emptyNameSet a)
    where
      retry kept missing a
        | nameSetMember a kept = error "restrictOne reported a retained name"
        | otherwise =
            let kept' = nameSetInsert a kept
                missing' = nameSetInsert a missing
            in withSelected kept' $ \next -> case restrictOne next x of
              Right _ -> missing'
              Left b -> retry kept' missing' b

  -- | Exactly the free names required by the retained representation.
  -- The default asks which names are missing from the empty target.
  -- This works even under a stored binder that shadows an outer name.
  --
  -- @since 0.7.0
  supportOf :: e l -> NameSet l
  supportOf x = withSelected emptyNameSet $ \t ->
    either id (const emptyNameSet) (restrictAll t x)

  {-# MINIMAL restrictOne | restrictAll #-}

-- Each retry has its own scope index. Only the missing names can escape.
withSelected :: NameSet l -> (forall n. Target n l -> r) -> r
withSelected kept k = k (Target kept)

active :: DExt n l => Scope n -> Target n l
active s = Target (sink (scopeToNameSet s))

-- | Restrict to a smaller scope or report one missing name.
--
-- @since 0.7.0
restrictTo :: (Restrictable e, DExt n l) => Scope n -> e l -> Either (Name l) (e n)
restrictTo s = restrictOne (active s)

-- | Restrict to a smaller scope or report all missing names.
--
-- @since 0.7.0
restrictToAll :: (Restrictable e, DExt n l) => Scope n -> e l -> Either (NameSet l) (e n)
restrictToAll s = restrictAll (active s)

-- | @since 0.7.0
instance Restrictable Name where
  restrictOne = project
  supportOf = nameSetSingleton

-- | A set requires all of its members. Report the difference from the
-- target in one step and keep the original set on success.
--
-- @since 0.7.0
instance Restrictable NameSet where
  restrictAll (Target (UnsafeNameSet kept)) (UnsafeNameSet used)
    | IntSet.null missing = Right (UnsafeNameSet used)
    | otherwise = Left (UnsafeNameSet missing)
    where
      missing = IntSet.difference used kept
  supportOf = id
