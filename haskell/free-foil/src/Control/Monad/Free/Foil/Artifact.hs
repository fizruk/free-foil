{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE DeriveAnyClass      #-}
{-# LANGUAGE DeriveFunctor       #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE DeriveGeneric       #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE TypeOperators       #-}
-- 'localsOf' cannot see binders inside scoped payloads.
{-# OPTIONS_GHC -Wno-redundant-constraints #-}
-- | Serialisation support for checked units: stored terms, spelling tables,
-- name-range metadata, and relocation.
--
-- A unit's /interned constants/ and its /locals/ (the names its binders
-- bind) must occupy disjoint name ranges.
-- We check the recorded ranges against each other. A local keeps its raw id,
-- and a constant is resolved through a table of declaration keys on load.
-- The client chooses the key type. A spelling works if it identifies one
-- declaration in the checked dependencies. See t'Ref' for another choice.
--
-- 'localsOf' requires patterns without scoped payloads.
-- For example, a telescope of module parameters can be discharged into
-- ordinary abstractions before storage, with each domain in the signature
-- and only its binder in the pattern.
--
-- One policy that provides the disjointness globally and by construction is
-- to keep constants below zero and locals at or above, which is what the
-- guarded successor allocator protects.
--
-- 'checkStoredLayout' checks metadata. See "Control.Monad.Free.Foil.Relocation"
-- for allocating declarations and resolving references in order.
module Control.Monad.Free.Foil.Artifact (
  -- * Errors
  ArtifactError (..),
  prettyArtifactError,
  -- * Stored terms
  StoredTerm (..),
  storeTerm,
  decodeStored,
  -- * Declaration keys and locals
  Ref (..),
  termSpellings,
  localsOf,
  spanOfNames,
  -- * Range metadata and its checks
  StoredLayout (..),
  nameRangeSize,
  nameRangeContains,
  nameRangesOverlap,
  checkStoredLayout,
) where

import           Data.Binary                    (Binary, get)
import qualified Data.Binary                    as Binary
import           Data.Binary.Get                (runGetOrFail)
import           Data.Bifoldable                (Bifoldable, bifoldMap)
import qualified Data.ByteString.Lazy           as BSL
import qualified Data.IntSet                    as IntSet
import           Data.Map                       (Map)
import qualified Data.Map                       as Map
import           GHC.Generics                   (Generic)

import           Control.Monad.Foil.Internal
import           Control.Monad.Free.Foil        (AST (..), ScopedAST (..),
                                                 supportOf)
import           Control.Monad.Free.Foil.Binary ()

-- $setup
-- >>> import Control.Monad.Foil (NameRange (..))
-- >>> import qualified Data.Map as Map

-- * Errors

-- | What the machinery here can report. The type is parametric in the
-- spelling, as the tables are, and a 'Functor' over it.
--
-- @since 0.4.0
data ArtifactError ident
  = MalformedStoredTerm String
      -- ^ The bytes did not decode. The message is the decoder's.
  | OverlappingRegions NameRange NameRange
      -- ^ The recorded constants and locals ranges share a name.
  | SpellingForLocal RawName
      -- ^ The spelling table names something inside the locals region.
  | WrongDeclarationCount NameRange Int
      -- ^ The constants range does not hold one name per declaration.
  | UnavailableDestination NameRange
      -- ^ The proposed reservation is occupied or too small.
  | UnknownConstant ident
      -- ^ A spelling the loading world does not know.
  | ConstantAmongLocals ident RawName
      -- ^ A relocation target inside the locals region, where the verbatim
      -- locals could capture it.
  deriving (Eq, Show, Functor)

-- | Render an error, given a renderer for the spellings.
--
-- @since 0.4.0
prettyArtifactError :: (ident -> String) -> ArtifactError ident -> String
prettyArtifactError prettyIdent = \case
  MalformedStoredTerm msg -> "malformed stored term: " <> msg
  OverlappingRegions _ _ -> "the constants and locals regions overlap"
  SpellingForLocal i -> "a spelling for local " <> show i
  WrongDeclarationCount range count ->
    "the constants range holds " <> show (nameRangeSize range)
      <> " names for " <> show count <> " declarations"
  UnavailableDestination _ -> "destination range is occupied or too small"
  UnknownConstant x -> "not in scope: " <> prettyIdent x
  ConstantAmongLocals x _ ->
    "constant " <> prettyIdent x <> " would land in the locals region"

-- * Stored terms

-- | A term as stored: canonical bytes. Equality of stored terms is byte
-- equality, which is what a canonical-artifact property tests.
--
-- @since 0.4.0
newtype StoredTerm = StoredTerm { storedBytes :: BSL.ByteString }
  deriving (Eq, Show, Generic, Binary)

-- | Store a term verbatim, through the instances of
-- "Control.Monad.Free.Foil.Binary".
--
-- The disjoint layout is what makes verbatim enough. A constant's spelling
-- goes into the unit's table ('termSpellings'), and a local needs no
-- table: its id is expected to be canonical, which it is when elaboration
-- allocates locals in a region of their own.
--
-- @since 0.4.0
storeTerm :: Binary (AST binder sig n) => AST binder sig n -> StoredTerm
storeTerm = StoredTerm . Binary.encode

-- | Decode trusted bytes. The caller chooses the scope index. Use
-- @relocateTerm@ from "Control.Monad.Free.Foil.Relocation" to check
-- reference availability in a particular declaration prefix.
--
-- @since 0.4.0
decodeStored
  :: Binary (AST binder sig n)
  => StoredTerm -> Either (ArtifactError ident) (AST binder sig n)
decodeStored (StoredTerm bytes) =
  case runGetOrFail get bytes of
    Left (_, _, err) -> Left (MalformedStoredTerm err)
    Right (rest, _, term)
      | not (BSL.null rest) -> Left (MalformedStoredTerm "trailing bytes")
      | otherwise -> Right term

-- * Declaration keys and locals

-- | A declaration slot in a particular checked unit. For example, two
-- declarations displayed as @x@ can have keys @Ref "P" 0@ and @Ref "P" 1@.
-- Both @P.x@ and @Alias.x@ may export the first, while checked code can
-- still refer to the second.
--
-- The client must identify the checked version of the unit, either in
-- @unit@ itself or through the artifact's imports. A slot need only be
-- stable within that version.
--
-- @since 0.7.0
data Ref unit slot = Ref unit slot
  deriving (Eq, Ord, Show, Generic, Binary)

-- | The declaration keys a term needs. Its free variables are exactly
-- its constants, provided the stored declaration is closed over everything
-- local. The supplied map must give each of them a key. Aliases of the
-- same declaration can share a key. Distinct declarations must have
-- distinct keys, even when they have the same display name.
--
-- Note that the table should cover the referenced constants and only
-- those. A table of everything in scope would let an unused import dirty a
-- dependant's content hash, and would differ between build schedules.
--
-- @since 0.4.0
termSpellings
  :: (CoSinkable binder, Bifoldable sig, PayloadSupport (Payload binder))
  => NameMap n ident      -- ^ Keys of the top-level names.
  -> AST binder sig n
  -> Map RawName ident
termSpellings keys t = Map.fromList
  [ (nameId x, lookupName x keys)
  | x <- nameSetToList (supportOf t)
  ]

-- | The names a term's binders bind: what a unit's locals range covers.
-- Note that 'supportOf' cannot see them, since they are bound and not free.
-- A term in a pattern could bind further locals of its own, which
-- 'getNameBinders' would miss.
--
-- @since 0.4.0
localsOf
  :: (Bifoldable sig, HasNameBinders binder, Payload binder ~ NoPayload)
  => AST binder sig n -> [RawName]
localsOf = \case
  Var _    -> []
  Node sig -> bifoldMap scopedLocals localsOf sig
  where
    scopedLocals (ScopedAST pat body) =
      binderNames pat <> localsOf body
    binderNames pat = case getNameBinders pat of
      UnsafeNameBinders ids -> IntSet.toList ids

-- | The tightest range covering the given names, or 'Nothing' for none.
-- The caller picks its own convention for the empty range.
--
-- >>> spanOfNames [7, 3, 5]
-- Just (NameRange {nameRangeLo = 3, nameRangeHi = 7})
--
-- @since 0.4.0
spanOfNames :: [RawName] -> Maybe NameRange
spanOfNames [] = Nothing
spanOfNames ids = Just (NameRange (minimum ids) (maximum ids))

-- * Range metadata and its checks

-- | A unit's recorded name layout: the actual names of its own constants, and
-- of its locals. The two travel together, so that they cannot be mixed up with
-- the ranges of the loading world. An artifact records them as one field, and
-- the checks and the relocation consume them as one value.
--
-- @since 0.4.0
data StoredLayout = StoredLayout
  { storedConstants :: NameRange
  , storedLocals    :: NameRange
  }
  deriving (Eq, Show, Generic, Binary)

-- | Whether a raw name lies in a range.
--
-- @since 0.4.0
nameRangeContains :: NameRange -> RawName -> Bool
nameRangeContains (NameRange lo hi) i = lo <= i && i <= hi

-- | Whether two ranges share a name. An empty range overlaps nothing.
--
-- >>> nameRangesOverlap (NameRange 0 4) (NameRange 4 9)
-- True
-- >>> nameRangesOverlap (NameRange 0 4) (NameRange 5 9)
-- False
--
-- @since 0.4.0
nameRangesOverlap :: NameRange -> NameRange -> Bool
nameRangesOverlap (NameRange lo1 hi1) (NameRange lo2 hi2) =
  lo1 <= hi1 && lo2 <= hi2 && lo1 <= hi2 && lo2 <= hi1

-- | The checks a unit's recorded layout admits, judged from metadata alone.
-- The constants and locals ranges must not overlap, no spelling may be
-- recorded for a local, and the constants range must hold exactly one name
-- per declaration, since allocation is dense from the range's low end.
--
-- >>> layout = StoredLayout (NameRange (-10) (-9)) (NameRange 0 5)
-- >>> checkStoredLayout layout (Map.fromList [(-20, "P.base")]) 2
-- Right ()
-- >>> checkStoredLayout layout (Map.fromList [(3, "q")]) 2
-- Left (SpellingForLocal 3)
--
-- @since 0.4.0
checkStoredLayout
  :: StoredLayout         -- ^ The unit's recorded layout.
  -> Map RawName ident    -- ^ Its spelling table.
  -> Int                  -- ^ Its declaration count.
  -> Either (ArtifactError ident) ()
checkStoredLayout (StoredLayout constants locals) table declCount
  | nameRangesOverlap constants locals =
      Left (OverlappingRegions constants locals)
  | (i : _) <- filter (nameRangeContains locals) (Map.keys table) =
      Left (SpellingForLocal i)
  | nameRangeSize constants /= toInteger declCount =
      Left (WrongDeclarationCount constants declCount)
  | otherwise = Right ()
