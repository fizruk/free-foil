{-# LANGUAGE GADTs           #-}
{-# LANGUAGE RankNTypes      #-}
{-# LANGUAGE RoleAnnotations #-}

-- | Link independently checked units over one common environment.
-- Two environments with the same scope can disagree on a definition.
-- Open the environment once with 'withBase' and pass the resulting
-- t'Base' to every worker in the same wave.
--
-- The builder and merge operation are trusted. A language that certifies
-- its own admission rules should hide both types behind private newtype
-- constructors. A type synonym would let callers supply their own rules.
module Control.Monad.Foil.Link (
  -- * Rules for one opening
  Extension (..),
  Merge (..),
  Base,
  withBase,
  -- * Checking and linking
  Unit,
  admit,
  link,
  withUnit,
) where

import Control.Monad.Foil        (DExt, Scope)
import Control.Monad.Foil.Blocks (ExtWithin, ScopeUnion, withDisjointUnion)

-- | A payload in an extended scope. This alone says nothing about which
-- environment was used to produce the payload.
--
-- @since 0.7.0
data Extension c p where
  Extension :: DExt c n => ExtWithin c n -> Scope n -> p n -> Extension c p
type role Extension nominal nominal

-- | How to report overlapping reservations and how to merge payloads
-- when the reservations are disjoint. The merge must preserve the shared
-- definitions and both extensions. It can reject other conflicts, such
-- as two modules with the same name.
--
-- @since 0.7.0
data Merge f p = Merge
  { overlap :: forall a. f a
  , merge   :: forall n m k. (DExt n k, DExt m k)
            => ScopeUnion n m k -> Scope k -> p n -> p m -> f (p k)
  }

-- | A builder for inputs @i@ and the rules shared by its workers.
-- The index @w@ identifies this opening, @c@ the scope of the base.
--
-- @since 0.7.0
data Base w c i f p = Base (i -> f (Extension c p)) (Merge f p)
type role Base nominal nominal nominal nominal nominal

-- | A branch admitted under the rules of opening @w@. A unit retains
-- the merge operation, so it can be linked again without the builder.
--
-- @since 0.7.0
data Unit w c f p = Unit (Merge f p) (Extension c p)
type role Unit nominal nominal nominal nominal

-- | Fix the builder and merge operation for a fresh opening. The builder
-- must check its input against the chosen environment and preserve that
-- environment in every successful extension.
--
-- @
-- withBase (check env) rules $ \\base -> do
--   left  <- admit base inputA
--   right <- admit base inputB
--   linked <- link left right
--   pure (withUnit linked consume)
-- @
--
-- Opening even the same environment twice gives two incompatible indices.
--
-- @since 0.7.0
withBase
  :: (i -> f (Extension c p)) -> Merge f p
  -> (forall w. Base w c i f p -> r) -> r
withBase build rules k = k (Base build rules)

-- | Run the builder fixed by 'withBase'. For example, @f@ can be
-- @Either err@ for a checker that reports errors of type @err@.
--
-- @since 0.7.0
admit :: Functor f => Base w c i f p -> i -> f (Unit w c f p)
admit (Base build rules) input = Unit rules <$> build input

-- | Link two branches of the same opening. Overlap is reported before
-- the client merge operation runs.
--
-- @since 0.7.0
link :: Functor f => Unit w c f p -> Unit w c f p -> f (Unit w c f p)
link (Unit rules (Extension a sa x)) (Unit _ (Extension b sb y)) =
  maybe (overlap rules) id $
    withDisjointUnion a b sa sb $ \scope union ext ->
      Unit rules . Extension ext scope <$> merge rules union scope x y

-- | Use a unit in its extended scope, e.g. to open the next wave.
--
-- @since 0.7.0
withUnit
  :: Unit w c f p
  -> (forall n. DExt c n => ExtWithin c n -> Scope n -> p n -> r) -> r
withUnit (Unit _ (Extension ext scope payload)) k = k ext scope payload
