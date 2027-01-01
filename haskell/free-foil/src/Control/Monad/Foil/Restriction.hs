{-# LANGUAGE DataKinds            #-}
{-# LANGUAGE EmptyCase            #-}
{-# LANGUAGE FlexibleContexts     #-}
{-# LANGUAGE FlexibleInstances    #-}
{-# LANGUAGE KindSignatures       #-}
{-# LANGUAGE MonoLocalBinds       #-}
{-# LANGUAGE RankNTypes           #-}
{-# LANGUAGE RoleAnnotations      #-}
{-# LANGUAGE ScopedTypeVariables  #-}
{-# LANGUAGE TypeApplications     #-}
{-# LANGUAGE TypeOperators        #-}

-- | Restrict a value to a smaller scope with 'restrictTo' or 'restrictToAll'.
-- For example, restricting @f x x@ to the scope of @f@ fails with @x@.
-- Restricting it to the empty scope reports either name or both, respectively.
--
-- @since 0.7.0
module Control.Monad.Foil.Restriction
  ( Restrictable (..)
  , restrictTo
  , restrictToAll
  , supportUnder
  , grestrictOne
  , grestrictAll
  , gsupportOf
  , Target
  , project
  , scopeOf
  ) where

import qualified Data.IntSet as IntSet
import Data.Kind (Type)
import Generics.Kind

import Control.Monad.Foil.Internal
  ( CoSinkable (Payload), DExt, Name (UnsafeName), NameSet (UnsafeNameSet)
  , NoPayload, S, Scope (UnsafeScope)
  , emptyNameSet, nameId, nameSetInsert, nameSetMember, nameSetSingleton
  , nameSetToList, scopeToNameSet, sink, supportUnderWith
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

-- | The names needed by the body and the retained fields of a pattern.
-- For example, in @λ(x : a). x@ with a disposable cache mentioning @b@
-- on the type, only @a@ is required. Restrict each field before reusing
-- it in a smaller scope. To keep the fields unchanged, use
-- @supportUnderWith payloadSupport@ instead.
--
-- @since 0.7.0
supportUnder
  :: (CoSinkable p, Restrictable (Payload p))
  => p n l -> NameSet l -> NameSet n
supportUnder = supportUnderWith supportOf
{-# INLINE supportUnder #-}

-- | Patterns without fields require only the support of the body.
--
-- @since 0.7.0
instance Restrictable NoPayload where
  restrictOne _ payload = case payload of {}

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

-- | Restrict independent fields from left to right, stopping at the first
-- failure. For example, given @deriveGenericK ''Entry@ for the record below,
-- we can use all three operations or just 'grestrictAll'.
--
-- > data Entry n = Entry Int (Name n) (NameSet n)
-- > instance Restrictable Entry where
-- >   restrictOne = grestrictOne
-- >   restrictAll = grestrictAll
-- >   supportOf = gsupportOf
--
-- @since 0.7.0
grestrictOne
  :: forall e n l. (GenericK e, GRestrictable (RepK e))
  => Target n l -> e l -> Either (Name l) (e n)
grestrictOne t x = toK @_ @e @(n :&&: LoT0) <$>
  fieldsOne t (fromK @_ @e @(l :&&: LoT0) x)

-- | Collect the missing names from all fields. On success rebuild the
-- record from the restricted fields, copying scope-independent fields.
-- Use a handwritten instance if the fields must change together.
--
-- @since 0.7.0
grestrictAll
  :: forall e n l. (GenericK e, GRestrictable (RepK e))
  => Target n l -> e l -> Either (NameSet l) (e n)
grestrictAll t x = toK @_ @e @(n :&&: LoT0) <$>
  fieldsAll t (fromK @_ @e @(l :&&: LoT0) x)

-- | Take the union of the supports of the fields.
--
-- @since 0.7.0
gsupportOf
  :: forall e l. (GenericK e, GRestrictable (RepK e))
  => e l -> NameSet l
gsupportOf x = fieldsSupport (fromK @_ @e @(l :&&: LoT0) x)

class GRestrictable (p :: LoT (S -> Type) -> Type) where
  fieldsOne :: Target n l -> p (l :&&: LoT0) -> Either (Name l) (p (n :&&: LoT0))
  fieldsAll :: Target n l -> p (l :&&: LoT0) -> Either (NameSet l) (p (n :&&: LoT0))
  fieldsSupport :: p (l :&&: LoT0) -> NameSet l

instance GRestrictable p => GRestrictable (M1 i meta p) where
  fieldsOne t (M1 x) = M1 <$> fieldsOne t x
  fieldsAll t (M1 x) = M1 <$> fieldsAll t x
  fieldsSupport (M1 x) = fieldsSupport x

instance GRestrictable U1 where
  fieldsOne _ U1 = Right U1
  fieldsAll _ U1 = Right U1
  fieldsSupport _ = emptyNameSet

instance GRestrictable (Field (Kon a)) where
  fieldsOne _ (Field x) = Right (Field x)
  fieldsAll _ (Field x) = Right (Field x)
  fieldsSupport _ = emptyNameSet

instance Restrictable e => GRestrictable (Field (Kon e :@: Var0)) where
  fieldsOne t (Field x) = Field <$> restrictOne t x
  fieldsAll t (Field x) = Field <$> restrictAll t x
  fieldsSupport (Field x) = supportOf x

instance (GRestrictable p, GRestrictable q) => GRestrictable (p :*: q) where
  fieldsOne t (x :*: y) = (:*:) <$> fieldsOne t x <*> fieldsOne t y
  fieldsAll t (x :*: y) = case (fieldsAll t x, fieldsAll t y) of
    (Left a, Left b) -> Left (a <> b)
    (Left a, _) -> Left a
    (_, Left b) -> Left b
    (Right a, Right b) -> Right (a :*: b)
  fieldsSupport (x :*: y) = fieldsSupport x <> fieldsSupport y
