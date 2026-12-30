{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE KindSignatures  #-}
{-# LANGUAGE MonoLocalBinds  #-}
{-# LANGUAGE RankNTypes      #-}
{-# LANGUAGE RoleAnnotations #-}
-- | Optional name regions following the MLTT example. Negative ids are
-- global and non-negative ids are local. The sign of a global name says
-- nothing about which declaration it denotes.
--
-- Unlike 'F.withRefreshedIn', local opening checks the region of a
-- retained binder too. For example, in the empty scope we can open
-- @λx₋₃. x₋₃@ and @λy₇. y₇@ together at 7.
module Control.Monad.Foil.Regions (
  Region (..), In, GlobalName, LocalName, classify, forget, weaken,
  Fresh, forgetBinder, bound, withGlobal, withLocal,
  withOpenedLocal, withCommonLocalBinder,
) where

import           Control.Applicative         ((<|>))
import qualified Control.Monad.Foil.Internal as F

-- | The two parts of the id space.
--
-- @since 0.7.0
data Region = Global | Local

-- | A scoped name with a known region.
--
-- @since 0.7.0
newtype In (r :: Region) n = In (F.Name n)
type role In nominal nominal

-- | A name with a negative id.
--
-- @since 0.7.0
type GlobalName = In 'Global

-- | A name with a non-negative id.
--
-- @since 0.7.0
type LocalName = In 'Local

-- | Inspect the sign of a name in its current scope.
--
-- @since 0.7.0
classify :: F.Name n -> Either (GlobalName n) (LocalName n)
classify x
  | F.nameId x < 0 = Left (In x)
  | otherwise      = Right (In x)

-- | Use the underlying name in ordinary syntax.
--
-- @since 0.7.0
forget :: In r n -> F.Name n
forget (In x) = x

-- | Weakening preserves the id and hence its region. An arbitrary
-- renaming can change the sign.
--
-- @since 0.7.0
weaken :: F.DExt n l => In r n -> In r l
weaken (In x) = In (F.sink x)

-- | A fresh binder allocated in region @r@.
--
-- @since 0.7.0
newtype Fresh (r :: Region) n l = Regional (F.FreshBinder n l)
type role Fresh nominal nominal nominal

-- | Forget the region, retaining the evidence of freshness.
--
-- @since 0.7.0
forgetBinder :: Fresh r n l -> F.FreshBinder n l
forgetBinder (Regional b) = b

-- | The newly bound name in its region.
--
-- @since 0.7.0
bound :: Fresh r n l -> In r l
bound = In . F.nameOf . F.binderOf . forgetBinder

-- | Allocate within a reservation of negative ids. Return 'Nothing' if
-- the reservation includes local ids or the allocator reaches its end.
--
-- @since 0.7.0
withGlobal
  :: F.Distinct n => F.NameRange -> F.Scope n
  -> (forall l. F.DExt n l => Fresh 'Global n l -> a) -> Maybe a
withGlobal range s k
  | F.nameRangeHi range >= 0 = Nothing
  | otherwise = allocate range s k

-- | Allocate after the last local id, starting at zero. Return 'Nothing'
-- when the last id is @maxBound@, even if earlier gaps remain.
--
-- @since 0.7.0
withLocal
  :: F.Distinct n => F.Scope n
  -> (forall l. F.DExt n l => Fresh 'Local n l -> a) -> Maybe a
withLocal = allocate F.fullNameRange

-- The caller checks that the range lies in r. 'F.tryWithFreshIn'
-- guarantees freshness in the entire scope.
allocate
  :: F.Distinct n => F.NameRange -> F.Scope n
  -> (forall l. F.DExt n l => Fresh r n l -> a) -> Maybe a
allocate range s k = F.tryWithFreshIn range s (k . Regional . F.UnsafeFreshBinder)

-- A singleton reservation succeeds precisely when the candidate is fresh.
chooseLocal
  :: F.Distinct n => F.Scope n -> [F.Id]
  -> (forall l. F.DExt n l => Fresh 'Local n l -> a) -> Maybe a
chooseLocal s [] k = withLocal s k
chooseLocal s (i:is) k
  | i < 0 = chooseLocal s is k
  | otherwise = allocate (F.NameRange i i) s k <|> chooseLocal s is k

-- | As in 'F.withOpenedBinder', extend the substitution before visiting
-- the body. Keep a fresh local id. For a negative or shadowing binder,
-- allocate with 'withLocal', returning 'Nothing' on exhaustion.
--
-- @since 0.7.0
withOpenedLocal
  :: F.Distinct o => F.Scope o -> F.NameBinder i j
  -> (forall l. F.DExt o l => Fresh 'Local o l -> F.Scope l
      -> (forall e. (F.Sinkable e, F.InjectName e)
          => F.Substitution e i o -> F.Substitution e j l)
      -> a)
  -> Maybe a
withOpenedLocal s b k = chooseLocal s [F.nameId (F.nameOf b)] $ \fresh ->
  let y = F.binderOf (forgetBinder fresh)
  in k fresh (F.extendScope y s) (\env -> F.addRename (F.sink env) b (F.nameOf y))

-- | Like 'F.withCommonBinder', prefer the left id, then the right.
-- Skip negative ids and those in the outer scope. If neither candidate
-- works, allocate with 'withLocal', returning 'Nothing' on exhaustion.
--
-- @since 0.7.0
withCommonLocalBinder
  :: F.Distinct n => F.Scope n -> F.NameBinder n i -> F.NameBinder n j
  -> (forall l. F.DExt n l => Fresh 'Local n l -> F.Scope l
      -> F.Substitution F.Name i l -> F.Substitution F.Name j l -> a)
  -> Maybe a
withCommonLocalBinder s x y k =
  chooseLocal s [F.nameId (F.nameOf x), F.nameId (F.nameOf y)] $ \fresh ->
    let z = forget (bound fresh)
    in k fresh (F.extendScope (F.binderOf (forgetBinder fresh)) s)
         (F.addRename (F.sink F.identitySubst) x z)
         (F.addRename (F.sink F.identitySubst) y z)
