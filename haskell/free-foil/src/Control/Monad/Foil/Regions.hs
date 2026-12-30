{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE EmptyCase       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE KindSignatures  #-}
{-# LANGUAGE MonoLocalBinds  #-}
{-# LANGUAGE RankNTypes      #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeOperators   #-}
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
  withOpenedLocalNames, withOpenedLocalPattern,
  withCommonLocalNames, withCommonLocalPatternBy,
  -- * Substitutions that preserve globals
  LocalSubst, identityLocalSubst, replaceLocal, weakenLocalSubst,
  keepGlobal, forgetLocalSubst,
) where

import           Control.Applicative         ((<|>))
import           Control.Monad               (join)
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

-- Weakening preserves the id, hence also its sign.
instance F.Sinkable (In r) where
  sinkabilityProof w (In x) = In (F.weakenName w x)

instance F.SinkableK (In r) where
  sinkabilityProofK = F.sinkabilityProofKViaSinkable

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

-- | 'F.sink' specialised to names with a known region.
--
-- @since 0.7.0
weaken :: F.DExt n l => In r n -> In r l
weaken = F.sink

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

-- 'F.withMappedPattern' requires the allocator to return the continuation's
-- result for any result type. Check for exhaustion first and use exactly
-- the same ranges when rebuilding, in 'F.nameBinderListOf' order.
localRange :: F.Scope o -> F.NameBinder i j -> F.NameRange
localRange scope b
  | i >= 0 && not (F.member x scope) = F.NameRange i i
  | otherwise = F.fullNameRange
  where
    x = F.nameOf b
    i = F.nameId x

checkLocals :: F.Distinct o => F.Scope o -> F.NameBinderList i j -> Maybe ()
checkLocals _ F.NameBinderListEmpty = Just ()
checkLocals s (F.NameBinderListCons b bs) =
  join $ F.tryWithFreshIn (localRange s b) s $ \y ->
    checkLocals (F.extendScope y s) bs

refreshLocal
  :: F.Distinct o => F.Scope o -> F.NameBinder i j
  -> (forall l. F.DExt o l => F.NameBinder o l -> a) -> a
refreshLocal s b = F.withFreshIn (localRange s b) s

-- | Open a pattern without scoped fields, keeping each non-negative id
-- that is fresh after the preceding binders. Return 'Nothing' if any
-- replacement would exhaust the local region.
--
-- @since 0.7.0
withOpenedLocalNames
  :: (F.Distinct o, F.CoSinkable p, F.Payload p ~ F.NoPayload)
  => F.Scope o -> p i j
  -> (forall l. F.DExt o l
      => F.FreshPattern p o l -> F.Scope l
      -> (forall e. (F.Sinkable e, F.InjectName e)
          => F.Substitution e i o -> F.Substitution e j l)
      -> a)
  -> Maybe a
withOpenedLocalNames s p k = do
  checkLocals s (F.nameBinderListOf p)
  pure (F.withOpenedNamesUsing refreshLocal s p k)

-- | Open a pattern with local binders, mapping each scoped field under
-- the preceding binders. In the scope of @a₀@, opening
-- @(A₋₃ : a₀) (x₁ : A₋₃)@ gives @(A₁ : a₀) (x₂ : A₁)@.
-- On exhaustion return 'Nothing' before mapping any fields.
--
-- @since 0.7.0
withOpenedLocalPattern
  :: (F.Distinct o, F.CoSinkable p, F.Sinkable e, F.InjectName e)
  => F.Scope o -> F.Substitution e i o
  -> (forall x y. F.Distinct y => F.Scope y -> F.Substitution e x y -> F.Payload p x -> F.Payload p y)
  -> p i j
  -> (forall l. F.DExt o l => F.FreshPattern p o l -> F.Scope l -> F.Substitution e j l -> a)
  -> Maybe a
withOpenedLocalPattern s env field p k = do
  checkLocals s (F.nameBinderListOf p)
  pure $ F.withMappedPattern refreshLocal F.extendSubstitution F.sink field s env p $
    \env' out inner -> k (F.UnsafeFreshPattern out) inner env'

-- | Open matching patterns without scoped fields at fresh local ids.
-- As in 'F.withCommonNames', each binding position contributes a name
-- even when a later binder hides it. Return 'Nothing' on a mismatch
-- or on exhaustion.
--
-- @since 0.7.0
withCommonLocalNames
  :: (F.Distinct n, F.CoSinkable p, F.Align p, F.Payload p ~ F.NoPayload)
  => F.Scope n -> p n l -> p n r
  -> (forall m. F.DExt n m => F.FreshPattern p n m -> F.Scope m
      -> F.Substitution F.Name l m -> F.Substitution F.Name r m -> a)
  -> Maybe a
withCommonLocalNames =
  withCommonLocalPatternBy (\_ x _ -> absurd x) (\_ _ x -> absurd x)
  where
    absurd :: F.NoPayload i -> a
    absurd x = case x of {}

-- | Compare the fields as in 'F.withCommonPatternBy'. Keep the left
-- pattern if every binder is local and fresh in its prefix. Otherwise
-- rebuild it with 'withOpenedLocalPattern' and pair the right binders
-- by position. Return 'Nothing' on a mismatch or on exhaustion.
--
-- Unlike 'withCommonLocalBinder', the compound operation chooses all
-- ids from the left pattern and its successive scopes.
--
-- @since 0.7.0
withCommonLocalPatternBy
  :: (F.Distinct n, F.CoSinkable p, F.Align p)
  => (forall i j. F.Correspondence i j -> F.Payload p i -> F.Payload p j -> Bool)
  -> (forall i j. F.Distinct j => F.Scope j -> F.Substitution F.Name i j -> F.Payload p i -> F.Payload p j)
  -> F.Scope n -> p n l -> p n r
  -> (forall m. F.DExt n m => F.FreshPattern p n m -> F.Scope m
      -> F.Substitution F.Name l m -> F.Substitution F.Name r m -> a)
  -> Maybe a
withCommonLocalPatternBy check rename =
  F.withCommonPatternUsing (>= 0) check $ \s p k ->
    join (withOpenedLocalPattern s F.identitySubst rename p k)

-- | A substitution that leaves global variables unchanged. A local
-- variable may stand for any term, including a global variable.
-- For example, substituting @x ↦ f@ in @g x@ gives @g f@ when @f@
-- and @g@ are globals.
--
-- @since 0.7.0
newtype LocalSubst e i o = LocalSubst (F.Substitution e i o)
type role LocalSubst nominal nominal nominal

-- | Leave every variable unchanged.
--
-- @since 0.7.0
identityLocalSubst :: F.InjectName e => LocalSubst e i i
identityLocalSubst = LocalSubst F.identitySubst

-- | Replace a fresh local variable without evaluating its image.
--
-- @since 0.7.0
replaceLocal :: LocalSubst e i o -> Fresh 'Local i j -> e o -> LocalSubst e j o
replaceLocal (LocalSubst env) x = LocalSubst . F.addSubst env (F.binderOf (forgetBinder x))

-- | Weaken the images into a larger output scope.
--
-- @since 0.7.0
weakenLocalSubst :: (F.Sinkable e, F.DExt o l) => LocalSubst e i o -> LocalSubst e i l
weakenLocalSubst (LocalSubst env) = LocalSubst (F.sink env)

-- | Extend the input scope by a global already present in the output.
-- For example, in the context @f, x, g@ we can substitute @x ↦ f@
-- while keeping @g@ in the target context @f, g@.
--
-- Return 'Nothing' if the two ids differ. The caller must establish
-- that the names refer to the same declaration.
--
-- @since 0.7.0
keepGlobal
  :: F.InjectName e => LocalSubst e i o -> Fresh 'Global i j -> GlobalName o
  -> Maybe (LocalSubst e j o)
keepGlobal (LocalSubst env) g y
  | F.nameId (forget (bound g)) == F.nameId (forget y) =
      Just (LocalSubst (F.addRename env (F.binderOf (forgetBinder g)) (forget y)))
  | otherwise = Nothing

-- | Apply a local substitution with the usual substitution operations.
--
-- @since 0.7.0
forgetLocalSubst :: LocalSubst e i o -> F.Substitution e i o
forgetLocalSubst (LocalSubst env) = env
