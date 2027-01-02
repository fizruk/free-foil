{-# LANGUAGE DataKinds      #-}
{-# LANGUAGE MonoLocalBinds #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | The scope indices of the foil's types are nominal, so 'coerce' cannot
-- change them, while 'sink' and coercions that keep the scope still work.
--
-- The rejected coercions are checked with 'shouldNotTypecheck' from the
-- @should-not-typecheck@ package, which needs this module to be compiled
-- with @-fdefer-type-errors@. The module imports only the public modules,
-- where the @Unsafe@ constructors are not in scope: with them, 'coerce'
-- would still unwrap the newtypes and succeed.
module Control.Monad.Foil.RolesSpec (spec) where

import           Control.Exception         (TypeError, evaluate)
import           Data.Coerce               (coerce)
import           Data.Foldable             (toList)
import           Data.Monoid               (Sum (..))
import           Test.Hspec
import           Test.ShouldNotTypecheck   (shouldNotTypecheck)

import           Control.Monad.Foil
import           Control.Monad.Foil.Blocks
import qualified Control.Monad.Foil.Link as L
import           Control.Monad.Free.Foil.Artifact (StoredLayout (..))
import qualified Control.Monad.Free.Foil.Relocation as P
import qualified Data.Map as Map
import           Control.Monad.Foil.Restriction (Target)
import           Control.Monad.Foil.Telescope (Telescope (..), Thinned, thin)
import qualified Control.Monad.Foil.Regions as R

-- * Coercions that change a scope index (none of these typecheck)

-- | A name moves to an unrelated scope.
anyName :: Name n -> Name l
anyName = coerce

-- | A name of the inner scope escapes its binder.
escapeName :: NameBinder n l -> Name l -> Name n
escapeName _ = coerce

binderOuter :: NameBinder n l -> NameBinder n' l
binderOuter = coerce

binderInner :: NameBinder n l -> NameBinder n l'
binderInner = coerce

anyScope :: Scope n -> Scope l
anyScope = coerce

anyNameSet :: NameSet n -> NameSet l
anyNameSet = coerce

substDomain :: Substitution e i o -> Substitution e i' o
substDomain = coerce

nameBindersOuter :: NameBinders n l -> NameBinders n' l
nameBindersOuter = coerce

nameBindersInner :: NameBinders n l -> NameBinders n l'
nameBindersInner = coerce

anyNameMap :: NameMap n a -> NameMap l a
anyNameMap = coerce

extWithinOuter :: ExtWithin n l -> ExtWithin n' l
extWithinOuter = coerce

extWithinInner :: ExtWithin n l -> ExtWithin n l'
extWithinInner = coerce

blockOuter :: Block c l -> Block c' l
blockOuter = coerce

blockInner :: Block c l -> Block c l'
blockInner = coerce

scopeUnionLeft :: ScopeUnion n m k -> ScopeUnion n' m k
scopeUnionLeft = coerce

scopeUnionRight :: ScopeUnion n m k -> ScopeUnion n m' k
scopeUnionRight = coerce

scopeUnionWhole :: ScopeUnion n m k -> ScopeUnion n m k'
scopeUnionWhole = coerce

-- | The value does not typecheck. Weak head normal form is enough to raise
-- the deferred type error of a 'coerce', and not every type here has an
-- 'Control.DeepSeq.NFData' instance, so the value is forced with 'seq'.
rejected :: a -> Expectation
rejected x = shouldNotTypecheck (x `seq` ())

-- This call used to certify a shadowing binder in the retained chain.
thinUnchecked :: Distinct n => NameBinderList n l -> ()
thinUnchecked chain = withThinnedNameBinderList (nameSetOfPattern chain) chain (const ())

thinStored :: Telescope () Name VoidS l -> ()
thinStored tel = thin emptyScope tel emptyNameSet `seq` ()

-- * Coercions that keep the scope (these typecheck)

-- | A user newtype over names, as a generated single-binder pattern is.
newtype Var n = Var (Name n)

toVar :: Name n -> Var n
toVar = coerce

valuesAsSum :: NameMap n Int -> NameMap n (Sum Int)
valuesAsSum = coerce

-- | 'sink', with the target scope pinned by a binder the caller holds.
sunkVia :: (Sinkable e, DExt n l) => NameBinder n l -> e n -> e l
sunkVia _ = sink

sunk1Via :: (Functor f, Sinkable e, DExt n l) => NameBinder n l -> f (e n) -> f (e l)
sunk1Via _ = sink1

escapePrefix :: Distinct n => P.Plan n -> Either P.Problem (Name n)
escapePrefix p = do
  result <- P.withNext (P.initial p) $ \_ _ one -> P.resolve one (-4)
  result

spec :: Spec
spec = do
  describe "relocation prefixes" $ do
    it "rejects a change of scope on a plan or prefix" $ do
      rejected (coerce :: P.Plan n -> P.Plan l)
      rejected (coerce :: P.Prefix n -> P.Prefix l)
    it "cannot return a later name in the initial scope" $ do
      let stored = StoredLayout (NameRange (-4) (-4)) (NameRange 0 0)
      Right p <- pure (P.plan emptyScope stored 1 (NameRange (-2) (-2))
                         (Map.singleton (-4) "x") Map.empty)
      evaluate (escapePrefix p) `shouldThrow` (const True :: TypeError -> Bool)

  describe "linking requires one opening" $ do
    it "rejects a change of opening on a base" $
      rejected (coerce :: L.Base w c i f p -> L.Base v c i f p)
    it "rejects a change of opening on a unit" $
      rejected (coerce :: L.Unit w c f p -> L.Unit v c f p)
    it "rejects units from separate openings of the same environment" $ do
      let build () = Just (L.Extension (extWithinRefl (NameRange 0 0)) emptyScope emptyScope)
          rules = L.Merge Nothing (\_ s _ _ -> Just s)
      rejected $ L.withBase build rules $ \a ->
        L.withBase build rules $ \b -> do
          x <- L.admit a ()
          y <- L.admit b ()
          () <$ L.link x y

  describe "coerce cannot change a scope index" $ do
    it "of a Name" $
      withFresh emptyScope $ \x -> rejected (nameId (anyName (nameOf x)))
    it "of a Name bound by a NameBinder (escaping the binder)" $
      withFresh emptyScope $ \x -> rejected (nameId (escapeName x (nameOf x)))
    it "of a NameBinder (the outer scope)" $
      withFresh emptyScope $ \x -> rejected (nameId (nameOf (binderOuter x)))
    it "of a NameBinder (the inner scope)" $
      withFresh emptyScope $ \x -> rejected (nameId (nameOf (binderInner x)))
    it "of a Scope" $
      rejected (anyScope emptyScope)
    it "of a NameSet" $
      withFresh emptyScope $ \x -> rejected (anyNameSet (nameSetSingleton (nameOf x)))
    it "of a Substitution (the domain)" $
      rejected (substDomain (voidSubst :: Substitution Name VoidS VoidS))
    it "of NameBinders (the outer scope)" $
      rejected (nameBindersOuter (emptyNameBinders :: NameBinders VoidS VoidS))
    it "of NameBinders (the inner scope)" $
      rejected (nameBindersInner (emptyNameBinders :: NameBinders VoidS VoidS))
    it "of either side of a correspondence" $ do
      rejected (coerce :: Correspondence n m -> Correspondence l m)
      rejected (coerce :: Correspondence n m -> Correspondence n l)
      rejected (identity :: Correspondence n m)
    it "of a NameMap" $
      rejected (anyNameMap (emptyNameMap :: NameMap VoidS Char))
    it "of ExtWithin (the outer scope)" $
      rejected (extWithinOuter (extWithinRefl (NameRange 0 9) :: ExtWithin VoidS VoidS))
    it "of ExtWithin (the inner scope)" $
      rejected (extWithinInner (extWithinRefl (NameRange 0 9) :: ExtWithin VoidS VoidS))
    it "of a Block (the outer scope)" $
      rejected (blockOuter (beginBlock (NameRange 0 9) :: Block VoidS VoidS))
    it "of a Block (the inner scope)" $
      rejected (blockInner (beginBlock (NameRange 0 9) :: Block VoidS VoidS))
    it "of a ScopeUnion (each of the three scopes)" $
      case checkScopeUnion emptyScope emptyScope emptyScope of
        Nothing -> expectationFailure "the empty scope is the union of two empty scopes"
        Just u -> do
          rejected (scopeUnionLeft u)
          rejected (scopeUnionRight u)
          rejected (scopeUnionWhole u)
    it "of a Weakening (either scope)" $ do
      rejected (coerce :: Weakening n l -> Weakening m l)
      rejected (coerce :: Weakening n l -> Weakening n m)

  describe "pattern transport" $ do
    it "cannot coerce either endpoint" $ do
      rejected (coerce :: PatternTransport n o -> PatternTransport l o)
      rejected (coerce :: PatternTransport n o -> PatternTransport n l)
    it "cannot start with the identity between unrelated scopes" $
      rejected (verbatimTransport :: PatternTransport n o)

  describe "structural weakening" $ do
    it "rejects an arbitrary function on names" $
      rejected (sinkabilityProof :: (Name n -> Name l) -> Name n -> Name l)
    it "cannot weaken the scope itself" $
      rejected (sinkabilityProof identityWeakening emptyScope)

  describe "regional evidence" $ do
    it "cannot coerce a local name to a global name or change its scope" $ do
      rejected (coerce :: R.LocalName n -> R.GlobalName n)
      rejected (coerce :: R.LocalName n -> R.LocalName l)
    it "cannot forge a local binder or change its region" $ do
      rejected (coerce :: FreshBinder n l -> R.Fresh 'R.Local n l)
      rejected (coerce :: R.Fresh 'R.Global n l -> R.Fresh 'R.Local n l)
    it "cannot coerce a substitution to a local substitution or change its scopes" $ do
      rejected (coerce :: Substitution Name i o -> R.LocalSubst Name i o)
      rejected (coerce :: R.LocalSubst Name i o -> R.LocalSubst Name j o)
      rejected (coerce :: R.LocalSubst Name i o -> R.LocalSubst Name i l)
    it "cannot replace a global variable in a local substitution" $
      rejected (R.replaceLocal :: R.LocalSubst Name i o -> R.Fresh 'R.Global i j
                               -> Name o -> R.LocalSubst Name j o)

  describe "binder order" $
    it "rejects a binder set as a positional pattern" $
      rejected (nameBinderListOf (emptyNameBinders :: NameBinders VoidS VoidS))

  describe "binder evidence in a name map" $ do
    it "cannot coerce a stored binder to either witness" $ do
      rejected (coerce :: NameBinder n l -> FreshBinder n l)
      rejected (coerce :: NameBinder n l -> ShadowingBinder n l)
    it "rejects thinning a raw binder list" $
      withFresh emptyScope $ \x ->
        rejected (thinUnchecked (NameBinderListCons x NameBinderListEmpty))
    it "rejects thinning a stored telescope and changing either endpoint" $ do
      rejected (thinStored TelescopeEmpty)
      rejected (coerce :: Thinned () Name n l -> Thinned () Name m l)
      rejected (coerce :: Thinned () Name n l -> Thinned () Name n m)
    it "cannot forge a restriction target or change either scope" $ do
      rejected (coerce :: NameSet l -> Target n l)
      rejected (coerce :: Scope n -> Target n l)
      rejected (coerce :: Target n l -> Target m l)
      rejected (coerce :: Target n l -> Target n m)
    it "cannot forge a fresh pattern or change its scopes" $ do
      rejected (coerce :: NameBinderList n l -> FreshPattern NameBinderList n l)
      rejected (coerce :: FreshPattern NameBinderList n l -> FreshPattern NameBinderList m l)
      rejected (coerce :: FreshPattern NameBinderList n l -> FreshPattern NameBinderList n m)
      rejected (popNameBinders :: NameBinderList n l -> NameMap l Char -> NameMap n Char)
    it "rejects addNameBinder on an arbitrary binder" $
      rejected (addNameBinder :: NameBinder n l -> Char -> NameMap n Char -> NameMap l Char)
    it "rejects shadowNameBinder on a fresh binder" $
      rejected (shadowNameBinder :: FreshBinder n l -> Char -> NameMap n Char -> NameMap l Char)
    it "rejects popNameBinder on a shadowing binder" $
      rejected (popNameBinder :: ShadowingBinder n l -> NameMap l Char -> NameMap n Char)
    it "rejects popNameBinder on an arbitrary binder" $
      rejected (popNameBinder :: NameBinder n l -> NameMap l Char -> NameMap n Char)

  describe "scope changes that remain possible" $ do
    it "sink moves a name to an extended scope" $
      withFresh emptyScope $ \x ->
        withFresh (extendScope x emptyScope) $ \y ->
          nameId (sunkVia y (nameOf x)) `shouldBe` nameId (nameOf x)
    it "sink1 moves a list of names to an extended scope" $
      withFresh emptyScope $ \x ->
        withFresh (extendScope x emptyScope) $ \y ->
          map nameId (sunk1Via y [nameOf x]) `shouldBe` [nameId (nameOf x)]
    it "coerce wraps a name in a user newtype, keeping its scope" $
      withFresh emptyScope $ \x ->
        case toVar (nameOf x) of
          Var x' -> nameId x' `shouldBe` nameId (nameOf x)
    it "coerce changes the values of a NameMap, keeping its scope" $
      withFresh emptyScope $ \x ->
        map getSum (toList (valuesAsSum (insertNameBinder x 1 emptyNameMap))) `shouldBe` [1]
