{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE DeriveTraversable   #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE KindSignatures      #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TemplateHaskell     #-}
{-# LANGUAGE TypeFamilies        #-}

-- | Properties of 'alphaEquiv' with threaded renamings.
--
-- Two soundness surfaces are pinned here. The rename path must stay
-- /linear/: a chain of binders that mismatch at every level (the shifted
-- chain below) used to make the eager implementation rename the whole
-- remaining body per level. And the environments must not conflate a
-- renamed bound name with a name that passes through unchanged and
-- happens to share the spelling; the hand-built terms below are exactly
-- the conflations a raw-name-target environment would commit.
module Control.Monad.Free.Foil.AlphaEquivSpec (spec) where

import           Data.Bifunctor.TH
import qualified Data.IntMap.Strict          as IntMap
import           Data.Maybe                  (fromMaybe)
import           Test.Hspec
import           Test.Hspec.QuickCheck       (prop)
import           Test.QuickCheck

import qualified Control.Monad.Foil          as Foil
import           Control.Monad.Foil.Internal (Name (..), NameBinder (..),
                                              unsafeAssertFresh)
import           Control.Monad.Foil.Telescope (Telescope (..))
import           Control.Monad.Free.Foil
import           Data.ZipMatchK.TH           (deriveZipMatchK)
import           Generics.Kind.TH            (deriveGenericK)

data LamSig scope term
  = App term term
  | Lam scope
  deriving (Functor, Foldable, Traversable)

deriveBifunctor ''LamSig
deriveBifoldable ''LamSig
deriveBitraversable ''LamSig
deriveZipMatchK ''LamSig

type Term = AST Foil.NameBinder LamSig

-- | Terms with annotated binders, as in @SubstitutePayloadSpec@.
-- Substituting for a name in the annotation can give an arbitrary term.
type AnnTerm = AST AnnBinder LamSig

data AnnBinder (n :: Foil.S) (l :: Foil.S) where
  AnnBinder :: AnnTerm n -> Foil.NameBinder n l -> AnnBinder n l

deriveGenericK ''AnnBinder
instance Foil.SinkableK AnnBinder where
  sinkabilityProofK = Foil.sinkabilityProofKViaCoSinkable

instance Foil.CoSinkable AnnBinder where
  type Payload AnnBinder = AnnTerm

  foldrPattern field bind (AnnBinder ty x) z = field ty (bind x z)

  withMappedPattern refresh extend _ field scope m (AnnBinder ty x) cont =
    refresh scope x $ \x' ->
      cont (extend m x x') (AnnBinder (field scope m ty) x') (Foil.extendScope x' scope)

  coSinkabilityProof rename (AnnBinder ann binder) cont =
    Foil.coSinkabilityProof rename binder $ \rename' binder' ->
      cont rename' (AnnBinder (Foil.sinkabilityProof rename ann) binder')

  nameBinderListOf (AnnBinder _ x) = Foil.nameBinderListOf x

instance Foil.UnifiablePattern AnnBinder where
  unifyPatternsIn scope l@(AnnBinder x _) r@(AnnBinder y _)
    | alphaEquiv scope x y = Foil.unifyPatterns l r
    | otherwise            = Foil.NotUnifiable

instance Foil.MatchPattern AnnBinder where
  matchUnder c (AnnBinder x b) (AnnBinder y d)
    | Foil.alphaEquivUnder c x y = Just (Foil.pairBinders c b d)
    | otherwise                  = Nothing

-- | λ(x : ann). x
annId :: Foil.Distinct n => Foil.Scope n -> Foil.Name n -> AnnTerm n
annId scope ann = Foil.withFresh scope $ \x ->
  Node (Lam (ScopedAST (AnnBinder (Var ann) x) (Var (Foil.nameOf x))))

-- | Run a continuation in a scope with two names.
withTwoNames
  :: (forall n. Foil.Distinct n => Foil.Scope n -> Foil.Name n -> Foil.Name n -> r)
  -> r
withTwoNames cont =
  Foil.withFresh Foil.emptyScope $ \a ->
    let scope1 = Foil.extendScope a Foil.emptyScope
     in Foil.withFresh scope1 $ \b ->
          cont (Foil.extendScope b scope1) (Foil.sink (Foil.nameOf a)) (Foil.nameOf b)

-- * Hand-built terms with chosen binder names

-- | A binder with a chosen raw name — either fresh for the scope, or
-- deliberately equal to an enclosing binder's, which a term is allowed to
-- carry (shadowing) and which the comparison must handle.
lam :: Int -> (forall l. Foil.DExt n l => Foil.Name l -> Term l) -> Term n
lam raw mkBody =
  unsafeAssertFresh (UnsafeNameBinder (UnsafeName raw)) $ \binder ->
    Node (Lam (ScopedAST binder (mkBody (Foil.nameOf binder))))

app :: Term n -> Term n -> Term n
app f x = Node (App f x)

-- * The shifted chain (the quadratic-rename regression)

-- | λx1. λx2. … λxn. xn, allocated in the given scope.
chainIn :: Foil.Distinct n => Foil.Scope n -> Int -> Foil.Name n -> Term n
chainIn _scope 0 x = Var x
chainIn scope k _x = Foil.withFresh scope $ \binder ->
  let scope' = Foil.extendScope binder scope
   in Node (Lam (ScopedAST binder (chainIn scope' (k - 1) (Foil.nameOf binder))))

-- | The chain over the empty scope: binders 0, 1, …, n−1.
plainChain :: Int -> Term Foil.VoidS
plainChain n = Foil.withFresh Foil.emptyScope $ \b0 ->
  let scope0 = Foil.extendScope b0 Foil.emptyScope
   in Node (Lam (ScopedAST b0 (chainIn scope0 (n - 1) (Foil.nameOf b0))))

-- | The same chain built under one dummy binder and cut back down:
-- binders 1, 2, …, n, so every level differs from 'plainChain' by one.
shiftedChain :: Int -> Term Foil.VoidS
shiftedChain n = Foil.withFresh Foil.emptyScope $ \dummy ->
  let scope1 = Foil.extendScope dummy Foil.emptyScope
      t = Foil.withFresh scope1 $ \b1 ->
            let scope2 = Foil.extendScope b1 scope1
             in Node (Lam (ScopedAST b1 (chainIn scope2 (n - 1) (Foil.nameOf b1))))
   in fromMaybe (error "the chain uses the dummy binder")
        (unsinkAST Foil.emptyScope t)

-- The type of the innermost binder refers to one of the two outer
-- binders. Exchanging their ids must preserve the binding position.
type Nested = AST (Telescope () Term) LamSig

data Owner = First | Second deriving (Eq, Show)

nested :: Int -> Int -> Owner -> Nested Foil.VoidS
nested i j owner =
  Foil.withFreshIn (Foil.NameRange i i) Foil.emptyScope $ \a ->
    let scope = Foil.extendScope a Foil.emptyScope
     in Foil.withFreshIn (Foil.NameRange j j) scope $ \b ->
          Foil.withFreshIn (Foil.NameRange 4 4) (Foil.extendScope b scope) $ \x ->
            let ty = case owner of
                  First  -> Foil.sink (Foil.nameOf a)
                  Second -> Foil.nameOf b
                closed = plainChain 1
             in bind closed a (bind (Foil.sink closed) b (bind (Var ty) x (Var (Foil.nameOf x))))
  where
    bind :: Term n -> Foil.NameBinder n l -> Nested l -> Nested n
    bind ty b body = Node (Lam (ScopedAST (TelescopeCons () ty b TelescopeEmpty) body))

-- * Random terms, via a scope-free skeleton

-- | A closed λ-term skeleton: de Bruijn indices, so one skeleton renders
-- at any choice of binder names.
data Skel = SVar Int | SApp Skel Skel | SLam Skel
  deriving (Show)

genSkel :: Int -> Int -> Gen Skel
genSkel depth size
  | size <= 1 && depth > 0 = SVar <$> chooseInt (0, depth - 1)
  | otherwise = oneof $ concat
      [ [ SVar <$> chooseInt (0, depth - 1) | depth > 0 ]
      , [ SApp <$> genSkel depth (size `div` 2) <*> genSkel depth (size `div` 2) ]
      , [ SLam <$> genSkel (depth + 1) (size - 1) ]
      ]

instance Arbitrary Skel where
  arbitrary = sized (\s -> SLam <$> genSkel 1 s)

-- | Render a skeleton, allocating binder names with 'Foil.withFresh'.
renderIn :: Foil.Distinct n => Foil.Scope n -> [Foil.Name n] -> Skel -> Term n
renderIn scope env = \case
  SVar i      -> Var (env !! (i `mod` length env))
  SApp f x    -> app (renderIn scope env f) (renderIn scope env x)
  SLam body   -> Foil.withFresh scope $ \binder ->
    let scope' = Foil.extendScope binder scope
     in Node (Lam (ScopedAST binder
          (renderIn scope' (Foil.nameOf binder : map Foil.sink env) body)))

-- | Render over the empty scope; the top of every skeleton is a 'SLam',
-- so the environment is never consulted empty.
render :: Skel -> Term Foil.VoidS
render s = case s of
  SLam{} -> renderIn Foil.emptyScope [] s
  _      -> renderIn Foil.emptyScope [] (SLam s)

-- | Render under @k@ dummy binders and cut back down, so every binder
-- name shifts by @k@ and each level takes a rename branch.
renderShifted :: Int -> Skel -> Term Foil.VoidS
renderShifted k s = go k Foil.emptyScope
  where
    go :: (Foil.Distinct n, Foil.Ext Foil.VoidS n) => Int -> Foil.Scope n -> Term Foil.VoidS
    go 0 scope =
      fromMaybe (error "the term uses a dummy binder")
        (unsinkAST Foil.emptyScope (renderIn scope [] (case s of SLam{} -> s; _ -> SLam s)))
    go j scope = Foil.withFresh scope $ \dummy ->
      go (j - 1) (Foil.extendScope dummy scope)

-- Compare stored syntax without assuming a distinct prefix.
exact :: Foil.Scope n -> Term n -> Term n -> (Bool, Bool)
exact scope a b = (unsafeEqAST a b, unsafeEqASTIn scope a b)

spec :: Spec
spec = do
  describe "exact equality" $ do
    it "keeps a shadowing binder and distinguishes its fresh variant" $
      Foil.withFresh Foil.emptyScope $ \a -> do
        let scope = Foil.extendScope a Foil.emptyScope
            stored = Foil.sink (plainChain 1)
            fresh = refreshAST scope stored
        exact scope stored stored `shouldBe` (True, True)
        exact scope stored fresh `shouldBe` (False, False)
        alphaEquiv scope stored fresh `shouldBe` True
    it "checks the annotation only in the comparison with a scope" $
      withTwoNames $ \scope a b -> do
        let x = annId scope a
            y = annId scope b
        unsafeEqAST x y `shouldBe` True
        unsafeEqASTIn scope x y `shouldBe` False

  describe "the type of a nested binder" $ do
    let terms = [(nested i j owner, owner) | i <- [0..2], j <- [0..2], i /= j, owner <- [First, Second]]
    it "follows the same binder when the two outer ids are exchanged" $
      alphaEquiv Foil.emptyScope (nested 0 1 First) (nested 1 0 First) `shouldBe` True
    it "distinguishes two binders represented by the same integer in different terms" $
      alphaEquiv Foil.emptyScope (nested 0 1 First) (nested 1 0 Second) `shouldBe` False
    it "agrees with the binding positions for all 144 pairs" $
      [alphaEquiv Foil.emptyScope a b | (a, _) <- terms, (b, _) <- terms]
        `shouldBe` [x == y | (_, x) <- terms, (_, y) <- terms]

  describe "comparison under outer binders" $ do
    it "uses the supplied pairing in a field, including through the level-map entry points" $
      withTwoNames $ \scope x y -> do
        let a = annId scope x
            b = annId scope y
            i = Foil.nameId x
            j = Foil.nameId y
            left = IntMap.singleton i 0
            right = IntMap.singleton j 0
        alphaEquiv scope a b `shouldBe` False
        bindPairs 0 mempty mempty [(i,j)] scope a b `shouldBe` True
        alphaEquivEnv 1 left right scope a b `shouldBe` True
        case (a,b) of
          (Node (Lam l), Node (Lam r)) ->
            alphaEquivScopedEnv 1 left right scope l r `shouldBe` True
          _ -> expectationFailure "expected two abstractions"

    it "leaves the partner of a shadowed name unmatched" $
      Foil.withFresh Foil.emptyScope $ \x ->
        Foil.withFreshIn (Foil.NameRange 1 1) Foil.emptyScope $ \y ->
          let c = Foil.pairBinders Foil.identity x y
           in Foil.withFresh (Foil.extendScope y Foil.emptyScope) $ \z ->
                case Foil.sink (plainChain 1) of
                  Node (Lam (ScopedAST u _)) -> do
                    let d = Foil.pairBinders c u z
                    Foil.correspond d (Foil.nameOf u) (Foil.sink (Foil.nameOf y)) `shouldBe` False
                    Foil.correspond d (Foil.nameOf u) (Foil.nameOf z) `shouldBe` True
                    Foil.correspond c (Foil.nameOf x) (Foil.nameOf y) `shouldBe` True
                  _ -> expectationFailure "expected an abstraction"

  describe "the rename path" $ do
    it "accepts the shifted chain (every binder differs)" $ do
      alphaEquiv Foil.emptyScope (plainChain 300) (shiftedChain 300)
        `shouldBe` True
    it "agrees with alphaEquivRefreshed on the shifted chain" $ do
      alphaEquivRefreshed Foil.emptyScope (plainChain 300) (shiftedChain 300)
        `shouldBe` True

  describe "no conflation of renamed and passthrough names" $ do
    -- λ7. λ5. (7,7) vs λ5. λ9. (5,9): a raw-name-target environment maps
    -- both sides to (5,5) and wrongly accepts; the terms differ.
    it "rejects λa.λb.(a,a) against λa.λb.(a,b) with adversarial names" $ do
      let t1 = lam 7 (\a -> lam 5 (\_b -> app (Var (Foil.sink a)) (Var (Foil.sink a))))
          t2 = lam 5 (\a -> lam 9 (\b -> app (Var (Foil.sink a)) (Var b)))
      alphaEquiv Foil.emptyScope t1 t2 `shouldBe` False
    it "accepts λa.λb.(a,b) against λa.λb.(a,b) with adversarial names" $ do
      let t1 = lam 7 (\a -> lam 5 (\b -> app (Var (Foil.sink a)) (Var b)))
          t2 = lam 5 (\a -> lam 9 (\b -> app (Var (Foil.sink a)) (Var b)))
      alphaEquiv Foil.emptyScope t1 t2 `shouldBe` True
    -- λ7. λ5. 7 vs λ5. λ5. 5: on the right the inner binder shadows the
    -- outer, so the bodies pick out different binders.
    it "rejects λa.λb.a against λa.λb.b when the right side shadows" $ do
      let t1 = lam 7 (\a -> lam 5 (\_b -> Var (Foil.sink a)))
          t2 = lam 5 (\_a -> lam 5 (\b -> Var b))
      alphaEquiv Foil.emptyScope t1 t2 `shouldBe` False
    it "accepts λa.λb.b against λa.λb.b when the right side shadows" $ do
      let t1 = lam 7 (\_a -> lam 5 (\b -> Var b))
          t2 = lam 5 (\_a -> lam 5 (\b -> Var b))
      alphaEquiv Foil.emptyScope t1 t2 `shouldBe` True

  describe "binders with annotations" $ do
    it "rejects λ(x : a). x against λ(x : b). x" $
      withTwoNames $ \scope a b ->
        alphaEquiv scope (annId scope a) (annId scope b) `shouldBe` False
    it "rejects λ(x : a). x against λ(x : b). x with alphaEquivRefreshed" $
      withTwoNames $ \scope a b ->
        alphaEquivRefreshed scope (annId scope a) (annId scope b) `shouldBe` False
    it "accepts λ(x : a). x against λ(y : a). y with alphaEquivRefreshed" $
      withTwoNames $ \scope a _ ->
        alphaEquivRefreshed scope (annId scope a) (annId scope a) `shouldBe` True

  describe "agreement with alphaEquivRefreshed" $ do
    prop "on a term against its shifted rendering" $ \s (Positive k) ->
      let t1 = render s
          t2 = renderShifted (k `mod` 5 + 1) s
       in alphaEquiv Foil.emptyScope t1 t2
            && alphaEquivRefreshed Foil.emptyScope t1 t2
    prop "on two independent terms" $ \s1 s2 ->
      let t1 = render s1
          t2 = render s2
       in alphaEquiv Foil.emptyScope t1 t2
            == alphaEquivRefreshed Foil.emptyScope t1 t2
    prop "on a term against a shifted different term" $ \s1 s2 (Positive k) ->
      let t1 = render s1
          t2 = renderShifted (k `mod` 5 + 1) s2
       in alphaEquiv Foil.emptyScope t1 t2
            == alphaEquivRefreshed Foil.emptyScope t1 t2
