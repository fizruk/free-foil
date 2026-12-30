{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs     #-}

-- | Explicit entries in substitutions for Nikolai Kudasov's λ-calculus.
-- Distinguishing a stored value from a name follows the evaluator in
-- Renata Shakirova and Nikolai Kudasov's free-foil-NBE.
module Control.Monad.Foil.SubstitutionSpec (spec) where

import           Control.Monad.Foil
import           Control.Monad.Foil.Example (Expr (..))
import           Data.Functor.Const         (Const (..))
import           Test.Hspec

spec :: Spec
spec = do
  entriesSpec
  describe "addSubstPattern after refreshing" $ do
    it "keeps the first argument when only the first binder moves" $
      withFresh emptyScope $ \x ->
      withFresh (extendScope x emptyScope) $ \y ->
      withFreshIn (NameRange 3 3) (extendScope x emptyScope) $ \z ->
        let bs = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
            ordered = nameBindersList (fromNameBindersList bs)
            body = sink (nameOf x)
            scope = extendScope z (extendScope x emptyScope)
            a = sink (nameOf x)
            b = nameOf z
         in withRefreshedPattern scope ordered $ \extend pat _ -> do
              map nameId (namesOfPattern pat) `shouldBe` [4,1]
              case lookupSubst (extend voidSubst) body of
                VarE v -> case addSubstPattern identitySubst pat [VarE a, VarE b] of
                  Right env | VarE result <- lookupSubst env v -> result `shouldBe` a
                  _ -> expectationFailure "expected two arguments and a variable"
                _ -> expectationFailure "expected a variable"

  describe "addSubstList" $ do
    it "checks the list spine and leaves each argument lazy" $
      withFresh emptyScope $ \x -> do
        let one = NameBinderListCons x NameBinderListEmpty
            env = voidSubst :: Substitution (Const Int) VoidS VoidS
            check xs = nullSubstEntries <$> addSubstList env one xs
            delayed = error "argument forced"
        check [] `shouldBe` Left Missing
        check [delayed] `shouldBe` Right False
        check (repeat delayed) `shouldBe` Left Surplus
        check (delayed : delayed : error "tail forced") `shouldBe` Left Surplus
        (nullSubstEntries <$> addSubstList env NameBinderListEmpty []) `shouldBe` Right True
        (nullSubstEntries <$> addSubstList env NameBinderListEmpty [delayed]) `shouldBe` Left Surplus

    it "consumes both arguments when a binder hides its predecessor" $
      withFresh emptyScope $ \x ->
        let ident :: Expr VoidS
            ident = withFresh emptyScope $ \y -> LamE y (VarE (nameOf y))
        in case sink ident of
          LamE y (VarE v) -> do
            let pair = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
                image args = do
                  env <- addSubstPattern voidSubst pair (map Const args)
                  pure (lookupSubstWith (const Nothing) (Just . getConst) env v)
            image "x" `shouldBe` Left Missing
            image "xy" `shouldBe` Right (Just 'y')
            image "xyz" `shouldBe` Left Surplus
            withRefreshedPattern emptyScope pair $ \extend rebuilt _ -> do
              map nameId (namesOfPattern rebuilt) `shouldBe` [0,1]
              case lookupSubst (extend voidSubst) v of
                VarE v' -> nameId v' `shouldBe` 1
                _ -> expectationFailure "expected the inner variable"
          _ -> expectationFailure "expected the identity"

entriesSpec :: Spec
entriesSpec = describe "explicit substitution entries" $ do
  it "distinguishes two representations of the identity" $
    withFresh emptyScope $ \b -> do
      let x = nameOf b
          implicit = addRename voidSubst b x
          explicit = addSubst voidSubst b (VarE x)
          stored env = lookupSubstWith (const False) (const True) env x
      case (lookupSubst implicit x, lookupSubst explicit x) of
        (VarE y, VarE z) -> (y, z) `shouldBe` (x, x)
        _ -> expectationFailure "both substitutions should return x"
      (nullSubstEntries implicit, stored implicit) `shouldBe` (True, False)
      (nullSubstEntries explicit, stored explicit) `shouldBe` (False, True)

  it "maps only the stored image of a variable" $
    withFresh emptyScope $ \b -> do
      let x = nameOf b
          twice v = AppE v v
          image env = lookupSubst (mapSubstEntries twice env) x
      case (image (addRename voidSubst b x), image (addSubst voidSubst b (VarE x))) of
        (VarE y, AppE (VarE u) (VarE v)) -> (y, u, v) `shouldBe` (x, x, x)
        _ -> expectationFailure "expected x and x x"

  it "can inspect the table without evaluating a delayed argument" $
    withFresh emptyScope $ \b -> do
      let env = addSubst identitySubst b (error "argument forced" :: Expr VoidS)
      nullSubstEntries env `shouldBe` False
      lookupSubstWith (const False) (const True) env (nameOf b) `shouldBe` True
