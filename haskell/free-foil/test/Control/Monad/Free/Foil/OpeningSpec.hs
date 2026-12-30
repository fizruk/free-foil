{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs     #-}

-- | Opening a binder in Nikolai Kudasov's untyped λ-calculus example.
module Control.Monad.Free.Foil.OpeningSpec (spec) where

import           Control.Monad.Foil
import           Control.Monad.Foil.Telescope (Telescope (..))
import           Control.Monad.Free.Foil
import           Control.Monad.Free.Foil.Example
import           Test.Hspec

ident :: ScopedAST NameBinder ExprF VoidS
ident = withFresh emptyScope $ \x -> ScopedAST x (Var (nameOf x))

spec :: Spec
spec = do
  binderSpec
  it "withOpenedNames separates repeated ids and extends two environments" $
    withFresh emptyScope $ \x ->
      case sink ident of
        ScopedAST y (Var v) ->
          let pair = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
          in withOpenedNames emptyScope pair $ \fresh inner extend ->
            case patternOf fresh of
              NameBinderListCons a (NameBinderListCons b NameBinderListEmpty) -> do
                let terms = extend (voidSubst :: Substitution Expr VoidS VoidS)
                    values = extend (voidSubst :: Substitution (AST NameBinder (,)) VoidS VoidS)
                (nameId (nameOf a), nameId (nameOf b)) `shouldBe` (0, 1)
                case (lookupSubst terms v, lookupSubst values v) of
                  (Var u, Var w) -> (u == nameOf b, u == w, member w inner) `shouldBe` (True, True, True)
                  _ -> expectationFailure "expected two variables"
              _ -> expectationFailure "expected a pair"
        _ -> expectationFailure "expected the identity"

  it "withOpenedNames masks an outer entry when the binder keeps its id" $
    withFresh emptyScope $ \a ->
      let env = addSubst voidSubst a (lam emptyScope (\_ x -> Var (nameOf x)))
      in case sink ident of
        ScopedAST x (Var v) ->
          withOpenedNames emptyScope x $ \fresh _ extend ->
            case lookupSubst (extend env) v of
              Var y -> y `shouldBe` nameOf (patternOf fresh)
              _ -> expectationFailure "the outer entry survived"
        _ -> expectationFailure "expected the identity"

  it "withOpenedPattern maps (x₁ : a₀) (y₂ : x₁) and the body y₂ under a₀ ↦ b₁" $
    withFresh emptyScope $ \a ->
      let outer = extendScope a emptyScope
      in withFresh outer $ \x -> withFresh (extendScope x outer) $ \y ->
        withFreshIn (NameRange 1 1) emptyScope $ \b ->
          let target = extendScope b emptyScope
              var :: Name n -> Expr n
              var = Var
              env = addSubst voidSubst a (var (nameOf b))
              tel = TelescopeCons "x" (var (nameOf a)) x
                      (TelescopeCons "y" (var (nameOf x)) y TelescopeEmpty)
          in withOpenedPattern target env substitutePayload tel $ \fresh inner env' ->
            case (patternOf fresh, lookupSubst env' (nameOf y)) of
              (TelescopeCons "x" (Var ty) u (TelescopeCons "y" (Var dep) w TelescopeEmpty), Var v) -> do
                (ty == nameOf b, dep == nameOf u, v == nameOf w) `shouldBe` (True, True, True)
                (nameId ty, nameId dep, nameId v) `shouldBe` (1, 2, 3)
                member v inner `shouldBe` True
              _ -> expectationFailure "expected a dependent pair and a variable"

binderSpec :: Spec
binderSpec = describe "withOpenedBinder" $ do
  it "masks a substitution entry even when the binder keeps its id" $
    withFresh emptyScope $ \a ->
      let env = addSubst voidSubst a (lam emptyScope (\_ x -> Var (nameOf x)))
      in case sink ident of
        ScopedAST x (Var v) ->
          withOpenedBinder emptyScope x $ \fresh _ under -> do
            let env' = under env
            nullSubst env `shouldBe` False
            nullSubst env' `shouldBe` True
            case lookupSubst env' v of
              Var y -> y `shouldBe` nameOf (binderOf fresh)
              _     -> expectationFailure "the outer entry survived"
        _ -> expectationFailure "expected the identity"

  it "keeps an available id even when fresh allocation would pick another" $
    withFresh emptyScope $ \z ->
      withFresh (extendScope z emptyScope) $ \x ->
        withOpenedBinder emptyScope x $ \fresh _ _ ->
          nameId (nameOf (binderOf fresh)) `shouldBe` nameId (nameOf x)
