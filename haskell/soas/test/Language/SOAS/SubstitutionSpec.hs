{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE GADTs             #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Vary the number of arguments in the SOAS examples.
module Language.SOAS.SubstitutionSpec (spec) where

import Control.Monad.Foil (ArityError (..))
import qualified Control.Monad.Foil as Foil
import Language.SOAS.Impl (Constraint, Term, applySubsts, checkSolution, isSolutionFor)
import Language.SOAS.Impl.Generated (Binders' (..), Constraint' (..))
import Test.Hspec

spec :: Spec
spec = describe "a unary metavariable" $ do
  let solves eq = isSolutionFor ["?m[x] ↦ x"] [eq]
  it "applies the substitution to one argument" $ do
    solves "∀ . ?m[Z()] = Z()" `shouldBe` True
    solves "∀ . ?m[Z()] = W()" `shouldBe` False
  it "rejects a missing argument" $
    solves "∀ . ?m[] = Z()" `shouldBe` False
  it "rejects a surplus argument" $
    solves "∀ . ?m[Z(), W()] = Z()" `shouldBe` False
  it "checks an unused nested argument under a binder" $
    checkSolution ["?m[x] ↦ Z()"] ["∀ . Lam(y. ?m[?m[y, y]]) = Lam(y. Z())"]
      `shouldBe` Left Surplus
  it "reports a mismatch even after an unequal equation" $
    checkSolution ["?m[x] ↦ x"] ["∀ . Z() = W()", "∀ . ?m[] = Z()"]
      `shouldBe` Left Missing
  it "moves a bound argument with its binder when it shadows the outer name" $
    Foil.withFresh Foil.emptyScope $ \a ->
      let scope = Foil.extendScope a Foil.emptyScope
          term = Foil.sink ("Lam(x. ?m[x])" :: Term Foil.VoidS)
      in fmap show (applySubsts scope ["?m[x] ↦ x"] term) `shouldBe` Right "Lam (x1 . x1)"
  it "checks an equation with repeated binder ids" $
    Foil.withFresh Foil.emptyScope $ \a ->
      case Foil.sink ("∀ x. ?m[x] = x" :: Constraint) of
        ConstraintEq loc xs l r ->
          let eq = ConstraintEq loc (SomeBinders Nothing a xs) l r
          in checkSolution ["?m[x] ↦ x"] [eq] `shouldBe` Right True
