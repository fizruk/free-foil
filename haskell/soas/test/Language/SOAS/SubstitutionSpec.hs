{-# LANGUAGE OverloadedStrings #-}

-- | Vary the number of arguments in Nikolai Kudasov's SOAS examples.
module Language.SOAS.SubstitutionSpec (spec) where

import Control.Monad.Foil (ArityError (..))
import Language.SOAS.Impl (checkSolution, isSolutionFor)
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
