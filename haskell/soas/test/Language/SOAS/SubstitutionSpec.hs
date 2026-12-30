{-# LANGUAGE OverloadedStrings #-}

-- | Vary the number of arguments in Nikolai Kudasov's SOAS examples.
module Language.SOAS.SubstitutionSpec (spec) where

import Language.SOAS.Impl (isSolutionFor)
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
