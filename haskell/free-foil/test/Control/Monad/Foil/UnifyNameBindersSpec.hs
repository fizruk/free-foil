{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE PatternSynonyms     #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The direction of single-binder unification and the comparison of
-- terms whose binder ids run in opposite orders.
module Control.Monad.Foil.UnifyNameBindersSpec (spec) where

import           Data.Maybe                                       (fromJust)
import           Test.Hspec

import qualified Control.Monad.Foil                               as Foil
import           Control.Monad.Free.Foil

import           Control.Monad.Free.Foil.TH.MkFreeFoilSpec.Syntax

-- | @\\x. x@, with the binder named @max scope + 1@.
identityIn :: Foil.Distinct n => Foil.Scope n -> FFTerm n
identityIn scope = Foil.withFresh scope $ \binder ->
  FFFun (FFPatternVar binder) (Var (Foil.nameOf binder))

-- | @\\x. \\y. y@, built outside-in: the outer binder is named 0, the inner 1.
nestedNormal :: FFTerm Foil.VoidS
nestedNormal = Foil.withFresh Foil.emptyScope $ \outer ->
  FFFun (FFPatternVar outer) (identityIn (Foil.extendScope outer Foil.emptyScope))

-- | The same term, @\\x. \\y. y@, built inside-out: the outer binder is named 1
-- and the inner one 0, so the names run backwards.
nestedInverted :: FFTerm Foil.VoidS
nestedInverted = fromJust $
  Foil.withFresh Foil.emptyScope $ \(binder0 :: Foil.NameBinder Foil.VoidS n1) ->
    let scope1 = Foil.extendScope binder0 Foil.emptyScope
        inner  = Foil.sink (identityIn Foil.emptyScope) :: FFTerm n1
    in Foil.withFresh scope1 $ \outer ->
         unsinkAST Foil.emptyScope (FFFun (FFPatternVar outer) (Foil.sink inner))

spec :: Spec
spec = describe "single binders" $ do
  it "renames the larger id to the smaller one" $
    Foil.withFresh Foil.emptyScope $ \x ->
      Foil.withFreshIn (Foil.NameRange 7 7) Foil.emptyScope $ \y ->
        case Foil.unifyPatterns x y of
          Foil.RenameRightNameBinder _ rename ->
            Foil.fromNameBinderRenaming rename (Foil.nameOf y) `shouldBe` Foil.nameOf x
          _ -> expectationFailure "expected the right binder to move"

  it "identifies two spellings of the same term whose binder names run opposite ways" $
    alphaEquiv Foil.emptyScope nestedNormal nestedInverted `shouldBe` True

  it "is symmetric on that pair" $
    alphaEquiv Foil.emptyScope nestedInverted nestedNormal `shouldBe` True

  it "still tells genuinely different terms apart" $
    alphaEquiv Foil.emptyScope nestedNormal (identityIn Foil.emptyScope) `shouldBe` False
