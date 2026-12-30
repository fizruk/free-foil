{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs     #-}

-- | Opening a binder in Nikolai Kudasov's untyped λ-calculus example.
module Control.Monad.Free.Foil.OpeningSpec (spec) where

import           Control.Monad.Foil
import           Control.Monad.Free.Foil
import           Control.Monad.Free.Foil.Example
import           Test.Hspec

ident :: ScopedAST NameBinder ExprF VoidS
ident = withFresh emptyScope $ \x -> ScopedAST x (Var (nameOf x))

spec :: Spec
spec = describe "withOpenedBinder" $ do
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
