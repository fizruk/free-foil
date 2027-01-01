{-# LANGUAGE GADTs      #-}
{-# LANGUAGE RankNTypes #-}

module Control.Monad.Foil.LinkSpec (spec) where

import           Test.Hspec

import qualified Control.Monad.Foil        as F
import           Control.Monad.Foil.Blocks (withExtendScopeRange)
import           Control.Monad.Foil.Link

type Result = Either String

build :: F.Distinct c => F.Scope c -> F.NameRange -> Result (Extension c F.Scope)
build scope range =
  maybe (Left "occupied or empty") Right $
    withExtendScopeRange scope range 1 $ \larger _ ext ->
      Extension ext larger larger

rules :: Merge Result F.Scope
rules = Merge (Left "overlap") (\_ scope _ _ -> Right scope)

ids :: Unit w c Result F.Scope -> [Int]
ids unit = withUnit unit $ \_ _ scope ->
  map F.nameId (F.nameSetToList (F.scopeToNameSet scope))

spec :: Spec
spec = describe "linking over one base" $ do
  let stripe i = F.NameRange i (i + 1)
  it "links three siblings and opens the result for another wave" $ do
    let result = withBase (build F.emptyScope) rules $ \base -> do
          x <- admit base (stripe 0)
          y <- admit base (stripe 2)
          z <- admit base (stripe 4)
          left <- link x y >>= (`link` z)
          right <- link z y >>= link x
          next <- withUnit left $ \_ scope _ ->
            withBase (build scope) rules $ \base' -> ids <$> admit base' (stripe 6)
          pure (ids left, ids right, next)
    result `shouldBe` Right ([0,2,4], [0,2,4], [0,2,4,6])

  it "propagates admission failure" $
    withBase (build F.emptyScope) rules $ \base ->
      fmap ids (admit base (F.NameRange 1 0)) `shouldBe` Left "occupied or empty"

  it "checks unused reservations before asking the client to merge" $ do
    let reject = Merge (Left "overlap") (\_ _ _ _ -> Left "conflict")
        result i = withBase (build F.emptyScope) reject $ \base -> do
          a <- admit base (stripe 0)
          b <- admit base (stripe i)
          ids <$> link a b
    result 1 `shouldBe` Left "overlap"
    result 2 `shouldBe` Left "conflict"
