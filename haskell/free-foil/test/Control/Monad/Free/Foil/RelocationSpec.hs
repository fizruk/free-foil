{-# LANGUAGE GADTs #-}

module Control.Monad.Free.Foil.RelocationSpec (spec) where

import           Control.Monad                      (forM_)
import qualified Data.Map                           as Map
import           Test.Hspec

import           Control.Monad.Foil
import           Control.Monad.Foil.Blocks          (extWithinRanges)
import           Control.Monad.Free.Foil.Artifact
import           Control.Monad.Free.Foil.Relocation

stored :: StoredLayout
stored = StoredLayout (NameRange (-4) (-3)) (NameRange 0 2)

at :: Prefix n -> RawName -> Either Problem RawName
at p i = nameId <$> resolve p i

spec :: Spec
spec = do
  describe "declaration order" $ do
    forM_ [-4, -2] $ \lo ->
      it ("exposes imports, then x, then y at destination " <> show lo) $
        withFreshIn (NameRange (-9) (-9)) emptyScope $ \b -> do
          let scope = extendScope b emptyScope
              target = NameRange lo (lo + 1)
              refs p = map (at p) [-9, -4, -3]
              final = [Right (-9), Right lo, Right (lo + 1)]
          Right reservation <- pure (plan scope stored 2 target (Map.singleton (-9) "p")
                                      (Map.singleton "p" (nameOf b)))
          let zero = initial reservation
          refs zero `shouldBe` [Right (-9), Left (NotYet (-4)), Left (NotYet (-3))]
          at zero 88 `shouldBe` Left (Unknown 88)
          let run = either (expectationFailure . show) id
          run $ withNext zero $ \x _ one -> do
            refs one `shouldBe` [Right (-9), Right lo, Left (NotYet (-3))]
            resolve one (-4) `shouldBe` Right (nameOf (binderOf x))
            run $ withNext one $ \y _ two -> do
              refs two `shouldBe` final
              resolve two (-3) `shouldBe` Right (nameOf (binderOf y))
              withNext two (\_ _ _ -> ()) `shouldBe` Left (InvalidGroupSize 1)
          run $ withGroup 2 zero $ \group ext both -> do
            refs both `shouldBe` final
            map nameId (namesOfPattern (patternOf group)) `shouldBe` [lo, lo + 1]
            extWithinRanges ext `shouldBe` [target]
          forM_ [-1, 0, 3] $ \k ->
            withGroup k zero (\_ _ _ -> ()) `shouldBe` Left (InvalidGroupSize k)

    it "can cross zero and end at maxBound without overflowing a shift" $ do
      let old = StoredLayout (NameRange minBound (minBound + 1)) (NameRange 0 (-1))
          target = NameRange (maxBound - 1) maxBound
      Right reservation <- pure (plan emptyScope old 2 target (Map.empty :: Map.Map Int ()) Map.empty)
      withGroup 2 (initial reservation) (\_ _ p -> at p (minBound + 1))
        `shouldBe` Right (Right maxBound)

  describe "the whole reservation" $ do
    let check target = () <$ plan emptyScope stored 2 target (Map.empty :: Map.Map Int ()) Map.empty
    it "refuses insufficient capacity and overlap with copied locals" $ do
      let small = NameRange (-2) (-2)
          clash = NameRange (-2) 0
      check small `shouldBe` Left (UnavailableDestination small)
      check clash `shouldBe` Left (OverlappingRegions clash (storedLocals stored))
    it "checks occupancy beyond the last declaration" $
      withFreshIn (NameRange (-5) (-5)) emptyScope $ \x -> do
        let target = NameRange (-10) (-5)
        (() <$ plan (extendScope x emptyScope) stored 2 target (Map.empty :: Map.Map Int ()) Map.empty)
          `shouldBe` Left (UnavailableDestination target)
    it "rejects a missing import and an import that would be captured" $ do
      let table = Map.singleton (-9) "p"
          target = NameRange (-2) (-1)
      (() <$ plan emptyScope stored 2 target table Map.empty) `shouldBe` Left (UnknownConstant "p")
      withFresh emptyScope $ \x ->
        (() <$ plan (extendScope x emptyScope) stored 2 target table (Map.singleton "p" (nameOf x)))
          `shouldBe` Left (ConstantAmongLocals "p" 0)
