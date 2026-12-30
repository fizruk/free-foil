{-# LANGUAGE DataKinds  #-}
{-# LANGUAGE GADTs      #-}
{-# LANGUAGE RankNTypes #-}

module Control.Monad.Foil.SelectionSpec (spec) where

import Control.Monad (forM_)
import Control.Monad.Foil
import Control.Monad.Foil.Telescope
import Data.List (nub, sort, subsequences, (\\))
import Test.Hspec

-- Every dependency graph on three ordered declarations over one external
-- name. The ids deliberately disagree with the declaration order.
forRequests
  :: (forall n l. (Distinct n, DExt n l)
      => Scope n -> FreshPattern (Telescope Char NameSet) n l
      -> [(Int, [Int])] -> NameSet l -> Expectation)
  -> Expectation
forRequests check =
  withFreshIn (NameRange 7 7) emptyScope $ \b ->
    let base = extendScope b emptyScope
    in withFreshIn (NameRange (-3) (-3)) base $ \a ->
      let sa = extendScope a base
      in withFreshIn (NameRange 2 2) sa $ \x ->
        let sx = extendScope x sa
        in withFreshIn (NameRange 0 0) sx $ \f -> do
          let subsets = map nameSetFromList . subsequences . nameSetToList . scopeToNameSet
          forM_ (subsets base) $ \ta ->
            forM_ (subsets sa) $ \tx ->
              forM_ (subsets sx) $ \tf -> do
                let tel = TelescopeCons 'A' ta a $
                          TelescopeCons 'x' tx x $
                          TelescopeCons 'f' tf f TelescopeEmpty
                    graph = [(-3, ids ta), (2, ids tx), (0, ids tf)]
                case checkFreshPattern base tel of
                  Nothing -> expectationFailure "all four ids are distinct"
                  Just fresh -> forM_ (subsets (extendScope f sx)) (check base fresh graph)

ids :: NameSet n -> [Int]
ids = map nameId . nameSetToList

-- Follow edges from the roots, independently of the telescope traversal.
reachable :: [(Int, [Int])] -> [Int] -> [Int]
reachable graph = sort . nub . concatMap visit
  where
    visit x = x : maybe [] (concatMap visit) (lookup x graph)

spec :: Spec
spec = do
  it "finds exactly the reachable declarations and external names" $
    forRequests $ \_ fresh graph roots -> do
      let needed = reachable graph (ids roots)
          Selection kept outside = closeSelection fresh roots
          again = closeSelection fresh (kept <> sink outside)
      ids kept `shouldBe` (needed \\ [7])
      ids outside `shouldBe` (needed \\ map fst graph)
      ids (selected again) `shouldBe` ids kept
      ids (external again) `shouldBe` ids outside

  it "does not inspect the payload of a discarded declaration" $
    withFresh emptyScope $ \a ->
      case checkFreshPattern emptyScope (TelescopeCons () (undefined :: NameSet VoidS) a TelescopeEmpty) of
        Nothing -> expectationFailure "the first binder is fresh"
        Just fresh -> do
          let Selection kept outside = closeSelection fresh emptyNameSet
          ids kept `shouldBe` []
          ids outside `shouldBe` []
