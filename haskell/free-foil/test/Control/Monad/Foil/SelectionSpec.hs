{-# LANGUAGE DataKinds  #-}
{-# LANGUAGE GADTs      #-}
{-# LANGUAGE RankNTypes #-}

module Control.Monad.Foil.SelectionSpec (spec) where

import Control.Monad (forM_)
import Control.Monad.Foil
import Control.Monad.Foil.Restriction (restrictToAll)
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

type Rows = [(Char, Int, [Int])]

observe
  :: Distinct m
  => FreshPattern (Telescope Char NameSet) n m -> Scope m -> (Rows, [Int])
observe fresh scope =
  ([(label, nameId name, ids ty) | Param label name ty <- telescopeParams (patternOf fresh)]
  , ids (scopeToNameSet scope))

outcome :: Either (MissingDependencies l) a -> Either (Int, [Int]) a
outcome (Left (MissingDependencies x missing)) = Left (nameId x, ids missing)
outcome (Right result) = Right result

-- A declaration can only mention earlier declarations. Hence a dependency
-- absent from the whole request and the base is absent from its prefix.
expected :: [(Int, [Int])] -> [Int] -> Either (Int, [Int]) (Rows, [Int])
expected graph keep =
  case [(x, missing) | (_, x, ty) <- rows, let missing = ty \\ scope, not (null missing)] of
    problem : _ -> Left problem
    [] -> Right (rows, scope)
  where
    scope = sort (nub (7 : keep))
    rows = [(label, x, ty) | (label, (x, ty)) <- zip "Axf" graph, x `elem` keep]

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

  it "checks the first failing prefix and keeps ids, labels, and payloads in order" $
    forRequests $ \base fresh graph roots -> do
      let want = expected graph (ids roots)
          saved = thin base fresh roots
      outcome (withThinned base fresh roots observe) `shouldBe` want
      outcome (fmap (`openThinned` observe) saved) `shouldBe` want

  it "closes before thinning and restricts the roots to the resulting scope" $
    forRequests $ \base fresh graph roots ->
      case closeAndThin base fresh roots of
        Left _ -> expectationFailure "the dependencies are closed"
        Right saved -> openThinned saved $ \kept scope -> do
          Right (observe kept scope) `shouldBe` expected graph (reachable graph (ids roots))
          case restrictToAll scope roots of
            Left _ -> expectationFailure "a requested name was dropped"
            Right smaller -> do
              nameSetToList (sink smaller) `shouldBe` nameSetToList roots
              let outside = supportUnder (patternOf kept) smaller
              ids outside `shouldBe` ids (external (closeSelection fresh roots))

  it "agrees with direct thinning for every further selection" $
    forRequests $ \base fresh _ roots ->
      case closeAndThin base fresh roots of
        Left _ -> expectationFailure "the dependencies are closed"
        Right saved -> openThinned saved $ \kept scope ->
          forM_ (subsequences (nameSetToList (scopeToNameSet scope))) $ \xs -> do
            let here = nameSetFromList xs
            outcome (withThinned base kept here observe) `shouldBe`
              outcome (withThinned base fresh (sink here) observe)

  it "does not inspect a discarded payload when thinning" $
    withFresh emptyScope $ \a ->
      case checkFreshPattern emptyScope (TelescopeCons () (undefined :: NameSet VoidS) a TelescopeEmpty) of
        Nothing -> expectationFailure "the first binder is fresh"
        Just fresh ->
          outcome (withThinned emptyScope fresh emptyNameSet $ \_ s -> ids (scopeToNameSet s))
            `shouldBe` Right []
