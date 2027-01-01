{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE GADTs             #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Imports into an interactive session: resolution for modules the world
-- holds, artifact-chain loading for modules it does not, and the failure
-- modes (unknown module, missing artifact, stale chain).
module Language.MLTT.ReplImportSpec (spec) where

import           Control.Monad.Foil.Registry (StripeIndex (..))
import qualified Control.Monad.Foil           as Foil
import qualified Control.Monad.Foil.Blocks    as Blocks
import           Control.Exception            (bracket_)
import           Data.List                    (isInfixOf)
import qualified Data.Map                     as Map
import           System.Directory             (copyFile, createDirectory,
                                               getTemporaryDirectory, removeFile,
                                               removePathForcibly)
import           System.FilePath              ((</>))
import           Test.Hspec

import           Language.MLTT.Build
import           Language.MLTT.Impl
import           Language.MLTT.Impl.Generated (SourceText, parseProgram,
                                               sourceLines)
import qualified Language.MLTT.Syntax.Abs     as Raw

srcP, srcP', srcQ, srcR :: SourceText
srcP  = sourceLines ["module P", "def base : 𝟙 := tt"]
srcP' = sourceLines ["module P", "def base : 𝟙 → 𝟙 := λ x ⇒ x"]
srcQ  = sourceLines ["module Q", "import P", "def q : 𝟙 := base"]
srcR  = sourceLines ["module R", "import Q", "def r : 𝟙 := q"]

modsOf :: [SourceText] -> [Raw.Module]
modsOf srcs =
  either error id . resolveUnits $
    concat [units | Right (Raw.AProgram _ units) <- map parseProgram srcs]

-- | A session over an empty world, on a stripe clear of the cached ones.
bareSession :: Repl Foil.VoidS
bareSession = beginRepl (stripeRange (StripeIndex 9)) emptyEnv

failures :: [CommandResult] -> [ErrorMessage]
failures results = [msg | Failed msg <- results]

withCache :: FilePath -> (FilePath -> IO ()) -> IO ()
withCache label test = do
  dir <- (</> ("mltt-repl-" <> label)) <$> getTemporaryDirectory
  bracket_ (createDirectory dir) (removePathForcibly dir) (test dir)

spec :: Spec
spec = describe "importing into a session" $ do
  it "loads a cached chain, and brings only the imported module's exports in" $ do
    dir <- (</> "mltt-repl-import-cache") <$> getTemporaryDirectory
    removePathForcibly dir
    _ <- buildModules Sequential (Just dir) (modsOf [srcP, srcQ, srcR])
    (s1, r1) <- replImport (Just dir) (Raw.VarIdent "R") bareSession
    r1 `shouldBe` [ LoadedModule "P", LoadedModule "Q", LoadedModule "R"
                  , Imported "R" ]
    let (s2, r2) = replStep "compute r" s1
    r2 `shouldBe` [Computed "tt"]
    -- Q's q reduces through r, but only R's exports can be named.
    let (s3, r3) = replStep "compute q" s2
    failures r3 `shouldSatisfy` (not . null)
    -- A further import is resolution only: Q is in the world now.
    (s4, r4) <- replImport (Just dir) (Raw.VarIdent "Q") s3
    r4 `shouldBe` [Imported "Q"]
    let (_, r5) = replStep "compute q" s4
    r5 `shouldBe` [Computed "tt"]

  it "refuses an unknown module, naming the artifact it looked for" $ do
    (_, r1) <- replImport Nothing (Raw.VarIdent "M") bareSession
    failures r1 `shouldSatisfy` (not . null)
    dir <- (</> "mltt-repl-import-empty") <$> getTemporaryDirectory
    removePathForcibly dir
    (_, r2) <- replImport (Just dir) (Raw.VarIdent "M") bareSession
    concat (failures r2) `shouldSatisfy` ("M.mltta" `isInfixOf`)

  it "rejects a stale chain instead of loading it" $ do
    dir <- (</> "mltt-repl-import-stale") <$> getTemporaryDirectory
    removePathForcibly dir
    _ <- buildModules Sequential (Just dir) (modsOf [srcP, srcQ])
    -- P changes and is rebuilt alone, so Q's artifact records a hash the
    -- cache no longer agrees with.
    _ <- buildModules Sequential (Just dir) (modsOf [srcP'])
    (_, r) <- replImport (Just dir) (Raw.VarIdent "Q") bareSession
    concat (failures r) `shouldSatisfy` ("stale" `isInfixOf`)

  it "checks a new import against P in the session after P changes on disk" $
    withCache "replaced" $ \dir -> do
      let cache = Just dir
          q = sourceLines ["module Q", "import P", "def q : 𝟙 → 𝟙 := base"]
      _ <- buildModules Sequential cache (modsOf [srcP])
      (live, rs) <- replImport cache "P" bareSession
      rs `shouldBe` [LoadedModule "P", Imported "P"]
      built <- buildModules Sequential cache (modsOf [srcP', q])
      fmap succeeded built `shouldBe` Right True
      (live', result) <- replImport cache "Q" live
      result `shouldBe` [Failed "stale artifact for Q: import P has changed since then"]
      snd (replStep "compute base" live') `shouldBe` [Computed "tt"]
      failures (snd (replStep "compute q" live')) `shouldSatisfy` (not . null)

  it "can use a built dependency after its artifact is removed" $
    withCache "removed" $ \dir -> do
      let cache = Just dir
      _ <- buildModules Sequential cache (modsOf [srcP, srcQ])
      removeFile (dir </> "P.mltta")
      result <- buildModulesWith Linked Nothing (modsOf [srcP]) $ \_ env _ -> do
        let live = beginRepl (stripeRange (StripeIndex 9)) env
        (live', rs) <- replImport cache "Q" live
        pure (rs, snd (replStep "compute q" live'))
      result `shouldBe` Right ([LoadedModule "Q", Imported "Q"], [Computed "tt"])

  it "rejects a cache file for another module" $
    withCache "misnamed" $ \dir -> do
      let cache = Just dir
      _ <- buildModules Sequential cache (modsOf [srcP])
      copyFile (dir </> "P.mltta") (dir </> "Q.mltta")
      (_, rs) <- replImport cache "Q" bareSession
      rs `shouldBe` [Failed "expected an artifact for Q, found P"]

  it "does not infer the version of an untracked dependency from disk" $
    withCache "untracked" $ \dir -> do
      let cache = Just dir
      _ <- buildModules Sequential cache (modsOf [srcP, srcQ])
      case modsOf [srcP] of
        [p] -> withCheckedModule (checkModule (stripeRange (StripeIndex 0)) emptyEnv p) $
          \_ env _ -> do
            let live = beginRepl (stripeRange (StripeIndex 9)) env
            (_, rs) <- replImport cache "Q" live
            rs `shouldBe` [Failed "stale artifact for Q: import P has no known content hash"]
        _ -> expectationFailure "expected one module"

  it "relocates an independent module and its references to its own definitions" $
    withCache "independent" $ \dir -> do
      let cache = Just dir
          q = sourceLines ["module Q", "def f : 𝟙 → 𝟙 := λ y ⇒ y", "def q : 𝟙 → 𝟙 := f"]
      _ <- buildModules Sequential cache (modsOf [srcP])
      _ <- buildModules Sequential cache (modsOf [q])
      (s1, _) <- replImport cache "P" bareSession
      (s2, rs) <- replImport cache "Q" s1
      rs `shouldBe` [LoadedModule "Q", Imported "Q"]
      snd (replStep "compute q" s2) `shouldBe` [Computed "λ x0 ⇒ x0"]
      snd (replStep "compute q base" s2) `shouldBe` [Computed "tt"]

  it "keeps the session's last free name for a later definition" $
    withCache "reserved" $ \dir -> do
      let cache = Just dir
          Foil.NameRange lo _ = stripeRange (StripeIndex 0)
          live = beginRepl (Foil.NameRange lo lo) emptyEnv
      _ <- buildModules Sequential cache (modsOf [srcP])
      (s1, rs) <- replImport cache "P" live
      rs `shouldBe` [LoadedModule "P", Imported "P"]
      let (s2, ds) = replStep "def x : 𝟙 := base" s1
      ds `shouldBe` [Defined "x" []]
      snd (replStep "compute x" s2) `shouldBe` [Computed "tt"]

  it "keeps the previous binding and imports when the session fills up" $
    withCache "full" $ \dir -> do
      let cache = Just dir
          live = beginRepl (Foil.NameRange (-2) (-1)) emptyEnv
          (s1, first) = replStep "def x : 𝟙 := tt" live
      first `shouldBe` [Defined "x" []]
      _ <- buildModules Sequential cache (modsOf [srcP])
      (s2, rs) <- replImport cache "P" s1
      rs `shouldBe` [LoadedModule "P", Imported "P"]
      let (s3, lastSlot) = replStep "def y : 𝟙 := base" s2
          (s4, full) = replStep "def x : 𝟙 → 𝟙 := λ z ⇒ z" s3
      lastSlot `shouldBe` [Defined "y" []]
      full `shouldBe` [Failed "cannot define x: exhausted name range [-2..-1]"]
      snd (replStep "compute x" s4) `shouldBe` [Computed "tt"]
      snd (replStep "compute y" s4) `shouldBe` [Computed "tt"]
      snd (replStep "compute base" s4) `shouldBe` [Computed "tt"]

  it "continues checking a module after a declaration exhausts its range" $ do
    let src = sourceLines ["module M", "def x : 𝟙 := tt", "def y : 𝟙 := x", "compute x"]
    case modsOf [src] of
      [m] -> resultsOf (checkModule (Foil.NameRange (-1) (-1)) emptyEnv m)
        `shouldBe` [ EnteredModule "M", Defined "x" []
                   , Failed "cannot define y: exhausted name range [-1..-1]", Computed "tt" ]
      _ -> expectationFailure "expected one module"

  it "loads a client whose original stripe now holds an interactive definition" $
    withCache "interactive" $ \dir -> do
      let cache = Just dir
      _ <- buildModules Sequential cache (modsOf [srcP, srcQ])
      result <- buildModulesWith Sequential cache (modsOf [srcP]) $ \registry env _ -> do
        let live = sessionOver registry env
            (s1, _) = replStep "def x : 𝟙 → 𝟙 := λ y ⇒ y" live
        (s2, rs) <- replImport cache "Q" s1
        pure (rs, snd (replStep "compute x q" s2))
      result `shouldBe` Right ([LoadedModule "Q", Imported "Q"], [Computed "tt"])

  it "reports exhaustion when the session reserves every negative name" $
    withCache "exhausted" $ \dir -> do
      let cache = Just dir
          live = beginRepl (Foil.NameRange minBound (-1)) emptyEnv
      _ <- buildModules Sequential cache (modsOf [srcP])
      (_, rs) <- replImport cache "P" live
      rs `shouldBe` [Failed "no free stripe for P"]

  it "skips an unused range from an earlier import" $
    withCache "pending" $ \dir -> do
      let cache = Just dir
          session = stripeRange (StripeIndex 9)
          earlier = stripeRange (StripeIndex 0)
          evidence = Blocks.composeExtWithin (Blocks.extWithinRefl session)
                                              (Blocks.extWithinRefl earlier)
      _ <- buildModules Sequential cache (modsOf [srcP])
      case Blocks.resumeBlock session evidence of
        Nothing -> expectationFailure "the evidence covers the session"
        Just block -> do
          let live = Repl (ModuleEnv block emptyEnv)
          (Repl me, rs) <- replImport cache "P" live
          rs `shouldBe` [LoadedModule "P", Imported "P"]
          Blocks.blockRange (moduleBlock me) `shouldBe` session
          fmap Foil.nameId (Map.lookup "base" (envDeclared (moduleEnv me)))
            `shouldBe` Just (Foil.nameRangeLo (stripeRange (StripeIndex 1)))
