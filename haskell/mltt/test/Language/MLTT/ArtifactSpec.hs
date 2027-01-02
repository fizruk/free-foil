{-# LANGUAGE GADTs             #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes        #-}

-- | The serialisation round trip, on the diamond of chains from
-- "Language.MLTT.LinkSpec": check modules and write artifacts in one run,
-- then start from nothing, load the artifacts instead of the sources, link,
-- and check a client on top.
module Language.MLTT.ArtifactSpec (spec) where

import           Control.Monad                (forM_)
import           Control.Monad.Foil.Registry (StripeIndex (..))
import qualified Control.Monad.Foil           as Foil
import           Control.Monad.Free.Foil.Artifact (storedConstants)
import           Data.Map                     (Map)
import qualified Data.Map                     as Map
import           Test.Hspec

import qualified Data.ByteString.Lazy.Char8   as BSL8

import           Language.MLTT.Artifact
import           Language.MLTT.Impl
import           Language.MLTT.Impl.Generated (SourceText,
                                               parseProgram, sourceLines)
import qualified Language.MLTT.Syntax.Abs     as Raw
import qualified Language.MLTT.Syntax.Print   as Raw

srcP, srcQ, srcR, srcS, srcT, srcU :: SourceText
srcP = sourceLines ["module P", "def base : 𝟙 := tt"]
srcQ = sourceLines ["module Q", "import P", "def q : 𝟙 := base"]
srcR = sourceLines ["module R", "import Q", "def r : 𝟙 := q"]
srcS = sourceLines
  [ "module S (A : 𝕌) (a : A)"
  , "import P"
  , "def s : A → A := λ u ⇒ a"
  , "def sbase : 𝟙 := base"
  ]
srcT = sourceLines ["module T", "import S", "def t : 𝟙 → 𝟙 := s 𝟙 sbase"]
srcU = sourceLines ["module U", "import R", "import T", "compute t r"]

oneModule :: SourceText -> Raw.Module
oneModule src = case parseProgram src of
  Right (Raw.AProgram _ [Raw.UnitModule _ m]) -> m
  Right _                    -> error "expected exactly one module"
  Left err                   -> error err

mP, mQ, mR, mS, mT, mU :: Raw.Module
mP = oneModule srcP
mQ = oneModule srcQ
mR = oneModule srcR
mS = oneModule srcS
mT = oneModule srcT
mU = oneModule srcU

-- | Check modules sequentially (they are given in build order) and produce
-- an artifact for each, exactly as a caching driver would.
artifactsOf :: [Raw.Module] -> Map Raw.VarIdent ModuleArtifact
artifactsOf = go (0 :: Int) Map.empty emptyEnv
  where
    go :: Foil.Distinct n
       => Int -> Map Raw.VarIdent ModuleArtifact -> Env n -> [Raw.Module]
       -> Map Raw.VarIdent ModuleArtifact
    go _ acc _ [] = acc
    go i acc env (m : ms) =
      let importHashes =
            [ (x, artifactHash (acc Map.! x))
            | Raw.AnImport _ x <- moduleImports m ]
          cm = checkModule (stripeRange (StripeIndex i)) env m
          a  = makeArtifact (moduleName m) (stripeRange (StripeIndex i))
                 (contentHash (Raw.printTree m)) importHashes cm
       in withCheckedModule cm $ \_ env' results ->
            if succeeded results
              then go (i + 1) (Map.insert (artifactModule a) a acc) env' ms
              else error ("module failed to check: " <> show results)

arts :: Map Raw.VarIdent ModuleArtifact
arts = artifactsOf [mP, mQ, mR, mS, mT]

art :: Raw.VarIdent -> ModuleArtifact
art m = arts Map.! m

hashesOf :: [Raw.VarIdent] -> Map Raw.VarIdent ContentHash
hashesOf ms = Map.fromList [(m, artifactHash (art m)) | m <- ms]

-- | The raw name of everything a checked module can refer to, by spelling.
declaredIds :: CheckedModule c -> [(Raw.VarIdent, Int)]
declaredIds cm = withCheckedModule cm $ \_ env _ ->
  Map.toList (fmap Foil.nameId (envDeclared env))


spec :: Spec
spec = do
  describe "the wire format" $ do
    it "round-trips through encode and decode" $
      decodeArtifact (encodeArtifact (art "S")) `shouldBe` Right (art "S")

    let empty = oneModule (sourceLines ["module Empty", "compute tt"])
        save range = makeArtifact "Empty" range (contentHash (Raw.printTree empty)) []
                       (checkModule range emptyEnv empty)
    it "round-trips an empty module whose stripe starts at minBound" $ do
      let cached = save (Foil.NameRange minBound minBound)
      storedConstants (artifactLayout cached) `shouldSatisfy`
        (\(Foil.NameRange lo hi) -> lo > hi)
      decodeArtifact (encodeArtifact cached) `shouldBe` Right cached

    it "rejects a full constants range with no declarations" $ do
      let cached = save (Foil.NameRange (-1) (-1))
          layout = (artifactLayout cached) { storedConstants = Foil.NameRange minBound maxBound }
          count = 2 * (toInteger (maxBound :: Int) + 1)
      decodeArtifact (encodeArtifact cached { artifactLayout = layout })
        `shouldBe` Left ("malformed artifact: the constants range holds " <> show count
                         <> " names for 0 declarations")

    it "stores fully qualified spellings, not names" $
      map adSpelling (artifactDecls (art "S")) `shouldBe` ["s", "sbase"]

    it "rejects bytes that are not an artifact" $
      case decodeArtifact (BSL8.pack "garbage, not an artifact") of
        Left err -> err `shouldContain` "not an MLTT artifact"
        Right _  -> expectationFailure "decoded garbage"

    it "rejects version 1 artifacts with unreliable export information" $
      -- The version is the 8-byte word after the 5-byte magic.
      let bytes = encodeArtifact (art "P")
          old = BSL8.concat [BSL8.take 12 bytes, "\SOH", BSL8.drop 13 bytes]
       in case decodeArtifact old of
            Left err -> err `shouldContain` "format version 1"
            Right _  -> expectationFailure "decoded a version 1 artifact"

    it "rejects version 2 artifacts with incomplete import hashes" $
      let bytes = encodeArtifact (art "P")
          old = BSL8.concat [BSL8.take 12 bytes, "\STX", BSL8.drop 13 bytes]
       in case decodeArtifact old of
            Left err -> err `shouldContain` "format version 2"
            Right _  -> expectationFailure "decoded a version 2 artifact"

  describe "loading" $ do
    let src = sourceLines ["module M", "def x : 𝟙 := tt", "def y : 𝟙 := x", "def z : 𝟙 := y"]
        chain = artifactsOf [oneModule src] Map.! "M"
        firstId = Foil.nameRangeLo (storedConstants (artifactLayout chain))
        load i = fmap (const ()) . loadArtifact Map.empty (stripeRange (StripeIndex i)) emptyEnv
    forM_ [0, 7] $ \i -> do
      it ("rejects a later declaration in a body at stripe " <> show i) $ do
        [x,y,z] <- pure (artifactDecls chain)
        let bad = chain { artifactDecls = [x { adValue = adValue z }, y, z] }
        load i bad `shouldBe` Left ("artifact for M: x: forward reference to " <> show (firstId + 1))
      it ("checks a type before introducing its own name at stripe " <> show i) $ do
        [x,y,z] <- pure (artifactDecls chain)
        let bad = chain { artifactDecls = [x { adType = adValue y }, y, z] }
        load i bad `shouldBe` Left ("artifact for M: x: forward reference to " <> show firstId)
      it ("rejects a missing reference table entry at stripe " <> show i) $ do
        let bad = chain { artifactSpellings = Map.delete firstId (artifactSpellings chain) }
        load i bad `shouldBe` Left ("artifact for M: y: unknown reference " <> show firstId)
      it ("loads earlier declarations at stripe " <> show i) $
        load i chain `shouldBe` Right ()

    it "rejects a cached module with a duplicate declaration" $ do
      let p = oneModule (sourceLines ["module P", "def x : 𝟙 := tt", "private def y : 𝟙 := tt"])
          original = artifactsOf [p] Map.! "P"
          cached = original { artifactDecls = [d { adSpelling = "x" } | d <- artifactDecls original] }
      case loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv cached of
        Left err -> err `shouldContain` "duplicate declaration of x"
        Right _ -> expectationFailure "loaded two declarations of x"

    it "reconstructs the very names the check allocated" $
      case loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv (art "P") of
        Left err  -> expectationFailure err
        Right cmP ->
          declaredIds cmP `shouldBe`
            declaredIds (checkModule (stripeRange (StripeIndex 0)) emptyEnv mP)

    it "a module checks against a loaded import exactly as against a checked one" $
      case loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv (art "P") of
        Left err  -> expectationFailure err
        Right cmP ->
          withCheckedModule cmP $ \_ envP _ ->
            withCheckedModule (checkModule (stripeRange (StripeIndex 0)) emptyEnv mP) $ \_ envP' _ -> do
              resultsOf (checkModule (stripeRange (StripeIndex 2)) envP mS)
                `shouldBe` resultsOf (checkModule (stripeRange (StripeIndex 2)) envP' mS)
              declaredIds (checkModule (stripeRange (StripeIndex 2)) envP mS)
                `shouldBe` declaredIds (checkModule (stripeRange (StripeIndex 2)) envP' mS)

    it "rejects a stale artifact instead of linking it" $
      case loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv (art "P") of
        Left err  -> expectationFailure err
        Right cmP ->
          withCheckedModule cmP $ \_ envP _ ->
            case loadArtifact (Map.singleton "P" (ContentHash 0)) (stripeRange (StripeIndex 1)) envP (art "Q") of
              Left err -> err `shouldContain` "stale"
              Right _  -> expectationFailure "a stale artifact was accepted"

    it "refuses an occupied destination even when the stripe has spare names" $ do
      let range = stripeRange (StripeIndex 0)
      withCheckedModule (checkModule range emptyEnv mP) $ \_ env _ ->
        case loadArtifact (hashesOf ["P"]) range env (art "Q") of
          Left err -> err `shouldContain` "occupied"
          Right _  -> expectationFailure "loaded Q in P's stripe"

    it "refuses a destination too small for the declarations" $
      case loadArtifact Map.empty (Foil.NameRange (-1) (-2)) emptyEnv (art "P") of
        Left err -> err `shouldContain` "too small"
        Right _  -> expectationFailure "loaded P in an empty range"

    it "loads at a moved stripe: the relocation case" $
      case loadArtifact Map.empty (stripeRange (StripeIndex 7)) emptyEnv (art "P") of
        Left err  -> expectationFailure err
        Right cmP -> do
          let Foil.NameRange lo _ = stripeRange (StripeIndex 7)
          map snd (declaredIds cmP) `shouldBe` [lo]
          withCheckedModule cmP $ \_ envP _ ->
            resultsOf (checkModule (stripeRange (StripeIndex 1)) envP mQ)
              `shouldBe` [EnteredModule "Q", Defined "q" []]

  describe "an import used only in a module parameter type" $ do
    -- Discharge puts A in the domain of a Pi. The value binds x under
    -- the same local id whether or not A moves.
    let types = oneModule (sourceLines ["module Types", "def A : 𝕌 := 𝟙"])
        client = oneModule (sourceLines
          ["module Client (x : A)", "import Types", "def k : 𝟙 → 𝟙 := λ _ ⇒ x"])
        stored = artifactsOf [types, client]
        imported = stored Map.! "Types"
        cached = stored Map.! "Client"
        range = stripeRange (StripeIndex 1)
        checkAt i = do
          let target = stripeRange (StripeIndex i)
              checked = checkModule target emptyEnv types
              current = makeArtifact "Types" target (artifactSource imported) [] checked
              imports = [("Types", artifactHash current)]
              Foil.NameRange lo _ = target
          withCheckedModule checked $ \_ env _ -> do
            let save = makeArtifact "Client" range (artifactSource cached) imports
                fresh = checkModule range env client
                expected = save fresh
                loaded = loadArtifact (Map.fromList imports) range env cached
            succeeded (resultsOf fresh) `shouldBe` True
            artifactSpellings expected `shouldBe` Map.singleton lo "A"
            fmap save loaded `shouldBe` Right expected
    it "agrees with a fresh check when A keeps its name" $ checkAt 0
    it "agrees with a fresh check when A moves" $ checkAt 7

  describe "canonical across worlds" $ do
    it "produces the same artifact whatever else was checked around it" $
      -- 'art "S"' comes from the sequential run, where Q was in scope when S
      -- was checked; here S is checked with only P around. Byte-identical
      -- artifacts, and hence hashes, are what let a cache survive changes
      -- elsewhere in the module graph.
      withCheckedModule (checkModule (stripeRange (StripeIndex 0)) emptyEnv mP) $ \_ envP _ ->
        makeArtifact (moduleName mS) (stripeRange (StripeIndex 3))
            (contentHash (Raw.printTree mS))
            [(moduleName mP, artifactHash (art "P"))]
            (checkModule (stripeRange (StripeIndex 3)) envP mS)
          `shouldBe` art "S"

    it "a loaded module serialises back to the very same artifact" $
      let roundTrip = do
            cmP <- loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv (art "P")
            withCheckedModule cmP $ \_ envP _ -> do
              cmS <- loadArtifact (hashesOf ["P"]) (stripeRange (StripeIndex 3)) envP (art "S")
              Right (makeArtifact (moduleName mS) (stripeRange (StripeIndex 3))
                       (contentHash (Raw.printTree mS))
                       [(moduleName mP, artifactHash (art "P"))] cmS)
       in roundTrip `shouldBe` Right (art "S")

  describe "the full diamond from cache" $
    it "loads both chains, links them, and checks the client on top" $
      let run = do
            cmP <- loadArtifact Map.empty (stripeRange (StripeIndex 0)) emptyEnv (art "P")
            withCheckedModule cmP $ \_ envP _ -> do
              cmQ <- loadArtifact (hashesOf ["P"]) (stripeRange (StripeIndex 1)) envP (art "Q")
              chainQR <- loadArtifactAfter (hashesOf ["Q"]) (stripeRange (StripeIndex 3)) cmQ (art "R")
              cmS <- loadArtifact (hashesOf ["P"]) (stripeRange (StripeIndex 2)) envP (art "S")
              chainST <- loadArtifactAfter (hashesOf ["S"]) (stripeRange (StripeIndex 4)) cmS (art "T")
              let registry = Map.fromList
                    [ (moduleName mP, StripeIndex 0), (moduleName mQ, StripeIndex 1)
                    , (moduleName mS, StripeIndex 2), (moduleName mR, StripeIndex 3)
                    , (moduleName mT, StripeIndex 4) ]
              linkModules chainQR chainST $ \envU -> goModules registry envU [mU]
       in run `shouldBe` Right [EnteredModule "U", Computed "tt"]
