{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}

module Control.Monad.Foil.RestrictionSpec (spec) where

import           Control.Monad                    (forM_)
import           Control.Monad.Foil
import           Control.Monad.Foil.Restriction
import           Control.Monad.Foil.Telescope    (Telescope (..), closeAndThin,
                                                  openThinned, telescopePayloads)
import           Control.Monad.Free.Foil         (AST (..), ScopedAST (..), unsinkAST)
import           Data.Maybe                      (isNothing)
import           Control.Monad.Free.Foil.Example (ExprF)
import           Data.List                       (subsequences, (\\))
import           Generics.Kind.TH                (deriveGenericK)
import           Test.Hspec

newtype Uses n = Uses [Name n]
  deriving (Eq, Show)

instance Restrictable Uses where
  restrictOne t (Uses xs) = Uses <$> traverse (project t) xs

-- The body is retained. An invalid cache can be discarded.
data Memo n = Memo (Uses n) (Maybe (Uses n))
  deriving (Eq, Show)

instance Sinkable Memo where
  sinkabilityProof w (Memo body cached) = Memo (move body) (fmap move cached)
    where move (Uses xs) = Uses (map (weakenName w) xs)

instance PayloadSupport Memo where
  payloadSupport (Memo body cached) = supportOf body <> foldMap supportOf cached

instance Restrictable Memo where
  restrictOne t (Memo body cached) =
    Memo <$> restrictOne t body <*> pure (cached >>= either (const Nothing) Just . restrictOne t)

data Entry n = Entry Int (Name n) (AST NameBinder Either n) (Memo n)

deriveGenericK ''Entry

instance Restrictable Entry where
  restrictOne = grestrictOne
  restrictAll = grestrictAll
  supportOf = gsupportOf

ident :: ScopedAST NameBinder ExprF VoidS
ident = withFresh emptyScope $ \x -> ScopedAST x (Var (nameOf x))

spec :: Spec
spec = do
  it "reports each missing name once, even when occurrences repeat" $
    withFresh emptyScope $ \a ->
      withFresh (extendScope a emptyScope) $ \b -> do
        let x = sink (nameOf a)
            y = nameOf b
            term = Uses [y, x, y]
        restrictTo emptyScope term `shouldBe` Left y
        case restrictToAll emptyScope term of
          Left missing -> nameSetToList missing `shouldBe` [x, y]
          Right _ -> expectationFailure "both names are missing"

  it "keeps the original target when retrying" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
      in withFresh scope $ \b -> do
        let x = sink (nameOf a)
            y = nameOf b
        case restrictToAll scope (Uses [y, x]) of
          Left missing -> nameSetToList missing `shouldBe` [y]
          Right _ -> expectationFailure "the second name is missing"

  it "keeps repeated occurrences and drops a cache that no longer fits" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
      in withFresh scope $ \b -> do
        let x = nameOf a
            term = Memo (Uses [sink x, sink x]) (Just (Uses [nameOf b]))
        nameSetToList (supportOf term) `shouldBe` [sink x]
        case restrictToAll scope term of
          Right result -> result `shouldBe` Memo (Uses [x, x]) Nothing
          Left _ -> expectationFailure "only the cache needs the second name"

  it "counts a cached name when restriction reuses the whole AST" $
    withFresh emptyScope $ \a ->
      let small = extendScope a emptyScope
      in withFresh small $ \b ->
        withFresh (extendScope b small) $ \x -> do
          let ty = Memo (Uses [sink (nameOf a)]) (Just (Uses [nameOf b]))
              tele = TelescopeCons () ty x TelescopeEmpty
              scoped = ScopedAST tele (Var (nameOf x))
              term = Node (Left scoped)
          nameSetToList (supportOf ty) `shouldBe` [sink (nameOf a)]
          nameSetToList (supportOf scoped) `shouldBe` [sink (nameOf a), nameOf b]
          case restrictToAll small scoped of
            Left missing -> nameSetToList missing `shouldBe` [nameOf b]
            Right _ -> expectationFailure "the stored field still mentions b"
          isNothing (unsinkAST small term) `shouldBe` True

  it "omits disposable fields under a binder that shadows the retained name" $
    withFresh emptyScope $ \a ->
      withFresh (extendScope a emptyScope) $ \b ->
        case sink ident of
          ScopedAST x (Var v) -> do
            let ty = Memo (Uses [sink (nameOf a)]) (Just (Uses [nameOf b]))
                tele = TelescopeCons () ty x TelescopeEmpty
                body = nameSetSingleton v
            nameId (nameOf x) `shouldBe` nameId (nameOf a)
            nameSetToList (supportUnder x body) `shouldBe` []
            nameSetToList (supportUnder tele body) `shouldBe` [sink (nameOf a)]
            nameSetToList (supportUnderWith payloadSupport tele body)
              `shouldBe` [sink (nameOf a), nameOf b]
          _ -> expectationFailure "expected the identity"

  it "drops a cached reference when thinning removes its binder" $
    withFresh emptyScope $ \a ->
      withFresh (extendScope a emptyScope) $ \x -> do
        let plain = Memo (Uses []) Nothing
            cached = Memo (Uses []) (Just (Uses [nameOf a]))
            tele = TelescopeCons () plain a (TelescopeCons () cached x TelescopeEmpty)
            root = nameSetSingleton (nameOf x)
        case checkFreshPattern emptyScope tele of
          Nothing -> expectationFailure "both binders are fresh"
          Just fresh -> do
            case closeAndThin emptyScope fresh root of
              Left _ -> expectationFailure "only the cache needs a"
              Right saved -> openThinned saved $ \kept _ ->
                telescopePayloads (patternOf kept) `shouldBe` [plain]
            case closeAndThin emptyScope fresh (nameSetInsert (sink (nameOf a)) root) of
              Left _ -> expectationFailure "the complete telescope fits"
              Right saved -> openThinned saved $ \kept _ ->
                sink1 (telescopePayloads (patternOf kept)) `shouldBe` telescopePayloads tele

  it "finds support inside a shadowing binder without distinctness" $
    withFresh emptyScope $ \a ->
      case sink ident of
        ScopedAST x (Var v) -> do
          case classifyBinder (extendScope a emptyScope) x of
            Shadows b -> shadowedName b `shouldBe` nameOf a
            Fresh _ -> expectationFailure "expected a shadowing binder"
          nameSetToList (supportOf (Uses [v, v])) `shouldBe` [nameOf x]
          unsinkName x v `shouldBe` Nothing
        _ -> expectationFailure "expected the identity"

  describe "restricting independent fields" $ do
    it "reports missing names across fields once" $
      withFresh emptyScope $ \a ->
        withFresh (extendScope a emptyScope) $ \b -> do
          let x = sink (nameOf a)
              y = nameOf b
              entry = Entry 3 x (Var y) (Memo (Uses [x]) Nothing)
          nameSetToList (supportOf entry) `shouldBe` [x, y]
          case restrictToAll emptyScope entry of
            Left missing -> nameSetToList missing `shouldBe` [x, y]
            Right _ -> expectationFailure "both names are missing"

    it "stops at the first missing field when one name suffices" $
      withFresh emptyScope $ \a ->
        case restrictTo emptyScope (Entry 3 (nameOf a) undefined undefined) of
          Left x -> x `shouldBe` nameOf a
          Right _ -> expectationFailure "the first name is missing"

    it "rebuilds the record and lets a field discard its cache" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFresh scope $ \b -> do
          let x = sink (nameOf a)
              entry = Entry 3 x (Var x) (Memo (Uses [x]) (Just (Uses [nameOf b])))
          nameSetToList (supportOf entry) `shouldBe` [x]
          case restrictToAll scope entry of
            Right (Entry 3 y (Var z) memo) -> do
              [y, z] `shouldBe` replicate 2 (nameOf a)
              memo `shouldBe` Memo (Uses [nameOf a]) Nothing
            _ -> expectationFailure "only the cache needs the second name"

  describe "restricting a name set" $ do
    it "agrees with set difference for every source set and target" $
      withFreshIn (NameRange (-3) (-3)) emptyScope $ \a ->
        let sa = extendScope a emptyScope
        in withFresh sa $ \b ->
          withFreshIn (NameRange 7 7) (extendScope b sa) $ \c -> do
            let names = [sink (nameOf a), sink (nameOf b), nameOf c]
            forM_ (subsequences names) $ \used ->
              forM_ (subsequences names) $ \kept ->
                withRestrictedScope (nameSetFromList kept) $ \target -> do
                  let xs = nameSetFromList used
                      missing = used \\ kept
                      ids = map nameId . nameSetToList
                  nameSetToList (supportOf xs) `shouldBe` used
                  case (restrictTo target xs, restrictToAll target xs) of
                    (Right one, Right allNames) -> do
                      missing `shouldBe` []
                      ids one `shouldBe` ids xs
                      ids allNames `shouldBe` ids xs
                    (Left one, Left allNames) -> do
                      one `shouldSatisfy` (`elem` missing)
                      nameSetToList allNames `shouldBe` missing
                    _ -> expectationFailure "the two restriction methods disagree"
