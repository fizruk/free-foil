{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs     #-}

module Control.Monad.Foil.RestrictionSpec (spec) where

import           Control.Monad                    (forM_)
import           Control.Monad.Foil
import           Control.Monad.Foil.Restriction
import           Control.Monad.Free.Foil         (AST (..), ScopedAST (..))
import           Control.Monad.Free.Foil.Example (ExprF)
import           Data.List                       (subsequences, (\\))
import           Test.Hspec

newtype Uses n = Uses [Name n]
  deriving (Eq, Show)

instance Restrictable Uses where
  restrictOne t (Uses xs) = Uses <$> traverse (project t) xs

-- The body is retained. An invalid cache can be discarded.
data Memo n = Memo (Uses n) (Maybe (Uses n))
  deriving (Eq, Show)

instance Restrictable Memo where
  restrictOne t (Memo body cached) =
    Memo <$> restrictOne t body <*> pure (cached >>= either (const Nothing) Just . restrictOne t)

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
