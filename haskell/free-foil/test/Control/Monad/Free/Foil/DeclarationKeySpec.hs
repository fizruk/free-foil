module Control.Monad.Free.Foil.DeclarationKeySpec (spec) where

import           Data.Binary                      (decode, encode)
import qualified Data.Map                         as Map
import           Test.Hspec

import qualified Control.Monad.Foil               as F
import           Control.Monad.Foil.Blocks        (withExtendScopeRange)
import           Control.Monad.Free.Foil          (AST (..))
import           Control.Monad.Free.Foil.Artifact

type Key = Ref (String, Int) Int

public, hidden :: Key
public = Ref ("P", 1) 0
hidden = Ref ("P", 1) 1

variable :: F.Name n -> AST F.NameBinder Either n
variable = Var

spec :: Spec
spec = describe "declaration keys" $ do
  it "round-trips an owner and slot" $
    decode (encode hidden) `shouldBe` hidden

  it "keeps a hidden reference distinct from two aliases of an export" $ do
    let range = F.NameRange (-4) (-3)
        own = F.NameRange (-20) (-20)
        layout = StoredLayout own (F.NameRange 0 (-1))
    Just check <- pure $ withExtendScopeRange F.emptyScope range 2 $ \_ bs _ -> do
      [x, y] <- pure (F.namesOfPattern bs)
      let keys = F.addNameBinderList bs [public, hidden] F.emptyNameMap
          refs names = termSpellings names (variable x) <> termSpellings names (variable y)
          table = refs keys
          exports = Map.fromList [("P.x", public), ("Alias.x", public)]
          -- In the loading world the two declarations have exchanged ids.
          globals = Map.fromList [(public, y), (hidden, x)]
          plan = constantRelocation layout own table
      Map.elems (refs (fmap (const "x") keys)) `shouldBe` ["x", "x"]
      Map.elems table `shouldBe` [public, hidden]
      traverse (`Map.lookup` globals) exports `shouldBe` Just (fmap (const y) exports)
      case plan globals of
        Right (Just move) -> do
          let moved name = case relocateConstants move (variable name) of
                Var z -> F.nameId z
                Node _ -> error "expected a variable"
          map moved [x, y] `shouldBe` map F.nameId [y, x]
        _ -> expectationFailure "expected relocation"
      let replaced = Map.insert (Ref ("P", 2) 0) y (Map.delete public globals)
      case plan replaced of
        Left (UnknownConstant key) -> key `shouldBe` public
        _ -> expectationFailure "accepted a slot from another version"
    check
