{-# LANGUAGE DataKinds        #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs            #-}
-- | Local binders in the presence of negative ids, as in the MLTT example.
module Control.Monad.Foil.RegionsSpec (spec) where

import           Control.Monad.Foil
import qualified Control.Monad.Foil.Regions      as R
import           Control.Monad.Free.Foil         (AST (Var), ScopedAST (..))
import           Control.Monad.Free.Foil.Example (ExprF)
import           Test.Hspec

localId :: R.Fresh 'R.Local n l -> Id
localId = nameId . R.forget . R.bound

stored :: Id -> ScopedAST NameBinder ExprF VoidS
stored i = withFreshIn (NameRange i i) emptyScope $ \x -> ScopedAST x (Var (nameOf x))

-- Weakening a stored identity can introduce shadowing in the target scope.
common :: DExt VoidS n => Scope n -> Id -> Id -> Maybe (Id, Id, Id, Bool, Bool)
common scope i j =
  case (sink (stored i), sink (stored j)) of
    (ScopedAST x (Var a), ScopedAST y (Var b)) ->
      R.withCommonLocalBinder scope x y $ \fresh _ left right ->
        (localId fresh, nameId (lookupSubst left a), nameId (lookupSubst right b),
         nullSubstEntries left, nullSubstEntries right)
    _ -> error "expected two identities"

spec :: Spec
spec = do
  describe "regional allocation" $ do
    it "keeps the sign of a global when weakening under a local binder" $ do
      let result = R.withGlobal (NameRange (-3) (-1)) emptyScope $ \g ->
            R.withLocal (extendScope (binderOf (R.forgetBinder g)) emptyScope) $ \x ->
              let b = R.forget (R.bound x)
                  a = R.forget (R.weaken (R.bound g)) `asTypeOf` b
              in case (R.classify a, R.classify b) of
                (Left u, Right v) -> (nameId (R.forget u), nameId (R.forget v))
                _ -> error "wrong regions"
      result `shouldBe` Just (Just (-3,0))
    it "rejects a reservation containing local ids" $
      R.withGlobal (NameRange (-1) 0) emptyScope (\_ -> ()) `shouldBe` Nothing
    it "reports exhaustion at the upper bound" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \x ->
        R.withLocal (extendScope x emptyScope) localId `shouldBe` Nothing

  describe "withOpenedLocal" $ do
    it "moves a fresh negative binder and its occurrence" $
      withFreshIn (NameRange (-3) (-3)) emptyScope $ \x ->
        R.withOpenedLocal emptyScope x (\fresh inner under ->
          let z = lookupSubst (under identitySubst) (nameOf x)
          in (localId fresh, nameId z, member z inner))
          `shouldBe` Just (0,0,True)
    it "masks an outer entry when the local id stays unchanged" $
      withFresh emptyScope $ \a ->
        withFreshIn (NameRange 1 1) emptyScope $ \b ->
          let s = extendScope b emptyScope
              env = addRename voidSubst a (nameOf b)
          in case sink (stored 0) of
            ScopedAST x (Var v) ->
              R.withOpenedLocal s x (\fresh _ under ->
                let env' = under env
                in (localId fresh, nameId (lookupSubst env' v), nullSubstEntries env'))
                `shouldBe` Just (0,0,True)
            _ -> expectationFailure "expected the identity"

  describe "withCommonLocalBinder" $ do
    it "tries the left local id first, then the right, then a new one" $ do
      common emptyScope 5 7       `shouldBe` Just (5,5,5,True,False)
      common emptyScope 5 (-3)    `shouldBe` Just (5,5,5,True,False)
      common emptyScope (-3) 7    `shouldBe` Just (7,7,7,False,True)
      common emptyScope (-3) (-2) `shouldBe` Just (0,0,0,False,False)
    it "keeps a free occurrence separate from a shadowing binder" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFreshIn (NameRange 7 7) scope $ \y ->
          case sink (stored 0) of
            ScopedAST x (Var v) ->
              R.withCommonLocalBinder scope x y (\fresh _ left right ->
                (localId fresh, nameId (lookupSubst left v),
                 nameId (lookupSubst right (sink (nameOf a)))))
                `shouldBe` Just (7,7,0)
            _ -> expectationFailure "expected the identity"
    it "skips a shadowing candidate even at the upper bound" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \a -> do
        let scope = extendScope a emptyScope
        common scope maxBound 7 `shouldBe` Just (7,7,7,False,True)
        common scope maxBound (-1) `shouldBe` Nothing
