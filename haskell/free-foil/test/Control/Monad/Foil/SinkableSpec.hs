{-# LANGUAGE DataKinds            #-}
{-# LANGUAGE DeriveFunctor        #-}
{-# LANGUAGE FlexibleContexts     #-}
{-# LANGUAGE FlexibleInstances    #-}
{-# LANGUAGE TemplateHaskell      #-}
{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE UndecidableInstances #-}

-- | A record of sinkable fields is itself sinkable, with nothing written by
-- hand: 'deriveGenericK' plus empty 'SinkableK' and 'Sinkable' instances,
-- and the whole record then sinks in one coercion. This is the supported
-- alternative to a private @unsafeCoerce@ helper for environment records.
-- (A record holding the 'Scope' itself is refused — no @SinkableK Scope@ —
-- which is exactly the field such a helper would coerce unsoundly.)
module Control.Monad.Foil.SinkableSpec (spec) where

import           Data.Bifunctor.TH       (deriveBifunctor)
import qualified Data.Map                as Map
import           Generics.Kind.TH        (deriveGenericK)
import           Test.Hspec

import           Control.Monad.Foil
import qualified Control.Monad.Foil.Regions as R
import           Control.Monad.Free.Foil (AST (Var))

-- | A miniature term type, enough for a table of terms in the record.
data ExprSig scope term = AppSig term term | LamSig scope
  deriving (Functor)
deriveBifunctor ''ExprSig

type Expr = AST NameBinder ExprSig

-- | The shape of a type checker's environment: scope-free fields next to
-- names, terms, tables, and pairs whose first component is scope-free.
data Env (n :: S) = Env
  { envDepth   :: Int
  , envNames   :: [Name n]
  , envTable   :: Map.Map String (Expr n)
  , envGoal    :: Maybe (Expr n, Expr n)
  , envSpelled :: [(String, Name n)]
  }

deriveGenericK ''Env

instance SinkableK Env
instance Sinkable Env

data Entry n = Entry (R.GlobalName n) (R.LocalName n) (Expr n)

deriveGenericK ''Entry

instance SinkableK Entry
instance Sinkable Entry

entryIds :: Entry n -> Maybe (Id, Id, Id)
entryIds (Entry g x (Var y)) = Just (nameId (R.forget g), nameId (R.forget x), nameId y)
entryIds _                   = Nothing

-- | 'sink', with the target scope pinned by a binder the caller holds.
sunkVia :: (Sinkable e, DExt n l) => NameBinder n l -> e n -> e l
sunkVia _ = sink

via :: DExt n l => NameBinder n l -> Weakening n l
via _ = weakening

spec :: Spec
spec = do
  describe "weakening" $ do
    it "preserves the id through identity and composition" $
      withFresh emptyScope $ \x ->
        let s = extendScope x emptyScope in
        withFresh s $ \y ->
          withFresh (extendScope y s) $ \z -> do
            let w = composeWeakening (via y) (via z)
                a = nameOf x
            weakenName identityWeakening a `shouldBe` a
            weakenName w a `shouldBe` weakenName (via z) (weakenName (via y) a)
            nameId (weakenName w a) `shouldBe` nameId a
    it "keeps both occurrences when a copied binder shadows a target name" $
      withFresh emptyScope $ \x ->
        let s = extendScope x emptyScope in
        withFresh s $ \y ->
          withFresh s $ \z ->
            underBinder (via z) y $ \w y' -> do
              nameId (nameOf y') `shouldBe` nameId (nameOf z)
              weakenName w (nameOf y) `shouldBe` nameOf y'
              nameId (weakenName w (sunkVia y (nameOf x))) `shouldBe` nameId (nameOf x)

  describe "regional names" $
    it "keeps the global, local, and term ids in a derived instance" $ do
      let result = R.withGlobal (NameRange (-3) (-1)) emptyScope $ \g ->
            let s = extendScope (binderOf (R.forgetBinder g)) emptyScope
            in R.withLocal s $ \x ->
              let a = R.weaken (R.bound g)
                  b = R.bound x
                  entry = Entry a b (Var (R.forget b))
              in withFresh (extendScope (binderOf (R.forgetBinder x)) s) $ \y -> do
                let copied@(Entry g' _ _) = sinkabilityProof (via y) entry
                map R.forget (sink1 [a]) `shouldBe` [R.forget g']
                entryIds copied `shouldBe` Just (-3, 0, 0)
                entryIds (sunkVia y entry) `shouldBe` Just (-3, 0, 0)
      case result of
        Just (Just check) -> check
        _ -> expectationFailure "expected a global and a local binder"

  describe "a record of sinkable fields" $
    it "derives Sinkable and sinks whole, contents untouched" $
      withFresh emptyScope $ \binder ->
        let x = nameOf binder
            env = Env 7 [x] (Map.singleton "f" (Var x)) (Just (Var x, Var x)) [("x", x)]
         in withFresh (extendScope binder emptyScope) $ \binder2 -> do
              let env' = sunkVia binder2 env   -- one coercion for the whole record
              envDepth env' `shouldBe` 7
              map nameId (envNames env') `shouldBe` [nameId x]
              Map.keys (envTable env') `shouldBe` ["f"]
              [nameId y | (_, y) <- envSpelled env'] `shouldBe` [nameId x]
              case envGoal env' of
                Just (Var a, Var b) -> (nameId a, nameId b) `shouldBe` (nameId x, nameId x)
                _                   -> expectationFailure "the goal lost its shape"
