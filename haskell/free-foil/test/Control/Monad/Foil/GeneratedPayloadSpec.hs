{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- The generic instance below deliberately omits its associated type.
{-# OPTIONS_GHC -Wno-missing-methods #-}

-- | Neither a generated wrapper around Nikolai Kudasov's telescope nor
-- an instance missing its declaration may silently inherit 'NoPayload'.
module Control.Monad.Foil.GeneratedPayloadSpec (spec) where

import           Control.Exception               (TypeError (..), evaluate)
import           Control.Monad.Foil
import           Control.Monad.Foil.TH           (deriveCoSinkable)
import           Control.Monad.Foil.Telescope
import           Control.Monad.Free.Foil         (AST (..))
import           Control.Monad.Free.Foil.Example (Expr)
import           Data.List                       (isInfixOf)
import           Generics.Kind.TH                (deriveGenericK)
import           Test.Hspec

data Wrapped (n :: S) (l :: S) where
  Wrap :: Telescope String Expr n l -> Wrapped n l

deriveCoSinkable ''Wrapped

data Wild (n :: S) (l :: S) where
  Wild :: Wild n n

deriveGenericK ''Wild
instance SinkableK Wild
instance HasNameBinders Wild
instance CoSinkable Wild

spec :: Spec
spec = do
  it "deriveCoSinkable rejects a nested pattern with scoped fields" $
    evaluate open `shouldThrow` payloadError
  it "requires a payload declaration even with generic defaults" $
    evaluate (foldMapPayloads (const [()]) Wild) `shouldThrow` payloadError
  describe "a telescope needs the substitution before its first field" $ do
    it "rejects withRefreshedPattern" $
      evaluate (withRefreshedPattern emptyScope tele use) `shouldThrow` payloadError
    it "rejects withFreshPattern" $
      evaluate (withFreshPattern emptyScope tele use) `shouldThrow` payloadError
    it "rejects functional withRefreshedPattern'" $
      evaluate (withRefreshedPattern' emptyScope tele useFunction) `shouldThrow` payloadError
  where
    tele = TelescopeEmpty :: Telescope String Expr VoidS VoidS
    use extend _ _ = extend (voidSubst :: Substitution Expr VoidS VoidS) `seq` ()
    useFunction extend _ _ = extend (Var :: Name VoidS -> Expr VoidS) `seq` ()
    payloadError (TypeError msg) = "NoPayload" `isInfixOf` msg
    open = withSubstitutedPattern substitutePayload emptyScope
      (voidSubst :: Substitution Expr VoidS VoidS) (Wrap TelescopeEmpty) $
        \_ _ _ -> ()
