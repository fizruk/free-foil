{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- The generic instance below deliberately omits its associated type.
{-# OPTIONS_GHC -Wno-missing-methods #-}

-- | Neither a generated wrapper around a telescope nor an instance
-- missing its declaration may silently inherit 'NoPayload'.
module Control.Monad.Foil.GeneratedPayloadSpec (spec) where

import           Control.Exception               (TypeError (..), evaluate)
import           Control.Monad.Foil
import qualified Control.Monad.Foil.Regions      as R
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

-- Keep each deferred error in the expression forced by its own test.
tele :: Telescope String Expr VoidS VoidS
tele = TelescopeEmpty

shapeOnly :: Bool
shapeOnly = sameShape tele tele

localNames, commonLocalNames :: Maybe ()
localNames = R.withOpenedLocalNames emptyScope tele (\_ _ _ -> ())
commonLocalNames = R.withCommonLocalNames emptyScope tele tele (\_ _ _ _ -> ())

delayed, forced, functional :: ()
delayed = withRefreshedPattern emptyScope tele use
forced = withFreshPattern emptyScope tele use
functional = withRefreshedPattern' emptyScope tele $ \extend _ _ ->
  extend (Var :: Name VoidS -> Expr VoidS) `seq` ()

use :: (Substitution Expr VoidS VoidS -> Substitution Expr VoidS l)
    -> Telescope String Expr VoidS l -> Scope l -> ()
use extend _ _ = extend voidSubst `seq` ()

spec :: Spec
spec = do
  it "deriveCoSinkable rejects a nested pattern with scoped fields" $
    evaluate open `shouldThrow` payloadError
  it "requires a payload declaration even with generic defaults" $
    evaluate (foldMapPayloads (const [()]) Wild) `shouldThrow` payloadError
  it "rejects sameShape on a telescope of types" $
    evaluate shapeOnly `shouldThrow` payloadError
  describe "a telescope needs the substitution before its first field" $ do
    it "rejects withOpenedLocalNames" $
      evaluate localNames `shouldThrow` payloadError
    it "rejects withCommonLocalNames" $
      evaluate commonLocalNames `shouldThrow` payloadError
    it "rejects withRefreshedPattern" $
      evaluate delayed `shouldThrow` payloadError
    it "rejects withFreshPattern" $
      evaluate forced `shouldThrow` payloadError
    it "rejects functional withRefreshedPattern'" $
      evaluate functional `shouldThrow` payloadError
  where
    payloadError (TypeError msg) = "NoPayload" `isInfixOf` msg
    open = withSubstitutedPattern substitutePayload emptyScope
      (voidSubst :: Substitution Expr VoidS VoidS) (Wrap TelescopeEmpty) $
        \_ _ _ -> ()
