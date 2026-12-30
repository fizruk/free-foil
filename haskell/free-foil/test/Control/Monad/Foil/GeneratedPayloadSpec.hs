{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies    #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | A wrapper around Nikolai Kudasov's telescope must still substitute
-- into the types of its binders. A generated instance would skip them.
module Control.Monad.Foil.GeneratedPayloadSpec (spec) where

import           Control.Monad.Foil
import           Control.Monad.Foil.TH           (deriveCoSinkable)
import           Control.Monad.Foil.Telescope
import           Control.Monad.Free.Foil.Example (Expr)
import           Test.Hspec
import           Test.ShouldNotTypecheck         (shouldNotTypecheck)

data Wrapped (n :: S) (l :: S) where
  Wrap :: Telescope String Expr n l -> Wrapped n l

deriveCoSinkable ''Wrapped

spec :: Spec
spec = it "deriveCoSinkable rejects a nested pattern with scoped fields" $
  shouldNotTypecheck $
    withSubstitutedPattern substitutePayload emptyScope
      (voidSubst :: Substitution Expr VoidS VoidS) (Wrap TelescopeEmpty) $
        \_ _ _ -> ()
