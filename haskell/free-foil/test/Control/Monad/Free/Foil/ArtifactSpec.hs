{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | Rejected applications of the artifact API, following Nikolai Kudasov's
-- 'shouldNotTypecheck' tests in Control.Monad.Foil.RolesSpec.
module Control.Monad.Free.Foil.ArtifactSpec (spec) where

import           Test.Hspec
import           Test.ShouldNotTypecheck          (shouldNotTypecheck)

import qualified Control.Monad.Foil               as Foil
import           Control.Monad.Foil.Telescope     (Telescope)
import           Control.Monad.Free.Foil          (AST)
import           Control.Monad.Free.Foil.Artifact (relocateConstants)
import           Control.Monad.Free.Foil.Example  (Expr, ExprF)

type Term = AST (Telescope () Expr) ExprF

relocate :: Foil.NameMap n (Foil.Name o) -> Term n -> Term o
relocate = relocateConstants

spec :: Spec
spec = describe "relocateConstants" $
  it "rejects a telescope with terms in its fields" $
    shouldNotTypecheck (relocate `seq` ())
