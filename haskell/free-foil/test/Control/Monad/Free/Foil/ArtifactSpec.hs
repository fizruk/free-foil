{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | Rejected applications of the artifact API, following the
-- 'shouldNotTypecheck' tests in Control.Monad.Foil.RolesSpec.
module Control.Monad.Free.Foil.ArtifactSpec (spec) where

import           Test.Hspec
import           Test.ShouldNotTypecheck          (shouldNotTypecheck)

import qualified Control.Monad.Foil               as Foil
import           Control.Monad.Foil.Telescope     (Telescope)
import           Control.Monad.Free.Foil          (AST)
import           Control.Monad.Free.Foil.Artifact (relocateConstants)
import           Control.Monad.Free.Foil.Relocation (Prefix, Problem, relocateTerm)
import           Control.Monad.Free.Foil.Example  (Expr, ExprF)

type Term = AST (Telescope () Expr) ExprF

relocate :: Foil.NameMap n (Foil.Name o) -> Term n -> Term o
relocate = relocateConstants

relocateInPrefix :: Prefix o -> AST (Telescope () Expr) Either n
                 -> Either Problem (AST (Telescope () Expr) Either o)
relocateInPrefix = relocateTerm

spec :: Spec
spec = describe "artifact relocation" $ do
  it "rejects a telescope with terms in its fields" $
    shouldNotTypecheck (relocate `seq` ())
  it "rejects the same telescope during prefix relocation" $
    shouldNotTypecheck (relocateInPrefix `seq` ())
