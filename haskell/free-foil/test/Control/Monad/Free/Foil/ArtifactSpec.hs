{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | Rejected applications of the artifact API, following the
-- 'shouldNotTypecheck' tests in Control.Monad.Foil.RolesSpec.
module Control.Monad.Free.Foil.ArtifactSpec (spec) where

import           Test.Hspec
import           Test.ShouldNotTypecheck          (shouldNotTypecheck)

import           Control.Monad.Foil.Telescope     (Telescope)
import           Control.Monad.Free.Foil          (AST)
import           Control.Monad.Free.Foil.Relocation (Prefix, Problem, relocateTerm)
import           Control.Monad.Free.Foil.Example  (Expr)

relocateInPrefix :: Prefix o -> AST (Telescope () Expr) Either n
                 -> Either Problem (AST (Telescope () Expr) Either o)
relocateInPrefix = relocateTerm

spec :: Spec
spec = describe "artifact relocation" $
  it "rejects a telescope with terms in its fields" $
    shouldNotTypecheck (relocateInPrefix `seq` ())
