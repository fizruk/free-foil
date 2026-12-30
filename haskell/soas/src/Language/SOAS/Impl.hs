{-# OPTIONS_GHC -Wno-orphans -Wno-redundant-constraints #-}
{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE FlexibleContexts         #-}
{-# LANGUAGE ScopedTypeVariables         #-}
{-# LANGUAGE TypeFamilies         #-}
{-# LANGUAGE DeriveGeneric         #-}
{-# LANGUAGE StandaloneDeriving         #-}
{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs             #-}
{-# LANGUAGE KindSignatures    #-}
{-# LANGUAGE LambdaCase        #-}
{-# LANGUAGE PatternSynonyms   #-}
{-# LANGUAGE RankNTypes        #-}
{-# LANGUAGE TemplateHaskell   #-}
-- | Functions over Second-Order Abstract Syntax (SOAS)
-- represented using scope-safe Haskell types (via Free Foil).
module Language.SOAS.Impl where


import Data.List (find)
import Data.Bitraversable (bitraverse)
import qualified Control.Monad.Foil as Foil
import           Control.Monad.Free.Foil
import Language.SOAS.Impl.Generated
import qualified Language.SOAS.Syntax.Abs    as Raw
import qualified Language.SOAS.Syntax.Lex    as Raw
import qualified Language.SOAS.Syntax.Par    as Raw
import qualified Language.SOAS.Syntax.Print  as Raw
import           System.Exit                     (exitFailure)

-- $setup
-- >>> :set -XOverloadedStrings
-- >>> :set -XDataKinds
-- >>> import qualified Control.Monad.Foil as Foil
-- >>> import Control.Monad.Free.Foil
-- >>> import Data.String (fromString)

-- * Standard Types

-- | Standard terms with source code location annotations.
type Term = Term' Raw.BNFC'Position
-- | Standard types with source code location annotations.
type Type = Type' Raw.BNFC'Position

-- | Standard metavariable substitutions with source code location annotations.
type Subst = Subst' Raw.BNFC'Position Foil.VoidS
-- | Standard unification constraints with source code location annotations.
type Constraint = Constraint' Raw.BNFC'Position Foil.VoidS
-- | Standard operator typings with source code location annotations.
type OpTyping = OpTyping' Raw.BNFC'Position Foil.VoidS

-- * Metavariable substitutions

-- | Lookup a substitution by its 'Raw.MetaVarIdent'.
--
-- >>> lookupSubst "?m" ["?n[] ↦ Zero()", "?m[x y] ↦ App(y, x)"]
-- Just ?m [x0 x1] ↦ App (x1, x0)
lookupSubst :: Raw.MetaVarIdent -> [Subst] -> Maybe Subst
lookupSubst m = find $ \(Subst _loc m' _ _) -> m == m'

-- | Apply metavariable substitutions to a term. Check the arity of each
-- occurrence of a substituted metavariable, including nested arguments.
--
-- >>> applySubsts Foil.emptyScope ["?m[x y] ↦ Lam(z. App(z, App(x, y)))"] "Lam(x. ?m[App(x, ?m[x, x]), x])"
-- Right Lam (x0 . Lam (x2 . App (x2, App (App (x0, Lam (x2 . App (x2, App (x0, x0)))), x0))))
--
-- >>> applySubsts Foil.emptyScope ["?m[x y] ↦ App(y, x)"] "Lam(f. Lam(x. ?m[?m[x, f], f]))"
-- Right Lam (x0 . Lam (x1 . App (x0, App (x0, x1))))
applySubsts :: Foil.Distinct n => Foil.Scope n -> [Subst] -> Term n -> Either Foil.ArityError (Term n)
applySubsts scope substs term =
  case term of
    MetaVar _loc m args | Just (Subst _ _ binders body) <- lookupSubst m substs -> do
      args' <- traverse (applySubsts scope substs) args
      substitutePattern scope Foil.voidSubst binders args' body
    Var{} -> Right term
    Node node -> Node <$> bitraverse goScoped (applySubsts scope substs) node
  where
    goScoped (ScopedAST binders body) =
      Foil.withOpenedNames scope binders $ \fresh inner under ->
        let body' = substitute inner (under Foil.identitySubst) body
        in ScopedAST (Foil.patternOf fresh) <$> applySubsts inner substs body'

-- | A simultaneous substitution must satisfy all constraints. An arity
-- mismatch makes the result false. Use 'checkSolution' for the reason.
--
-- >>> isSolutionFor ["?m[x y] ↦ App(y, x)"] ["∀ f x. ?m[?m[x, f], f] = App(f, App(f, x))"]
-- True
-- >>> isSolutionFor ["?m[x y] ↦ App(y, x)"] ["∀ f x y. ?m[?m[x, f], f] = App(f, App(f, y))"]
-- False
--
-- >>> isSolutionFor ["?m[x] ↦ Lam(f. App(f, x))"] ["∀ x. ?m[?m[x]] = Lam(f. App(f, Lam(f. App(f, x))))"]
-- True
-- >>> isSolutionFor ["?m[x] ↦ Lam(f. App(f, x))"] ["∀ y x. ?m[?m[x]] = Lam(f. App(f, Lam(f. App(f, y))))"]
-- False
--
-- The binders of an operator argument are paired by position, also when the
-- two sides name them differently (here @x1 x2@ in the solution, which is
-- parsed under the parameter @y@, and @x0 x1@ on the right-hand side):
--
-- >>> isSolutionFor ["?m[y] ↦ Lam2(a b. b)"] ["∀ . ?m[Z()] = Lam2(a b. b)"]
-- True
-- >>> isSolutionFor ["?m[y] ↦ Lam2(a b. b)"] ["∀ . ?m[Z()] = Lam2(a b. a)"]
-- False
isSolutionFor :: [Subst] -> [Constraint] -> Bool
isSolutionFor substs constraints = checkSolution substs constraints == Right True

-- | Distinguish an arity mismatch from a well-formed equation that fails.
--
-- >>> checkSolution ["?m[x] ↦ x"] ["∀ . ?m[] = Z()"]
-- Left Missing
-- >>> checkSolution ["?m[x] ↦ x"] ["∀ . ?m[Z(), W()] = Z()"]
-- Left Surplus
-- >>> checkSolution ["?m[x] ↦ x"] ["∀ . ?m[Z()] = W()"]
-- Right False
checkSolution :: [Subst] -> [Constraint] -> Either Foil.ArityError Bool
checkSolution substs constraints = and <$> traverse isSatisfied constraints
  where
    isSatisfied (ConstraintEq _loc binders l r) =
      Foil.withOpenedNames Foil.emptyScope binders $ \_ scope under ->
        let rename = under Foil.voidSubst
            apply = applySubsts scope substs . substitute scope rename
        in alphaEquiv scope <$> apply l <*> apply r

-- * Entrypoint

-- | A SOAS interpreter implemented via the free foil.
defaultMain :: IO ()
defaultMain = do
  input <- getContents
  case Raw.pTermTyping (Raw.tokens input) of
    Left err -> do
      putStrLn err
      exitFailure
    Right typing -> putStrLn (Raw.printTree typing)
