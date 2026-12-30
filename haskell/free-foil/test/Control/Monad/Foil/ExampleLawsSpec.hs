{-# LANGUAGE DataKinds  #-}
{-# LANGUAGE GADTs      #-}
{-# LANGUAGE LambdaCase #-}
-- | The laws for the λ-calculus of "Control.Monad.Foil.Example", the plain
-- foil without the free monad: its hand-written 'Foil.Sinkable' instance,
-- its relative monad ('rbind'), and its 'F.substitute'. Terms are
-- generated and compared through the free foil version of the same
-- language, which has the same constructors.
module Control.Monad.Foil.ExampleLawsSpec (spec) where

import           Test.Hspec

import qualified Control.Monad.Foil                    as Foil
import qualified Control.Monad.Foil.Example            as F
import           Control.Monad.Foil.Laws
import           Control.Monad.Foil.Relative           (liftRM)
import           Control.Monad.Free.Foil               (AST (..))
import qualified Control.Monad.Free.Foil.Example       as FF
import           Control.Monad.Free.Foil.ExampleSyntax (exprSyntax)
import           Control.Monad.Free.Foil.Laws.Mirror

-- | The free foil term with the same structure.
toAST :: F.Expr n -> FF.Expr n
toAST = \case
  F.VarE x      -> Var x
  F.AppE f x    -> FF.AppE (toAST f) (toAST x)
  F.LamE b body -> FF.LamE b (toAST body)

-- | The plain foil term with the same structure.
fromAST :: FF.Expr n -> F.Expr n
fromAST = \case
  Var x          -> F.VarE x
  FF.AppE f x    -> F.AppE (fromAST f) (fromAST x)
  FF.LamE b body -> F.LamE b (fromAST body)

mirror :: Mirror Foil.NameBinder FF.ExprF F.Expr
mirror = Mirror
  { mirrorSyntax = exprSyntax genNameBinder nameBinderNames
  , mirrorFrom = fromAST
  , mirrorTo = toAST
  , mirrorSubstitute = F.substitute
  , mirrorAlphaEquiv = Nothing
  }

spec :: Spec
spec = do
  mirrorSpec mirror (\_ _ -> Holds)
  it "opens a shadowing lambda and keeps the bound occurrence with it" $
    Foil.withFresh Foil.emptyScope $ \a ->
      let scope = Foil.extendScope a Foil.emptyScope
          ident = FF.lam Foil.emptyScope (\_ x -> Var (Foil.nameOf x))
          term = Foil.sink ident
          check (FF.LamE x (Var v)) =
            (Foil.member (Foil.nameOf x) scope, v == Foil.nameOf x) `shouldBe` (False, True)
          check _ = expectationFailure "expected the identity"
      in do
        check (FF.nf scope term)
        check (toAST (F.nf scope (fromAST term)))
  it "renames a₀ to a₁ in λx₁. a₀ without capturing it" $
    Foil.withFresh Foil.emptyScope $ \a ->
      Foil.withFresh (Foil.extendScope a Foil.emptyScope) $ \x ->
        Foil.withFreshIn (Foil.NameRange 1 1) Foil.emptyScope $ \b ->
          let term = F.LamE x (F.VarE (Foil.sink (Foil.nameOf a)))
              target = Foil.extendScope b Foil.emptyScope
          in case liftRM target (const (Foil.nameOf b)) term of
            F.LamE y (F.VarE v) -> do
              Foil.nameId v `shouldBe` 1
              Foil.nameOf y `shouldNotBe` v
            _ -> expectationFailure "expected a lambda with a variable body"
