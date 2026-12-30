{-# LANGUAGE DataKinds       #-}
{-# LANGUAGE GADTs           #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Helpers for 'Foil.NameMap' and 'Foil.NameBinderList'.
module Control.Monad.Foil.NameMapSpec (spec) where

import           Data.Foldable                  (toList)
import           Data.Maybe                     (isNothing)
import           Test.Hspec

import qualified Control.Monad.Foil              as Foil
import           Control.Monad.Free.Foil         (AST (Var))
import           Control.Monad.Free.Foil.Example (Expr, pattern LamE)

-- Weaken a closed identity in Nikolai Kudasov's λ-calculus example.
-- Its binder keeps id 0, even in a scope that already contains id 0.
identity :: Expr Foil.VoidS
identity = Foil.withFresh Foil.emptyScope $ \x -> LamE x (Var (Foil.nameOf x))

-- | The raw names bound by a list of binders, outermost first.
binderIds :: Foil.NameBinderList n l -> [Int]
binderIds Foil.NameBinderListEmpty = []
binderIds (Foil.NameBinderListCons binder binders) =
  Foil.nameId (Foil.nameOf binder) : binderIds binders

spec :: Spec
spec = do
  describe "withFreshNameBinderList" $ do
    it "binds each value to a fresh binder, in order" $
      Foil.withFreshNameBinderList "abc" Foil.emptyScope Foil.emptyNameMap $
        \_scope binders nameMap -> do
          binderIds binders `shouldBe` [0, 1, 2]   -- a fresh name is max scope + 1
          toList nameMap `shouldBe` "abc"

    it "binds nothing when there is nothing to bind" $
      Foil.withFreshNameBinderList ([] :: [Int]) Foil.emptyScope Foil.emptyNameMap $
        \_scope binders nameMap -> do
          binderIds binders `shouldBe` []
          toList nameMap `shouldBe` []

  describe "extendScopeBinders" $
    it "keeps one visible name when a binder shadows an outer name" $
      Foil.withFresh Foil.emptyScope $ \x ->
        case Foil.sink identity of
          LamE y (Var v) -> do
            let bound = Foil.getNameBinders y
                scope = Foil.extendScopeBinders bound (Foil.extendScope x Foil.emptyScope)
            Foil.nameSetMember v (Foil.nameSetOfBinders bound) `shouldBe` True
            Foil.nameSetSize (Foil.scopeToNameSet scope) `shouldBe` 1
          _ -> expectationFailure "expected the identity"

  describe "insertNameBinders" $ do
    it "counts occurrences even when the second binder hides the first" $
      Foil.withFresh Foil.emptyScope $ \x ->
        case Foil.sink identity of
          LamE y (Var v) -> do
            let pair = Foil.NameBinderListCons x (Foil.NameBinderListCons y Foil.NameBinderListEmpty)
                visible xs = Foil.lookupName v <$> Foil.insertNameBinders pair xs Foil.emptyNameMap
            visible "x" `shouldBe` Left Foil.Missing
            visible [error "hidden", 'y'] `shouldBe` Right 'y'
            visible (repeat 'z') `shouldBe` Left Foil.Surplus
          _ -> expectationFailure "expected the identity"

    it "uses binding order when ids decrease" $
      Foil.withFreshIn (Foil.NameRange 9 9) Foil.emptyScope $ \x ->
        Foil.withFreshIn (Foil.NameRange 3 3) (Foil.extendScope x Foil.emptyScope) $ \y -> do
          let pair = Foil.NameBinderListCons x (Foil.NameBinderListCons y Foil.NameBinderListEmpty)
              entries = Foil.insertNameBinders pair "xy" Foil.emptyNameMap
              ids = Foil.insertNameBindersWith (Foil.nameId . Foil.nameOf) pair Foil.emptyNameMap
          fmap (Foil.lookupName (Foil.nameOf y)) entries `shouldBe` Right 'y'
          fmap (Foil.lookupName (Foil.sink (Foil.nameOf x))) entries `shouldBe` Right 'x'
          Foil.lookupName (Foil.nameOf y) ids `shouldBe` 3
          Foil.lookupName (Foil.sink (Foil.nameOf x)) ids `shouldBe` 9

    it "checks only the first surplus cell for an empty pattern" $ do
      let run xs = toList <$> Foil.insertNameBinders Foil.NameBinderListEmpty xs Foil.emptyNameMap
      run "" `shouldBe` Right ""
      run ('x' : error "tail") `shouldBe` Left Foil.Surplus

    it "can build the map before evaluating the entries" $
      Foil.withFresh Foil.emptyScope $ \x ->
        let env = Foil.insertNameBindersWith (const (error "entry")) x Foil.emptyNameMap
        in Foil.member (Foil.nameOf x) (Foil.nameMapToScope env) `shouldBe` True

  describe "popNameBinder" $
    it "undoes addNameBinder" $
      Foil.withFreshBinder Foil.emptyScope $ \binder ->
        let nameMap = Foil.addNameBinder binder 'x' Foil.emptyNameMap
         in toList (Foil.popNameBinder binder nameMap) `shouldBe` ""

  describe "classifyBinder" $ do
    it "keeps the outer map when the weakened identity shadows its variable" $
      Foil.withFreshBinder Foil.emptyScope $ \a -> Foil.withFreshExt a $
        let outer = Foil.addNameBinder a 'a' Foil.emptyNameMap
            scope = Foil.extendScope (Foil.binderOf a) Foil.emptyScope
        in case Foil.sink identity of
          LamE b (Var x) -> case Foil.classifyBinder scope b of
            Foil.Fresh _ -> expectationFailure "expected the binder to shadow a"
            Foil.Shadows h -> do
              let inner = Foil.shadowNameBinder h 'x' outer
              Foil.lookupName x inner `shouldBe` 'x'
              toList inner `shouldBe` toList (Foil.insertNameBinder b 'x' outer)
              toList inner `shouldBe` "x"
              Foil.lookupName (Foil.shadowedName h) outer `shouldBe` 'a'
          _ -> expectationFailure "expected the identity"

    it "can pop a fresh binder after two shadowing steps" $
      Foil.withFresh Foil.emptyScope $ \a ->
        let outer = Foil.insertNameBinder a 'a' Foil.emptyNameMap
            nested :: Expr Foil.VoidS
            nested = Foil.withFresh Foil.emptyScope $ \b -> LamE b (Foil.sink identity)
        in case Foil.sink nested of
          LamE b (LamE c (Var x)) ->
            let middle = Foil.insertNameBinder b 'b' outer
            in case Foil.classifyBinder (Foil.nameMapToScope middle) c of
              Foil.Fresh _ -> expectationFailure "expected the binder to shadow b"
              Foil.Shadows h -> do
                Foil.lookupName (Foil.shadowedName h) middle `shouldBe` 'b'
                let inner = Foil.shadowNameBinder h 'x' middle
                    both = Foil.NameBinderListCons b (Foil.NameBinderListCons c Foil.NameBinderListEmpty)
                Foil.lookupName x (Foil.addNameBinderList both "bx" outer) `shouldBe` 'x'
                Foil.withFreshBinder (Foil.nameMapToScope inner) $ \y -> do
                  let extended = Foil.addNameBinder y 'y' inner
                  toList extended `shouldBe` "xy"
                  Foil.lookupName x (Foil.popNameBinder y extended) `shouldBe` 'x'
          _ -> expectationFailure "expected two lambdas"

  describe "checkFreshPattern" $ do
    it "rejects a repeated id even when the outer scope is empty" $
      Foil.withFresh Foil.emptyScope $ \x ->
        case Foil.sink identity of
          LamE y _ -> do
            let pair = Foil.NameBinderListCons x (Foil.NameBinderListCons y Foil.NameBinderListEmpty)
            isNothing (Foil.checkFreshPattern Foil.emptyScope pair) `shouldBe` True
            isNothing (Foil.checkFreshPattern (Foil.extendScope x Foil.emptyScope) y) `shouldBe` True
          _ -> expectationFailure "expected the identity"

    it "pops two fresh steps above a shadow without losing the visible entry" $
      Foil.withFresh Foil.emptyScope $ \a ->
        let outer = Foil.insertNameBinder a 'a' Foil.emptyNameMap
        in case Foil.sink identity of
          LamE x (Var v) ->
            let base = Foil.insertNameBinder x 'x' outer
                scope = Foil.nameMapToScope base
            in Foil.withFreshBinder scope $ \y ->
              Foil.withFreshBinder (Foil.extendScope (Foil.binderOf y) scope) $ \z ->
                let pair = Foil.NameBinderListCons (Foil.binderOf y)
                             (Foil.NameBinderListCons (Foil.binderOf z) Foil.NameBinderListEmpty)
                in case Foil.checkFreshPattern scope pair of
                  Nothing -> expectationFailure "both steps are fresh"
                  Just fresh -> do
                    let inner = Foil.addNameBinders (Foil.patternOf fresh) "yz" base
                        restored = Foil.popNameBinders fresh inner
                    toList inner `shouldBe` "xyz"
                    toList restored `shouldBe` "x"
                    Foil.lookupName v restored `shouldBe` 'x'
          _ -> expectationFailure "expected the identity"

    it "preserves the outer scope for an empty pattern" $
      case Foil.checkFreshPattern Foil.emptyScope Foil.NameBinderListEmpty of
        Nothing -> expectationFailure "no steps to check"
        Just fresh -> Foil.withFreshPatternExt fresh $
          toList (Foil.popNameBinders fresh Foil.emptyNameMap) `shouldBe` ""

  describe "snocNameBinderList" $
    it "adds a binder to the innermost position" $
      Foil.withFreshNameBinderList "ab" Foil.emptyScope Foil.emptyNameMap $
        \scope binders _nameMap ->
          Foil.withFresh scope $ \binder ->
            binderIds (Foil.snocNameBinderList binders binder) `shouldBe` [0, 1, 2]

  describe "concatNameBinderLists" $
    it "agrees with snocNameBinderList on a singleton" $
      Foil.withFreshNameBinderList "ab" Foil.emptyScope Foil.emptyNameMap $
        \scope binders _nameMap ->
          Foil.withFresh scope $ \binder ->
            let singleton = Foil.NameBinderListCons binder Foil.NameBinderListEmpty
             in binderIds (Foil.concatNameBinderLists binders singleton)
                  `shouldBe` binderIds (Foil.snocNameBinderList binders binder)
