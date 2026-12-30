{-# LANGUAGE DataKinds        #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs            #-}
{-# LANGUAGE PatternSynonyms  #-}
-- | Local binders in the presence of negative ids, as in the MLTT example.
module Control.Monad.Foil.RegionsSpec (spec) where

import           Control.Monad.Foil
import qualified Control.Monad.Foil.Regions      as R
import           Control.Monad.Foil.Telescope    (Telescope (..))
import           Control.Monad.Free.Foil         (AST (Var), ScopedAST (..), substitute)
import           Control.Monad.Free.Foil.Example (pattern AppE, ExprF)
import           Data.Maybe                      (fromMaybe, isNothing)
import           Test.Hspec

localId :: R.Fresh 'R.Local n l -> Id
localId = nameId . R.forget . R.bound

stored :: Id -> ScopedAST NameBinder ExprF VoidS
stored i = withFreshIn (NameRange i i) emptyScope $ \x -> ScopedAST x (Var (nameOf x))

-- Weakening a stored identity can introduce shadowing in the target scope.
common :: DExt VoidS n => Scope n -> Id -> Id -> Maybe (Id, Id, Id, Bool, Bool)
common scope i j =
  case (sink (stored i), sink (stored j)) of
    (ScopedAST x (Var a), ScopedAST y (Var b)) ->
      R.withCommonLocalBinder scope x y $ \fresh _ left right ->
        (localId fresh, nameId (lookupSubst left a), nameId (lookupSubst right b),
         nullSubstEntries left, nullSubstEntries right)
    _ -> error "expected two identities"

spec :: Spec
spec = do
  describe "regional allocation" $ do
    it "keeps the sign of a global when weakening under a local binder" $ do
      let result = R.withGlobal (NameRange (-3) (-1)) emptyScope $ \g ->
            R.withLocal (extendScope (binderOf (R.forgetBinder g)) emptyScope) $ \x ->
              let b = R.forget (R.bound x)
                  a = R.forget (R.weaken (R.bound g)) `asTypeOf` b
              in case (R.classify a, R.classify b) of
                (Left u, Right v) -> (nameId (R.forget u), nameId (R.forget v))
                _ -> error "wrong regions"
      result `shouldBe` Just (Just (-3,0))
    it "rejects a reservation containing local ids" $
      R.withGlobal (NameRange (-1) 0) emptyScope (\_ -> ()) `shouldBe` Nothing
    it "reports exhaustion at the upper bound" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \x ->
        R.withLocal (extendScope x emptyScope) localId `shouldBe` Nothing

  describe "withOpenedLocal" $ do
    it "moves a fresh negative binder and its occurrence" $
      withFreshIn (NameRange (-3) (-3)) emptyScope $ \x ->
        R.withOpenedLocal emptyScope x (\fresh inner under ->
          let z = lookupSubst (under identitySubst) (nameOf x)
          in (localId fresh, nameId z, member z inner))
          `shouldBe` Just (0,0,True)
    it "masks an outer entry when the local id stays unchanged" $
      withFresh emptyScope $ \a ->
        withFreshIn (NameRange 1 1) emptyScope $ \b ->
          let s = extendScope b emptyScope
              env = addRename voidSubst a (nameOf b)
          in case sink (stored 0) of
            ScopedAST x (Var v) ->
              R.withOpenedLocal s x (\fresh _ under ->
                let env' = under env
                in (localId fresh, nameId (lookupSubst env' v), nullSubstEntries env'))
                `shouldBe` Just (0,0,True)
            _ -> expectationFailure "expected the identity"

  describe "withCommonLocalBinder" $ do
    it "tries the left local id first, then the right, then a new one" $ do
      common emptyScope 5 7       `shouldBe` Just (5,5,5,True,False)
      common emptyScope 5 (-3)    `shouldBe` Just (5,5,5,True,False)
      common emptyScope (-3) 7    `shouldBe` Just (7,7,7,False,True)
      common emptyScope (-3) (-2) `shouldBe` Just (0,0,0,False,False)
    it "keeps a free occurrence separate from a shadowing binder" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFreshIn (NameRange 7 7) scope $ \y ->
          case sink (stored 0) of
            ScopedAST x (Var v) ->
              R.withCommonLocalBinder scope x y (\fresh _ left right ->
                (localId fresh, nameId (lookupSubst left v),
                 nameId (lookupSubst right (sink (nameOf a)))))
                `shouldBe` Just (7,7,0)
            _ -> expectationFailure "expected the identity"
    it "skips a shadowing candidate even at the upper bound" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \a -> do
        let scope = extendScope a emptyScope
        common scope maxBound 7 `shouldBe` Just (7,7,7,False,True)
        common scope maxBound (-1) `shouldBe` Nothing

  describe "opening local patterns" $ do
    it "moves a negative binder, the type referring to it, and the next binder" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFreshIn (NameRange (-3) (-3)) scope $ \x ->
          withFresh (extendScope x scope) $ \y ->
            let tel = TelescopeCons "A" (nameOf a) x (TelescopeCons "x" (nameOf x) y TelescopeEmpty)
            in R.withOpenedLocalPattern scope identitySubst (\_ -> lookupSubst) tel
                 (\fresh _ env -> case patternOf fresh of
                   TelescopeCons _ ty b (TelescopeCons _ dep c TelescopeEmpty) ->
                     [nameId ty, nameId (nameOf b), nameId dep, nameId (nameOf c),
                      nameId (lookupSubst env (nameOf y))]
                   _ -> error "expected two declarations")
                 `shouldBe` (Just [0,1,1,2,2] :: Maybe [Id])

    it "retains an available id below the upper bound" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \a ->
        withFresh emptyScope $ \x ->
          R.withOpenedLocalNames (extendScope a emptyScope) x (\fresh _ under ->
            (nameId (nameOf (patternOf fresh)), nameId (lookupSubst (under voidSubst) (nameOf x))))
            `shouldBe` Just (0,0)

    it "reports exhaustion after retaining the first binder" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \x ->
        withFreshIn (NameRange (-1) (-1)) (extendScope x emptyScope) $ \y -> do
          let pair = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
              tel = TelescopeCons () (error "first type") x
                      (TelescopeCons () (nameOf x) y TelescopeEmpty)
          R.withOpenedLocalNames emptyScope pair (\_ _ _ -> error "entered body")
            `shouldBe` (Nothing :: Maybe ())
          R.withOpenedLocalPattern emptyScope (identitySubst :: Substitution Name VoidS VoidS)
            (\_ _ _ -> error "mapped field") tel (\_ _ _ -> error "entered body")
            `shouldBe` (Nothing :: Maybe ())

  describe "opening two local patterns" $ do
    it "renames both bodies by position when the first left id is negative" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFreshIn (NameRange (-3) (-3)) scope $ \x ->
          withFresh (extendScope x scope) $ \y ->
          withFreshIn (NameRange 7 7) scope $ \u ->
          withFresh (extendScope u scope) $ \v -> do
            let xs = TelescopeCons "A" (nameOf a) x (TelescopeCons "x" (nameOf x) y TelescopeEmpty)
                ys ty = TelescopeCons "B" (nameOf a) u (TelescopeCons "y" ty v TelescopeEmpty)
            R.withCommonLocalPatternBy correspond (\_ -> lookupSubst) scope xs (ys (nameOf u))
              (\fresh _ left right -> case patternOf fresh of
                TelescopeCons _ ty b (TelescopeCons _ dep c TelescopeEmpty) ->
                  [nameId ty, nameId (nameOf b), nameId dep, nameId (nameOf c),
                   nameId (lookupSubst left (nameOf y)), nameId (lookupSubst right (sink (nameOf u)))]
                _ -> error "expected two declarations")
              `shouldBe` (Just [0,1,1,2,2,1] :: Maybe [Id])
            R.withCommonLocalPatternBy correspond (\_ _ _ -> error "renamed unequal fields")
              scope xs (ys (sink (nameOf a))) (\_ _ _ _ -> error "entered body")
              `shouldBe` (Nothing :: Maybe ())

    it "keeps fresh local fields without calling the renamer" $
      withFresh emptyScope $ \a ->
        let scope = extendScope a emptyScope
        in withFresh scope $ \x ->
          let xs = TelescopeCons () (nameOf a) x TelescopeEmpty
          in R.withCommonLocalPatternBy correspond (\_ _ _ -> error "rebuilt a fresh field")
               scope xs xs (\fresh _ l r -> case patternOf fresh of
                 TelescopeCons _ ty _ _ -> (nameId ty, nullSubstEntries l, nullSubstEntries r)
                 _ -> error "expected a declaration")
               `shouldBe` (Just (0,True,True) :: Maybe (Id,Bool,Bool))

    it "fails on unequal lengths and on exhaustion during rebuilding" $
      withFreshIn (NameRange maxBound maxBound) emptyScope $ \x ->
        withFreshIn (NameRange (-1) (-1)) (extendScope x emptyScope) $ \y -> do
          let pair = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
          R.withCommonLocalNames emptyScope pair NameBinderListEmpty (\_ _ _ _ -> error "length")
            `shouldBe` (Nothing :: Maybe ())
          R.withCommonLocalNames emptyScope pair pair (\_ _ _ _ -> error "exhaustion")
            `shouldBe` (Nothing :: Maybe ())

  describe "local substitutions" $ do
    it "replaces x with f and keeps the globals on either side of x" $
      expectJust $ R.withGlobal (NameRange (-4) (-4)) emptyScope $ \f -> do
        let outer = extendScope (binderOf (R.forgetBinder f)) emptyScope
            global = R.forget (R.bound f)
        expectJust $ R.withLocal outer $ \x -> do
          let inner = extendScope (binderOf (R.forgetBinder x)) outer
              env = R.replaceLocal R.identityLocalSubst x global
          expectJust $ R.withGlobal (NameRange (-3) (-3)) inner $ \g ->
            expectJust $ R.withGlobal (NameRange (-3) (-3)) outer $ \g' -> do
              let target = R.bound g'
                  wrong = R.weaken (R.bound f) `asTypeOf` target
                  lifted = R.weakenLocalSubst env
              isNothing (R.keepGlobal lifted g wrong) `shouldBe` True
              case R.keepGlobal lifted g target of
                Nothing -> expectationFailure "expected the same global id"
                Just result -> do
                  let rho = R.forgetLocalSubst result
                      scope = extendScope (binderOf (R.forgetBinder g')) outer
                      body = AppE (Var (R.forget (R.bound g))) (Var (sink (R.forget (R.bound x))))
                      var :: Name n -> AST NameBinder ExprF n
                      var = Var
                  nameId (lookupSubst rho (sink global)) `shouldBe` (-4)
                  case substitute scope (mapSubstEntries var rho) body of
                    AppE (Var fun) (Var arg) -> (nameId fun, nameId arg) `shouldBe` (-3,-4)
                    _ -> expectationFailure "expected g f"

    it "does not force a local replacement when looking up a global" $
      expectJust $ R.withGlobal (NameRange (-1) (-1)) emptyScope $ \f ->
        expectJust $ R.withLocal (extendScope (binderOf (R.forgetBinder f)) emptyScope) $ \x ->
          let env = R.replaceLocal R.identityLocalSubst x (error "unused replacement")
              global = R.forget (R.bound f)
          in lookupSubst (R.forgetLocalSubst env) (sink global) `shouldBe` global
  where
    expectJust = fromMaybe (expectationFailure "unexpected exhaustion")
