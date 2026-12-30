{-# LANGUAGE DataKinds  #-}
{-# LANGUAGE GADTs      #-}
{-# LANGUAGE RankNTypes #-}

-- | Opening binders and patterns in the untyped λ-calculus.
module Control.Monad.Free.Foil.OpeningSpec (spec) where

import           Control.Monad.Foil
import           Control.Monad.Foil.Telescope (Telescope (..), withOpenedTelescope)
import           Control.Monad.Free.Foil
import           Control.Monad.Free.Foil.Example
import           Data.Functor.Compose         (Compose (..))
import           Test.Hspec

ident :: ScopedAST NameBinder ExprF VoidS
ident = withFresh emptyScope $ \x -> ScopedAST x (Var (nameOf x))

-- Observe only variable occurrences, in the original scope of the term.
occurrences :: Expr n -> [Either Int Int]
occurrences = convertFromASTWith collect pure (const ()) id (Left . nameId) Right
  where
    collect (AppF f x) = f ++ x
    collect (LamF (_, body)) = body

spec :: Spec
spec = do
  it "distinguishes a free name from a bound occurrence with the same id" $
    withFresh emptyScope $ \a ->
      let closedId = lam emptyScope (\_ x -> Var (nameOf x))
      in occurrences (AppE (Var (nameOf a)) (sink closedId)) `shouldBe` [Left 0, Right 0]

  it "keeps the outer name when a stored identity becomes a constant" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
          arg = sink (lam emptyScope (\_ x -> Var (nameOf x)))
      in withScoped scope (sink ident) $ \fresh _ body -> do
        let x = binderOf fresh
            constant = LamE x (Var (sink (nameOf a)))
        case body of
          Var v -> v `shouldBe` nameOf x
          _ -> expectationFailure "expected the bound occurrence"
        case whnf scope (AppE constant arg) of
          Var v -> v `shouldBe` nameOf a
          _ -> expectationFailure "the binder captured the outer reference"

  binderSpec
  commonBinderSpec
  commonPatternSpec
  telescopeSpec
  it "substitutePattern checks the count even when the body ignores the binder" $
    withFresh emptyScope $ \x ->
      let scope = extendScope x emptyScope
      in withFresh scope $ \y -> do
        let outer = nameOf x
            body = Var (sink outer)
            apply args = substitutePattern scope identitySubst y args body
            delayed = error "unused argument forced"
            keepsOuter :: Expr n -> Bool
            keepsOuter (Var v) = nameId v == nameId outer
            keepsOuter _ = False
        fmap keepsOuter (apply []) `shouldBe` Left Missing
        fmap keepsOuter (apply [delayed]) `shouldBe` Right True
        fmap keepsOuter (apply [delayed, delayed]) `shouldBe` Left Surplus

  it "withOpenedNames separates repeated ids and extends two environments" $
    withFresh emptyScope $ \x ->
      case sink ident of
        ScopedAST y (Var v) ->
          let pair = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
          in withOpenedNames emptyScope pair $ \fresh inner extend ->
            case patternOf fresh of
              NameBinderListCons a (NameBinderListCons b NameBinderListEmpty) -> do
                let terms = extend (voidSubst :: Substitution Expr VoidS VoidS)
                    values = extend (voidSubst :: Substitution (AST NameBinder (,)) VoidS VoidS)
                (nameId (nameOf a), nameId (nameOf b)) `shouldBe` (0, 1)
                case (lookupSubst terms v, lookupSubst values v) of
                  (Var u, Var w) -> (u == nameOf b, u == w, member w inner) `shouldBe` (True, True, True)
                  _ -> expectationFailure "expected two variables"
              _ -> expectationFailure "expected a pair"
        _ -> expectationFailure "expected the identity"

  it "withOpenedNames masks an outer entry when the binder keeps its id" $
    withFresh emptyScope $ \a ->
      let env = addSubst voidSubst a (lam emptyScope (\_ x -> Var (nameOf x)))
      in case sink ident of
        ScopedAST x (Var v) ->
          withOpenedNames emptyScope x $ \fresh _ extend ->
            case lookupSubst (extend env) v of
              Var y -> y `shouldBe` nameOf (patternOf fresh)
              _ -> expectationFailure "the outer entry survived"
        _ -> expectationFailure "expected the identity"

  it "withOpenedPattern maps (x₁ : a₀) (y₂ : x₁) and the body y₂ under a₀ ↦ b₁" $
    withFresh emptyScope $ \a ->
      let outer = extendScope a emptyScope
      in withFresh outer $ \x -> withFresh (extendScope x outer) $ \y ->
        withFreshIn (NameRange 1 1) emptyScope $ \b ->
          let target = extendScope b emptyScope
              var :: Name n -> Expr n
              var = Var
              env = addSubst voidSubst a (var (nameOf b))
              tel = TelescopeCons "x" (var (nameOf a)) x
                      (TelescopeCons "y" (var (nameOf x)) y TelescopeEmpty)
          in withOpenedPattern target env substitutePayload tel $ \fresh inner env' ->
            case (patternOf fresh, lookupSubst env' (nameOf y)) of
              (TelescopeCons "x" (Var ty) u (TelescopeCons "y" (Var dep) w TelescopeEmpty), Var v) -> do
                (ty == nameOf b, dep == nameOf u, v == nameOf w) `shouldBe` (True, True, True)
                (nameId ty, nameId dep, nameId v) `shouldBe` (1, 2, 3)
                member v inner `shouldBe` True
              _ -> expectationFailure "expected a dependent pair and a variable"

binderSpec :: Spec
binderSpec = describe "withOpenedBinder" $ do
  it "masks a substitution entry even when the binder keeps its id" $
    withFresh emptyScope $ \a ->
      let env = addSubst voidSubst a (lam emptyScope (\_ x -> Var (nameOf x)))
      in case sink ident of
        ScopedAST x (Var v) ->
          withOpenedBinder emptyScope x $ \fresh _ under -> do
            let env' = under env
            nullSubst env `shouldBe` False
            nullSubst env' `shouldBe` True
            case lookupSubst env' v of
              Var y -> y `shouldBe` nameOf (binderOf fresh)
              _     -> expectationFailure "the outer entry survived"
        _ -> expectationFailure "expected the identity"

  it "keeps an available id even when fresh allocation would pick another" $
    withFresh emptyScope $ \z ->
      withFresh (extendScope z emptyScope) $ \x ->
        withOpenedBinder emptyScope x $ \fresh _ _ ->
          nameId (nameOf (binderOf fresh)) `shouldBe` nameId (nameOf x)

-- Sink a closed identity into the scope of a₀ and compare it with
-- a constant function, as in the LambdaPi shadowing example.
commonBinderSpec :: Spec
commonBinderSpec = describe "withCommonBinder" $ do
  it "keeps the free a₀ separate from the bound x₀ in either order" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
      in withFreshIn (NameRange 7 7) scope $ \y ->
        case sink ident of
          ScopedAST x (Var v) -> do
            let outer = sink (nameOf a)
            withCommonBinder scope x y $ \fresh inner left right -> do
              let z = nameOf (binderOf fresh)
              (lookupSubst left v, lookupSubst right (nameOf y)) `shouldBe` (z, z)
              lookupSubst right outer `shouldBe` sink (nameOf a)
              (nameId z, member z inner) `shouldBe` (7, True)
              (nullSubstEntries left, nullSubstEntries right) `shouldBe` (False, True)
            withCommonBinder scope y x $ \fresh _ left right -> do
              lookupSubst left outer `shouldBe` sink (nameOf a)
              lookupSubst right v `shouldBe` nameOf (binderOf fresh)
              (nullSubstEntries left, nullSubstEntries right) `shouldBe` (True, False)
          _ -> expectationFailure "expected the identity"

  it "allocates a new name when both binders shadow" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
      in case sink ident of
        ScopedAST x (Var v) ->
          withCommonBinder scope x x $ \fresh _ left right -> do
            let z = nameOf (binderOf fresh)
            member z scope `shouldBe` False
            (lookupSubst left v, lookupSubst right v) `shouldBe` (z, z)
        _ -> expectationFailure "expected the identity"

  it "prefers the left id when both are available" $
    withFreshIn (NameRange 7 7) emptyScope $ \x ->
    withFresh emptyScope $ \y ->
      withCommonBinder emptyScope x y $ \fresh _ left right -> do
        let z = nameOf (binderOf fresh)
        nameId z `shouldBe` 7
        (lookupSubst left (nameOf x), lookupSubst right (nameOf y)) `shouldBe` (z, z)
        (nullSubstEntries left, nullSubstEntries right) `shouldBe` (True, False)

-- A weakened identity supplies a second binder with id 0. In (x₀,y₀)
-- only y₀ remains visible, but both positions matter on the other side.
commonPatternSpec :: Spec
commonPatternSpec = describe "opening two patterns" $ do
  it "pairs positions even when a left binder is hidden" $
    withFresh emptyScope $ \x ->
    withFreshIn (NameRange 1 1) emptyScope $ \u ->
    withFresh (extendScope u emptyScope) $ \v ->
      case sink ident of
        ScopedAST y (Var varY) -> do
          let xs = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
              ys = NameBinderListCons u (NameBinderListCons v NameBinderListEmpty)
              short = NameBinderListCons u NameBinderListEmpty
          withCommonNames emptyScope xs ys (\fresh inner left right ->
            let a = lookupSubst right (sink (nameOf u))
                b = lookupSubst right (nameOf v)
             in (namesOfPattern (patternOf fresh) == [a,b], a /= b,
                 lookupSubst left varY == b, member a inner && member b inner))
            `shouldBe` Just (True, True, True, True)
          withCommonNames emptyScope xs short (\_ _ _ _ -> error "unequal lengths")
            `shouldBe` (Nothing :: Maybe ())
        _ -> expectationFailure "expected the identity"

  it "removes an earlier right entry when the last binder keeps its id" $
    withFreshIn (NameRange 1 1) emptyScope $ \u ->
    withFreshIn (NameRange 0 0) (extendScope u emptyScope) $ \v ->
    withFresh emptyScope $ \x ->
      case sink ident of
        ScopedAST y (Var varY) ->
          let xs = NameBinderListCons u (NameBinderListCons v NameBinderListEmpty)
              ys = NameBinderListCons x (NameBinderListCons y NameBinderListEmpty)
           in withCommonNames emptyScope xs ys (\_ _ left right ->
                (nullSubstEntries left, nullSubstEntries right, nameId (lookupSubst right varY)))
                `shouldBe` Just (True, True, 0)
        _ -> expectationFailure "expected the identity"

  it "checks dependent fields before retaining or refreshing the left telescope" $
    withFresh emptyScope $ \a ->
      let scope = extendScope a emptyScope
      in withFresh scope $ \x ->
         withFresh (extendScope x scope) $ \y ->
         withFreshIn (NameRange 2 2) scope $ \u ->
         withFreshIn (NameRange 1 1) (extendScope u scope) $ \v -> do
           let xs = TelescopeCons "x" (nameOf a) x (TelescopeCons "y" (nameOf x) y TelescopeEmpty)
               ys ty = TelescopeCons "u" (nameOf a) u (TelescopeCons "v" ty v TelescopeEmpty)
               pack :: Telescope String Name n l -> Name l -> ScopedAST (Telescope String Name) ExprF n
               pack tel w = ScopedAST tel (Var w)
           withCommonPatternBy correspond (\_ _ _ -> error "rebuilt a fresh field") scope xs
             (ys (nameOf u)) (\fresh _ left right ->
               case patternOf fresh of
                 TelescopeCons l _ _ (TelescopeCons r ty _ TelescopeEmpty) ->
                   (l, r, nameId ty, nullSubstEntries left, nameId (lookupSubst right (nameOf v)))
                 _ -> error "expected two declarations")
             `shouldBe` (Just ("x", "y", 1, True, 2) :: Maybe (String, String, Id, Bool, Id))
           withCommonPatternBy correspond (\_ _ _ -> error "rebuilt a fresh field") scope xs
             (ys (sink (nameOf a))) (\_ _ _ _ -> error "different second types")
             `shouldBe` (Nothing :: Maybe ())
           -- Weakening into {0,1} forces x₁ to move to 2, then y₂ to 3.
           let larger = extendScope x scope
           case (sink (pack xs (nameOf y)), sink (pack (ys (nameOf u)) (sink (nameOf u)))) of
             (ScopedAST p (Var z), ScopedAST q (Var w)) ->
               withCommonPatternBy correspond (\_ -> lookupSubst) larger p q (\fresh _ left right ->
                 case patternOf fresh of
                   TelescopeCons _ ty b (TelescopeCons _ dep c TelescopeEmpty) ->
                     [nameId ty, nameId (nameOf b), nameId dep, nameId (nameOf c),
                      nameId (lookupSubst left z), nameId (lookupSubst right w)]
                   _ -> error "expected two declarations")
                 `shouldBe` (Just [0,2,2,3,3,2] :: Maybe [Id])
             _ -> expectationFailure "expected two variable bodies"

-- A small instance of the dependent context in Renata Shakirova and
-- Nikolai Kudasov's free-foil-NBE example. Types here are variables.
newtype Value n = Value (Name n)
data Context i o = Context (Substitution Expr i o) (NameMap o (Maybe (Name o))) [Maybe Id]

assume
  :: (Distinct o, DExt o l)
  => Scope o -> Context i o -> String -> Expr i -> FreshBinder o l
  -> (forall e. (Sinkable e, InjectName e) => Substitution e i o -> Substitution e j l)
  -> (Value o, Context j l)
assume s (Context env types seen) _ ty fresh extend =
  case substitute s env ty of
    Var v ->
      let types' = addNameBinder fresh (Just (sink v)) (getCompose (sink1 (Compose types)))
      in (Value v, Context (extend env) types' (fmap nameId (lookupName v types) : seen))
    _ -> error "expected a variable type"

telescopeSpec :: Spec
telescopeSpec = describe "withOpenedTelescope" $ do
  it "uses the first assumption to interpret the second type" $
    withFresh emptyScope $ \a ->
      let outer = extendScope a emptyScope
      in withFresh outer $ \x -> withFresh (extendScope x outer) $ \y ->
        withFreshIn (NameRange 1 1) emptyScope $ \b ->
          let s = extendScope b emptyScope
              env = addSubst voidSubst a (Var (nameOf b))
              ctx = Context env (insertNameBinder b Nothing emptyNameMap) []
              tel = TelescopeCons "x" (Var (nameOf a)) x (TelescopeCons "y" (Var (nameOf x)) y TelescopeEmpty)
          in withOpenedTelescope s ctx assume tel $ \fresh inner (Context env' types seen) extend ->
            case (patternOf fresh, lookupSubst env' (nameOf y), lookupSubst (extend env) (nameOf y)) of
              (TelescopeCons "x" (Value t) u (TelescopeCons "y" (Value d) w TelescopeEmpty), Var v, Var z) -> do
                t `shouldBe` nameOf b
                d `shouldBe` nameOf u
                seen `shouldBe` [Just (nameId t), Nothing]
                fmap nameId (lookupName v types) `shouldBe` Just (nameId d)
                (v == nameOf w, z == v, member v inner) `shouldBe` (True, True, True)
                (nameId t, nameId d, nameId v) `shouldBe` (1, 2, 3)
              _ -> expectationFailure "expected two declarations and two variables"

  it "leaves the state and substitution alone for an empty telescope" $
    withFresh emptyScope $ \a ->
      let s = extendScope a emptyScope
          env0 = addSubst voidSubst a (Var (nameOf a))
          ctx = Context env0 (insertNameBinder a Nothing emptyNameMap) []
      in withOpenedTelescope s ctx assume TelescopeEmpty $ \fresh inner end extend ->
        case (patternOf fresh, end) of
          (TelescopeEmpty, Context env _ seen) -> do
            seen `shouldBe` []
            case (lookupSubst env (nameOf a), lookupSubst (extend env0) (nameOf a)) of
              (Var v, Var w) -> (v == nameOf a, w == v, member v inner) `shouldBe` (True, True, True)
              _ -> expectationFailure "expected two variables"
          _ -> expectationFailure "expected an empty telescope"
