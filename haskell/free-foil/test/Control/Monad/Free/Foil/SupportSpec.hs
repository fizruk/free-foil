{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE DeriveTraversable   #-}
{-# LANGUAGE LambdaCase          #-}
-- @Ext VoidS n@ is simplifiable against the @Ext@ instance; this is what GHC
-- suggests instead of unfolding it by hand.
{-# LANGUAGE MonoLocalBinds      #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- | Supports and scope restriction.
--
-- The foil accounts for scope extension, where 'Foil.sink' is a coercion.
-- Restriction is the other direction and cannot be: a term's support is
-- contained in its scope, and the converse has to be tested. These are the
-- properties of that test, and of the support it is made from.
--
-- The case worth reading is the last one. Raw names are not unique across scope
-- indices — 'Foil.sink' is a coercion and does not rename, so a term carried
-- into a larger scope keeps its binder names, and one of them may coincide with
-- a name already there. This is not a contrived configuration: it is what makes
-- 'Foil.withRefreshedPattern' unable to take an all-binders-already-fresh fast
-- path, and one \(\beta\)-step is enough to produce it. It is also why a support
-- has to drop binder names one binder at a time: dropping /all/ of a term's
-- binder names from /all/ of its variables at the end would be wrong.
module Control.Monad.Free.Foil.SupportSpec (spec) where

import           Data.Bifoldable
import           Data.Bifunctor
import           Test.Hspec

import qualified Control.Monad.Foil      as Foil
import           Control.Monad.Foil.Restriction (restrictTo, restrictToAll)
import           Control.Monad.Free.Foil

-- | Untyped λ-calculus: the smallest signature with a binder in it.
data LamSig scope term
  = AppSig term term
  | LamSig scope
  deriving (Functor, Foldable, Traversable)

instance Bifunctor LamSig where
  bimap f g = \case
    AppSig fun arg -> AppSig (g fun) (g arg)
    LamSig body    -> LamSig (f body)

instance Bifoldable LamSig where
  bifoldMap f g = \case
    AppSig fun arg -> g fun <> g arg
    LamSig body    -> f body

type Lam = AST Foil.NameBinder LamSig

var :: Foil.Name n -> Lam n
var = Var

app :: Lam n -> Lam n -> Lam n
app fun arg = Node (AppSig fun arg)

-- | @λ x. body x@, with a binder fresh in the given scope.
lam
  :: Foil.Distinct n
  => Foil.Scope n
  -> (forall l. Foil.DExt n l => Foil.Scope l -> Foil.Name l -> Lam l)
  -> Lam n
lam scope body = Foil.withFresh scope $ \binder ->
  Node (LamSig (ScopedAST binder
    (body (Foil.extendScope binder scope) (Foil.nameOf binder))))

-- | One \(\beta\)-step at the head, via the library's own substitution.
beta :: Foil.Distinct n => Foil.Scope n -> Lam n -> Lam n
beta scope = \case
  Node (AppSig (Node (LamSig (ScopedAST binder body))) arg) ->
    substitute scope (Foil.addSubst Foil.identitySubst binder arg) body
  term -> term

-- | Work in a scope holding one name.
withOne
  :: (forall n. Foil.DExt Foil.VoidS n => Foil.Scope n -> Foil.Name n -> r) -> r
withOne k = Foil.withFresh Foil.emptyScope $ \binder ->
  k (Foil.extendScope binder Foil.emptyScope) (Foil.nameOf binder)

-- | Work in a scope holding two names.
withTwo
  :: (forall n. Foil.DExt Foil.VoidS n
      => Foil.Scope n -> Foil.Name n -> Foil.Name n -> r)
  -> r
withTwo k = Foil.withFresh Foil.emptyScope $ \b0 ->
  let scope0 = Foil.extendScope b0 Foil.emptyScope
   in Foil.withFresh scope0 $ \b1 ->
        k (Foil.extendScope b1 scope0)
          (Foil.sink (Foil.nameOf b0))
          (Foil.nameOf b1)

-- | Work with a chain of three binders, and the set of all their names.
withThree
  :: (forall l. Foil.NameBinderList Foil.VoidS l -> Foil.NameSet l -> r) -> r
withThree k =
  Foil.withFresh Foil.emptyScope $ \b0 ->
    let scope0 = Foil.extendScope b0 Foil.emptyScope
     in Foil.withFresh scope0 $ \b1 ->
          let scope1 = Foil.extendScope b1 scope0
           in Foil.withFresh scope1 $ \b2 ->
                let chain = Foil.NameBinderListCons b0
                          ( Foil.NameBinderListCons b1
                          ( Foil.NameBinderListCons b2 Foil.NameBinderListEmpty ))
                 in k chain (Foil.nameSetOfPattern chain)

-- | The raw identifiers a chain of binders binds, outermost first.
binderNames :: Foil.NameBinderList n l -> [Int]
binderNames Foil.NameBinderListEmpty = []
binderNames (Foil.NameBinderListCons binder binders) =
  Foil.nameId (Foil.nameOf binder) : binderNames binders

-- | Thin a chain down to the binders whose identifiers pass a test.
thinnedBy
  :: (Int -> Bool) -> Foil.NameBinderList Foil.VoidS l -> Foil.NameSet l -> [Int]
thinnedBy p chain names = case Foil.checkFreshPattern Foil.emptyScope chain of
  Nothing -> error "expected a fresh chain"
  Just fresh -> Foil.withThinnedNameBinderList keep fresh binderNames
  where
    keep = Foil.nameSetFromList
      [x | x <- Foil.nameSetToList names, p (Foil.nameId x)]

-- | The raw identifiers of a term's support, which is what the assertions
-- compare.
support :: Lam n -> [Int]
support = map Foil.nameId . freeVarsOf

-- | The raw identifiers a term binds, so that the shadowing case below can
-- assert that it really is one.
binderIds :: Lam n -> [Int]
binderIds = \case
  Var _     -> []
  Node node -> bifoldMap
    (\(ScopedAST binder body) ->
      Foil.nameId (Foil.nameOf binder) : binderIds body)
    binderIds
    node

spec :: Spec
spec = do
  describe "supportOf" $ do
    it "is empty for a closed term" $
      support (lam Foil.emptyScope (\_ x -> var x)) `shouldBe` []

    it "is the variable itself for a free variable" $
      withOne (\_ x -> support (var x)) `shouldBe` [0]

    it "drops what a binder binds and keeps what it does not" $
      withOne (\scope x ->
        support (lam scope (\_ y -> app (var (Foil.sink x)) (var y))))
        `shouldBe` [0]

    it "reports each free variable once, in ascending order" $
      withTwo (\_ x y -> support (app (app (var y) (var x)) (var y)))
        `shouldBe` [0, 1]

  describe "restriction with missing names" $ do
    it "reports both free names, ignoring repeated occurrences" $
      withTwo $ \_ x y -> do
        let term = app (var y) (app (var x) (var y))
        case (restrictTo Foil.emptyScope term, restrictToAll Foil.emptyScope term) of
          (Left one, Left missing) -> do
            one `shouldSatisfy` (`elem` [x, y])
            Foil.nameSetToList missing `shouldBe` [x, y]
          _ -> expectationFailure "both names are missing"

    it "drops an outer name shadowed by a stored binder" $
      withOne $ \(_ :: Foil.Scope n) _ ->
        let term = Foil.sink (lam Foil.emptyScope (const var)) :: Lam n
        in case (term, restrictTo Foil.emptyScope term) of
          (Node (LamSig scoped), Right closed) -> do
            support closed `shouldBe` []
            Foil.nameSetToList (supportOf scoped) `shouldBe` []
            case restrictToAll Foil.emptyScope scoped of
              Right (ScopedAST b (Var v)) -> v `shouldBe` Foil.nameOf b
              _ -> expectationFailure "expected the closed identity"
          _ -> expectationFailure "expected a lambda"

  describe "unsinkAST" $ do
    it "restricts a term that does not use what was dropped" $
      withOne (\scope _ ->
        fmap support (unsinkAST Foil.emptyScope (lam scope (\_ y -> var y))))
        `shouldBe` Just []

    it "refuses a term that does use it" $
      withOne (\_ x ->
        case unsinkAST Foil.emptyScope (var x) of
          Nothing                    -> True
          Just (_ :: Lam Foil.VoidS) -> False)
        `shouldBe` True

  describe "withRelevantScope" $
    it "always succeeds, and keeps exactly the support" $
      withTwo (\scope x y ->
        let term = app (var y) (lam scope (\_ z -> var z))
         in withRelevantScope term $ \relevant term' ->
              ( Foil.nameSetSize (Foil.scopeToNameSet relevant)
              , support term'
              , Foil.member x relevant ))
        `shouldBe` (1, [1], False)

  describe "withThinnedNameBinderList" $ do
    it "rejects a binder that shadows the base before thinning" $
      withOne $ \scope _ ->
        case Foil.sink (lam Foil.emptyScope (const var)) of
          Node (LamSig (ScopedAST x _)) ->
            let chain = Foil.NameBinderListCons x Foil.NameBinderListEmpty
            in case Foil.checkFreshPattern scope chain of
              Nothing -> pure ()
              Just _ -> expectationFailure "accepted a shadowing binder"
          _ -> expectationFailure "expected a lambda"

    it "preserves an outer reference when a middle binder is omitted" $
      withOne $ \scope a ->
        Foil.withFresh scope $ \x ->
          Foil.withFresh (Foil.extendScope x scope) $ \y ->
            let chain = Foil.NameBinderListCons x
                      (Foil.NameBinderListCons y Foil.NameBinderListEmpty)
                keep = Foil.nameSetSingleton (Foil.nameOf y)
            in case Foil.checkFreshPattern scope chain of
              Nothing -> expectationFailure "expected a fresh chain"
              Just fresh -> Foil.withThinnedNameBinderList keep fresh $ \bs -> do
                binderNames bs `shouldBe` [2]
                Foil.unsinkNamePattern bs (Foil.sink a) `shouldBe` Just a

    it "keeps exactly the binders in the set, in order" $
      withThree (thinnedBy (/= 1)) `shouldBe` [0, 2]

    it "keeps all of them when the set has all of them" $
      withThree (thinnedBy (const True)) `shouldBe` [0, 1, 2]

    it "keeps none when the set has none" $
      withThree (thinnedBy (const False)) `shouldBe` []

  describe "a binder sharing a raw name with the enclosing scope" $
    it "does not remove the enclosing name from the support" $
      -- Reducing `(λ g. g x) two`, where `two = λ s. λ z. s z` was built
      -- elsewhere and so binds raw name 0, places that binder in a scope where
      -- 0 is already the free variable `x`. The result, `two x`, must still
      -- have support {0}: the binder shadows nothing, because inside it raw 0
      -- denotes the bound variable. Removing every binder name from every
      -- variable would wrongly give an empty support here. The second
      -- component asserts that the reduct does bind raw 0, so that the case
      -- cannot quietly stop being the one it claims to be.
      withOne (\scope x ->
        let two = lam Foil.emptyScope (\scope' s ->
                    lam scope' (\_ z -> app (var (Foil.sink s)) (var z)))
            redex = app (lam scope (\_ g -> app (var g) (var (Foil.sink x))))
                        (Foil.sink two)
            reduct = beta scope redex
         in (support reduct, binderIds reduct))
        `shouldBe` ([0], [0, 1])
