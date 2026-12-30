{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE KindSignatures      #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- | Generators and laws for the foil: scopes, renamings between them, and
-- the laws of 'Sinkable', 'CoSinkable' and 'UnifiablePattern'.
--
-- 'sinkabilityProof' acts on weakenings and 'coSinkabilityProof' lifts
-- them under patterns (Maclaurin, Radul, and Paszke, "The Foil", §§3.3
-- and 3.5). The operational renaming laws also cover injections and
-- arbitrary functions.
--
-- The generators are scope-safe by construction. Scopes grow from the empty
-- scope through 'withRefreshed', and a binder shadows a name of the scope
-- only after 'sink', as in real code. The unsafe ingredients are
-- 'UnsafeName' for the hint given to 'withRefreshed' and, in the law of
-- 'unifyPatterns', 'UnsafeNameBinder' to read the renaming of a verdict.
module Control.Monad.Foil.Laws (
  -- * Scopes
  Ctx (..),
  SomeCtx (..),
  ctxScope,
  withCtx,
  ctxChain,
  ctxNames,
  extendCtx,
  genHint,
  withHintedBinder,
  withHintedBinders,
  extendCtxBy,
  genCtx,
  genCtxAtLeast,
  showCtx,
  showName,
  -- * Patterns
  PatIn (..),
  GenPattern,
  genNameBinder,
  genNameBinderList,
  PatternNames,
  nameBinderNames,
  nameBinderListNames,
  patternRawNames,
  showPattern,
  showPatternWith,
  -- * Renamings
  Renaming (..),
  rename,
  identityRenaming,
  inclusionRenaming,
  composeRenaming,
  genFunction,
  genInjection,
  RenamingClass (..),
  allRenamingClasses,
  Extensions (..),
  Chain' (..),
  Chain (..),
  genChain,
  showChain,
  showExtensions,
  -- * Laws of 'Sinkable'
  SinkableLaws (..),
  sinkableLaws,
  SinkLaw (..),
  SinkCase (..),
  genSinkCase,
  sinkableSpec,
  -- * Laws of 'CoSinkable'
  PatternCase (..),
  genPatternCase,
  showPatternCase,
  CoSinkableLaws (..),
  coSinkableLaws,
  CoSinkLaw (..),
  coSinkableSpec,
  -- * Laws of 'UnifiablePattern'
  PatPair (..),
  GenPatternPair,
  genNameBinderListPair,
  unifyPatternsLaw,
  unifyPatternsSpec,
  -- * Running laws
  Verdict (..),
  law,
) where

import           Control.Monad               (forM_)
import           Data.IntMap                 (IntMap)
import           Data.Kind                   (Type)
import qualified Data.IntMap                 as IntMap
import           Data.List                   (intercalate)
import           Test.Hspec
import           Test.Hspec.QuickCheck       (modifyMaxSuccess)
import           Test.QuickCheck

import           Control.Monad.Foil
import           Control.Monad.Foil.Internal (Name (..), NameBinder (..))

-- * Scopes

-- | A scope together with the way it was reached from the empty scope.
-- Every step is a 'DExt', so a value built at any step can be 'sink'ed to
-- the end, and the chain of binders lets us build maps out of the scope
-- ('NameMap', 'Substitution').
data Ctx (n :: S) where
  Root  :: Ctx VoidS
  Under :: DExt m n => Ctx m -> NameBinderList m n -> Scope n -> Ctx n

-- | A context at an unknown scope.
data SomeCtx where
  SomeCtx :: Ctx n -> SomeCtx

-- | The scope a context ends at.
ctxScope :: Ctx n -> Scope n
ctxScope Root              = emptyScope
ctxScope (Under _ _ scope) = scope

-- | Every scope reached by a context is distinct.
withCtx :: Ctx n -> (Distinct n => Scope n -> r) -> r
withCtx Root k              = k emptyScope
withCtx (Under _ _ scope) k = k scope

-- | All binders from the empty scope to the end of the context.
ctxChain :: Ctx n -> NameBinderList VoidS n
ctxChain Root                  = NameBinderListEmpty
ctxChain (Under parent step _) = concatNameBinderLists (ctxChain parent) step

-- | The names of the scope, in the order in which they were bound.
ctxNames :: Ctx n -> [Name n]
ctxNames ctx = namesOfPattern (ctxChain ctx)

-- | Extend a context by a pattern.
extendCtx :: (CoSinkable p, DExt n l) => Ctx n -> p n l -> Ctx l
extendCtx ctx pat = withCtx ctx $ \scope ->
  Under ctx (nameBinderListOf pat) (extendScopePattern pat scope)

-- | A hint for 'withRefreshed'. The range is small, so hints often clash
-- with the scope and the binder falls back to a fresh name, and scopes are
-- not contiguous ranges of raw names.
genHint :: Gen Int
genHint = chooseInt (0, 15)

-- | Bind a name: the hint if it is free in the scope, and a fresh name
-- otherwise.
withHintedBinder
  :: Distinct n
  => Scope n
  -> (forall l. DExt n l => NameBinder n l -> Gen r)
  -> Gen r
withHintedBinder scope cont = do
  hint <- genHint
  withRefreshed scope (UnsafeName hint) cont

-- | Bind @k@ names, each one the hint if it is free in the scope and a
-- fresh name otherwise.
withHintedBinders
  :: Distinct n
  => Int -> Scope n
  -> (forall l. DExt n l => NameBinderList n l -> Gen r)
  -> Gen r
withHintedBinders k scope cont
  | k <= 0 = cont NameBinderListEmpty
  | otherwise =
      withHintedBinder scope $ \binder ->
        withHintedBinders (k - 1) (extendScope binder scope) $ \binders ->
          cont (NameBinderListCons binder binders)

-- | Extend a context by @k@ steps of one or two binders each.
extendCtxBy :: Int -> Ctx n -> (forall l. Ctx l -> Gen r) -> Gen r
extendCtxBy k ctx cont
  | k <= 0 = cont ctx
  | otherwise = withCtx ctx $ \scope -> do
      width <- chooseInt (1, 2)
      withHintedBinders width scope $ \binders ->
        extendCtxBy (k - 1) (extendCtx ctx binders) cont

-- | A context of up to four steps (up to eight names).
genCtx :: Gen SomeCtx
genCtx = do
  steps <- chooseInt (0, 4)
  extendCtxBy steps Root (pure . SomeCtx)

-- | A context with at least @k@ names, so that a renaming into it of the
-- required kind exists.
genCtxAtLeast :: Int -> Gen SomeCtx
genCtxAtLeast k = do
  SomeCtx ctx <- genCtx
  grow ctx
  where
    grow :: Ctx n -> Gen SomeCtx
    grow ctx
      | length (ctxNames ctx) >= k = pure (SomeCtx ctx)
      | otherwise = extendCtxBy 1 ctx grow

-- | Show the names of a scope.
showCtx :: Ctx n -> String
showCtx ctx = "{" <> intercalate ", " (map showName (ctxNames ctx)) <> "}"

-- | Show a name by its raw identifier.
showName :: Name n -> String
showName x = "x" <> show (nameId x)

-- * Patterns

-- | A pattern out of scope @n@, binding names fresh for @n@.
data PatIn p n where
  PatIn :: DExt n l => p n l -> PatIn p n

-- | A generator of patterns out of a given scope.
type GenPattern p = forall n. Ctx n -> Gen (PatIn p n)

-- | A single binder with a hinted name.
genNameBinder :: GenPattern NameBinder
genNameBinder ctx = withCtx ctx $ \scope -> withHintedBinder scope (pure . PatIn)

-- | Up to three binders with hinted names.
genNameBinderList :: GenPattern NameBinderList
genNameBinderList ctx = withCtx ctx $ \scope -> do
  k <- chooseInt (0, 3)
  withHintedBinders k scope (pure . PatIn)

-- | The raw names a pattern binds, in the order of its structure (left to
-- right). Each pattern type gives its own, since the library's traversal
-- ('patternRawNames') does not follow the structure for every type.
type PatternNames (p :: S -> S -> Type) = forall n l. p n l -> [Int]

-- | The name of a single binder.
nameBinderNames :: PatternNames NameBinder
nameBinderNames b = [nameId (nameOf b)]

-- | The names of a list of binders, in order.
nameBinderListNames :: PatternNames NameBinderList
nameBinderListNames = \case
  NameBinderListEmpty         -> []
  NameBinderListCons b rest -> nameId (nameOf b) : nameBinderListNames rest

-- | The raw names a pattern binds, in the order in which 'withPattern'
-- visits them.
patternRawNames :: CoSinkable p => p n l -> [Int]
patternRawNames pat = withPattern
  (\scope binder k -> withFresh scope $ \binder' ->
      k (RawNames (nameId (nameOf binder) :)) binder')
  (RawNames id)
  (\(RawNames f) (RawNames g) -> RawNames (f . g))
  emptyScope
  pat
  (\(RawNames f) _ _ -> f [])

-- | A difference list of raw names, indexed like the results of
-- 'withPattern'.
newtype RawNames (n :: S) (l :: S) (o :: S) (o' :: S) = RawNames ([Int] -> [Int])

-- | Show the names a pattern binds, in the library's order.
showPattern :: CoSinkable p => p n l -> String
showPattern = showPatternWith patternRawNames

-- | Show the names a pattern binds, in a given order.
showPatternWith :: PatternNames p -> p n l -> String
showPatternWith names pat = "[" <> unwords (map (("x" <>) . show) (names pat)) <> "]"

-- * Renamings

-- | A renaming of scope @n@ into scope @l@, as a finite table so that it
-- can be shown and composed. It is total on the names of the scope it was
-- generated for.
newtype Renaming (n :: S) (l :: S) = Renaming (IntMap (Name l))

instance Show (Renaming n l) where
  show (Renaming table) = "{" <> intercalate ", "
    [ "x" <> show x <> " ↦ " <> showName y | (x, y) <- IntMap.toList table ] <> "}"

-- | Apply a renaming.
rename :: Renaming n l -> Name n -> Name l
rename (Renaming table) x = case IntMap.lookup (nameId x) table of
  Just y  -> y
  Nothing -> error ("the renaming is not defined at " <> showName x)

-- | The identity renaming of a scope.
identityRenaming :: Ctx n -> Renaming n n
identityRenaming ctx = Renaming (IntMap.fromList [ (nameId x, x) | x <- ctxNames ctx ])

-- | The inclusion of a scope into an extension of it, i.e. 'sink'.
inclusionRenaming :: DExt n l => Ctx n -> Renaming n l
inclusionRenaming ctx = Renaming (IntMap.fromList [ (nameId x, sink x) | x <- ctxNames ctx ])

-- | Composition in diagrammatic order: first @f@, then @g@.
composeRenaming :: Renaming n l -> Renaming l k -> Renaming n k
composeRenaming (Renaming f) g = Renaming (fmap (rename g) f)

-- | An arbitrary renaming. The target must have a name if the source has.
genFunction :: Ctx n -> Ctx l -> Gen (Renaming n l)
genFunction from to = do
  let targets = ctxNames to
  pairs <- mapM (\x -> (,) (nameId x) <$> elements targets) (ctxNames from)
  pure (Renaming (IntMap.fromList pairs))

-- | An injective renaming. The target must have at least as many names as
-- the source.
genInjection :: Ctx n -> Ctx l -> Gen (Renaming n l)
genInjection from to = do
  targets <- shuffle (ctxNames to)
  pure (Renaming (IntMap.fromList (zip (map nameId (ctxNames from)) targets)))

-- | The three classes of renamings over which a law is checked, each
-- contained in the next.
data RenamingClass
  = Inclusions  -- ^ Thinnings: the identity on raw names, as 'sink' does.
  | Injections  -- ^ Injective renamings (the category \(\mathbb{I}\)).
  | Functions   -- ^ All renamings (the category \(\mathbb{F}\)).
  deriving (Eq, Show, Enum, Bounded)

-- | All classes, smallest first.
allRenamingClasses :: [RenamingClass]
allRenamingClasses = [minBound .. maxBound]

-- | Two successive extensions and their weakenings.
data Extensions n where
  Extensions :: (DExt n l, DExt l k)
             => Ctx n -> Ctx l -> Ctx k -> Weakening n l -> Weakening l k -> Extensions n

-- | Three scopes and two composable renamings of the given class.
data Chain' (n :: S) where
  Chain'
    :: Ctx n -> Ctx l -> Ctx k
    -> Renaming n l -> Renaming l k
    -> Chain' n

-- | A 'Chain'' starting at an unknown scope.
data Chain where
  Chain :: Chain' n -> Chain

-- | Generate a 'Chain' of the given class.
genChain :: RenamingClass -> Gen Chain
genChain cls = do
  SomeCtx n <- genCtx
  case cls of
    Inclusions -> do
      Extensions _ l k _ _ <- genExtensions n
      pure (Chain (Chain' n l k (inclusionRenaming n) (inclusionRenaming l)))
    Injections -> do
      SomeCtx l <- genCtxAtLeast (length (ctxNames n))
      SomeCtx k <- genCtxAtLeast (length (ctxNames l))
      f <- genInjection n l
      g <- genInjection l k
      pure (Chain (Chain' n l k f g))
    Functions -> do
      SomeCtx l <- genCtxAtLeast (min 1 (length (ctxNames n)))
      SomeCtx k <- genCtxAtLeast (min 1 (length (ctxNames l)))
      f <- genFunction n l
      g <- genFunction l k
      pure (Chain (Chain' n l k f g))

genExtensions :: Ctx n -> Gen (Extensions n)
genExtensions n = withCtx n $ \_ -> do
  k1 <- chooseInt (0, 2)
  k2 <- chooseInt (0, 2)
  extendBy k1 n $ \l -> extendBy k2 l $ \k ->
    pure (Extensions n l k weakening weakening)
  where
    -- 'extendCtxBy' with the inclusion visible to the continuation.
    extendBy :: Distinct n => Int -> Ctx n -> (forall l. DExt n l => Ctx l -> Gen r) -> Gen r
    extendBy steps ctx cont
      | steps <= 0 = cont ctx
      | otherwise = do
          width <- chooseInt (1, 2)
          withHintedBinders width (ctxScope ctx) $ \binders ->
            let ctx' = extendCtx ctx binders
             in extendBy (steps - 1) ctx' cont

-- | Show the scopes and renamings of a chain.
showChain :: Chain' n -> String
showChain (Chain' n l k f g) = unlines
  [ "n = " <> showCtx n, "l = " <> showCtx l, "k = " <> showCtx k
  , "f : n → l = " <> show f, "g : l → k = " <> show g ]

showExtensions :: Extensions n -> String
showExtensions (Extensions n l k _ _) = unlines
  [ "n = " <> showCtx n, "l = " <> showCtx l, "k = " <> showCtx k ]

-- * Laws of 'Sinkable'

-- | The laws of a 'Sinkable' type @e@, read as a functor from scopes to
-- sets. The equality is a parameter, since for terms it is α-equivalence.
data SinkableLaws e = SinkableLaws
  { -- | @sinkabilityProof identityWeakening = id@.
    sinkIdentity    :: forall n. Ctx n -> e n -> Property
    -- | @sinkabilityProof (composeWeakening f g) = sinkabilityProof g . sinkabilityProof f@.
  , sinkComposition :: forall n l k. Ctx k -> Weakening n l -> Weakening l k -> e n -> Property
    -- | On an inclusion, @sinkabilityProof weakening = sink@.
  , sinkInclusion   :: forall n l. DExt n l => Ctx l -> e n -> Property
  }

-- | The laws, for a given equality and printer.
sinkableLaws
  :: Sinkable e
  => (forall n. Ctx n -> e n -> e n -> Bool)
  -> (forall n. e n -> String)
  -> SinkableLaws e
sinkableLaws eq showE = SinkableLaws
  { sinkIdentity = \ctx t ->
      let lhs = sinkabilityProof identityWeakening t
       in counterexample ("sinkabilityProof identityWeakening t = " <> showE lhs) (eq ctx lhs t)
  , sinkComposition = \ctxK f g t ->
      let lhs = sinkabilityProof (composeWeakening f g) t
          rhs = sinkabilityProof g (sinkabilityProof f t)
       in counterexample ("sinkabilityProof (composeWeakening f g) t = " <> showE lhs) $
            counterexample ("sinkabilityProof g (sinkabilityProof f t) = " <> showE rhs) $
              eq ctxK lhs rhs
  , sinkInclusion = \ctxL t ->
      let lhs = sinkabilityProof weakening t
          rhs = sink t
       in counterexample ("sinkabilityProof weakening t = " <> showE lhs) $
            counterexample ("sink t = " <> showE rhs) $
              eq ctxL lhs rhs
  }

-- | The laws of 'SinkableLaws', by name.
data SinkLaw = SinkIdentity | SinkComposition | SinkInclusion
  deriving (Eq, Show, Enum, Bounded)

-- | A value in the first scope of a chain.
data SinkCase e where
  SinkCase :: Extensions n -> e n -> SinkCase e

genSinkCase :: (forall n. Ctx n -> Gen (e n)) -> Gen (SinkCase e)
genSinkCase genE = do
  SomeCtx n <- genCtx
  SinkCase <$> genExtensions n <*> genE n

-- | Identity, composition, and agreement with 'sink'.
sinkableSpec
  :: Sinkable e
  => (forall n. Ctx n -> e n -> e n -> Bool)   -- ^ Equality.
  -> (forall n. e n -> String)                 -- ^ Printer.
  -> (forall n. Ctx n -> Gen (e n))            -- ^ Generator.
  -> (forall n. e n -> [e n])                  -- ^ Shrinker.
  -> (RenamingClass -> SinkLaw -> Verdict)
  -> Spec
sinkableSpec eq showE genE shrinkE verdict = do
  let laws = sinkableLaws eq showE
      cases = forAllShrinkShow (genSinkCase genE) shrinkCase showCase
      shrinkCase (SinkCase chain t) = map (SinkCase chain) (shrinkE t)
      showCase (SinkCase chain t) = showExtensions chain <> "t = " <> showE t
  law (verdict Inclusions SinkIdentity) (show SinkIdentity) $
    cases $ \(SinkCase (Extensions n _ _ _ _) t) -> sinkIdentity laws n t
  law (verdict Inclusions SinkComposition) (show SinkComposition) $
    cases $ \(SinkCase (Extensions _ _ k f g) t) -> sinkComposition laws k f g t
  law (verdict Inclusions SinkInclusion) (show SinkInclusion) $
    cases $ \(SinkCase (Extensions _ l _ _ _) t) -> sinkInclusion laws l t

-- * Laws of 'CoSinkable'

-- | A pattern out of the first scope of a chain.
data PatternCase p where
  PatternCase :: DExt n i => Extensions n -> p n i -> PatternCase p

-- | Show a 'PatternCase'.
showPatternCase :: PatternNames p -> PatternCase p -> String
showPatternCase names (PatternCase chain p) = showExtensions chain <> "p : n → i = " <> showPatternWith names p

-- | Two extensions with a pattern out of its first scope.
genPatternCase :: GenPattern p -> Gen (PatternCase p)
genPatternCase genPat = do
  SomeCtx n <- genCtx
  chain <- genExtensions n
  PatIn pat <- genPat n
  pure (PatternCase chain pat)

-- | The laws of 'coSinkabilityProof', for a pattern @p : n → i@ and the
-- weakenings @f : n → l@ and @g : l → k@ of a 'PatternCase'. Write
-- @(f', p')@ for the result of @coSinkabilityProof f p@: the extended
-- weakening @f' : i → i'@ and the pushed pattern @p' : l → i'@.
data CoSinkableLaws p = CoSinkableLaws
  { -- | Pushing along the identity changes nothing: @p' = p@ and @f' = id@.
    coSinkIdentity    :: PatternCase p -> Property
    -- | Pushing along @g . f@ is pushing along @f@ and then along @g@: the
    -- pushed patterns agree and the extended weakenings compose.
  , coSinkComposition :: PatternCase p -> Property
    -- | The extended weakening extends @f@: @f' (sink x) = f x@ for every
    -- name @x@ of @n@.
  , coSinkExtension   :: PatternCase p -> Property
    -- | The extended weakening sends the binders of @p@ to the binders of
    -- @p'@, in order.
  , coSinkBinders     :: PatternCase p -> Property
  }

-- | The laws of 'coSinkabilityProof' for any 'CoSinkable' pattern type.
-- Names in different scopes are compared by their raw identifiers, and the
-- binders of a pattern are listed by the given function.
coSinkableLaws :: CoSinkable p => PatternNames p -> CoSinkableLaws p
coSinkableLaws binders = CoSinkableLaws
  { coSinkIdentity = \(PatternCase (Extensions n _ _ _ _) p) ->
      coSinkabilityProof identityWeakening p $ \f' p' ->
        let xs = namesUnder n p
         in counterexample ("pushed pattern p' = " <> showPatternWith binders p') $
              counterexample ("f' on i = " <> showOn (weakenName f') xs) $
                binders p' === binders p
                  .&&. map (nameId . weakenName f') xs === map nameId xs
  , coSinkComposition = \(PatternCase (Extensions n _ _ f g) p) ->
      coSinkabilityProof (composeWeakening f g) p $ \h q ->
        coSinkabilityProof f p $ \f' p' ->
          coSinkabilityProof g p' $ \g' p'' ->
            let xs = namesUnder n p
             in counterexample ("pushed along g . f: " <> showPatternWith binders q) $
                  counterexample ("pushed along f, then g: " <> showPatternWith binders p'') $
                    counterexample ("(g . f)' on i = " <> showOn (weakenName h) xs) $
                      counterexample ("g' . f' on i = " <> showOn (weakenName g' . weakenName f') xs) $
                        binders q === binders p''
                          .&&. map (nameId . weakenName h) xs === map (nameId . weakenName g' . weakenName f') xs
  , coSinkExtension = \(PatternCase (Extensions n _ _ f _) p) ->
      coSinkabilityProof f p $ \f' _p' ->
        let outer = ctxNames n
         in counterexample ("f' on n = " <> showOn (weakenName f' . sink) outer) $
              map (nameId . weakenName f' . sink) outer === map (nameId . weakenName f) outer
  , coSinkBinders = \(PatternCase (Extensions _ _ _ f _) p) ->
      coSinkabilityProof f p $ \f' p' ->
        counterexample ("pushed pattern p' = " <> showPatternWith binders p') $
          map (nameId . weakenName f' . UnsafeName) (binders p) === binders p'
  }
  where
    -- The names of the scope a pattern extends to: the outer ones, then
    -- the bound ones.
    namesUnder :: (CoSinkable p, DExt n i) => Ctx n -> p n i -> [Name i]
    namesUnder n p = ctxNames (extendCtx n p)

    showOn :: (Name a -> Name b) -> [Name a] -> String
    showOn h xs = "{" <> intercalate ", " [ showName x <> " ↦ " <> showName (h x) | x <- xs ] <> "}"

-- | The laws of 'CoSinkableLaws', by name, and the law of the traversal
-- order of 'withPattern'.
data CoSinkLaw
  = CoSinkIdentity | CoSinkComposition | CoSinkExtension | CoSinkBinders
  | WithPatternOrder | NameBinderListOfOrder | RebuiltOrder
  deriving (Eq, Show, Enum, Bounded)

-- | 'withPattern' visits the binders of a pattern in the order of its
-- structure. 'addSubstPattern', 'nameBinderListOf' and
-- 'withRefreshedPattern' rely on this.
withPatternOrderLaw :: CoSinkable p => PatternNames p -> p n l -> Property
withPatternOrderLaw binders p =
  counterexample "the order of the pattern is on the left, the order of withPattern on the right" $
    binders p === patternRawNames p

-- | 'nameBinderListOf' lists the binders of a pattern in the order in which
-- 'withPattern' visits them, as its default does.
nameBinderListOfLaw :: CoSinkable p => p n l -> Property
nameBinderListOfLaw p =
  counterexample "nameBinderListOf on the left, the order of withPattern on the right" $
    nameBinderListNames (nameBinderListOf p) === patternRawNames p

-- | Traversing the rebuilt pattern recovers the replacements in the
-- order supplied. Refreshing just the first binder of [0,1] in {0,3}
-- gives [4,1], which a set would enumerate as [1,4].
rebuiltOrderLaw :: CoSinkable p => PatternCase p -> Property
rebuiltOrderLaw (PatternCase (Extensions _ _ target _ _) pat) =
  withCtx target $ \scope -> withPattern
    (\s b k -> withRefreshed s (nameOf b) $ \b' ->
        k (RawNames (nameId (nameOf b') :)) b')
    (RawNames id)
    (\(RawNames f) (RawNames g) -> RawNames (f . g))
    scope
    pat
    (\(RawNames f) pat' _ -> counterexample "supplied binders on the left, rebuilt on the right" $
        f [] === patternRawNames pat')

-- | Weakening and the traversal order of patterns.
coSinkableSpec :: CoSinkable p => PatternNames p -> GenPattern p -> Spec
coSinkableSpec binders genPat = do
  let cases = forAllShow (genPatternCase genPat) (showPatternCase binders)
  law Holds "withPattern visits binders in the order of the pattern" $
    cases (lawOf WithPatternOrder)
  law Holds "nameBinderListOf lists the binders in the order of withPattern" $
    cases (lawOf NameBinderListOfOrder)
  law Holds "withPattern preserves the order of replacement binders" $
    cases (lawOf RebuiltOrder)
  forM_ [CoSinkIdentity, CoSinkComposition, CoSinkExtension, CoSinkBinders] $ \name ->
    law Holds (show name) (cases (lawOf name))
  where
    laws = coSinkableLaws binders
    lawOf CoSinkIdentity    = coSinkIdentity laws
    lawOf CoSinkComposition = coSinkComposition laws
    lawOf CoSinkExtension   = coSinkExtension laws
    lawOf CoSinkBinders     = coSinkBinders laws
    lawOf WithPatternOrder  = \(PatternCase _ p) -> withPatternOrderLaw binders p
    lawOf RebuiltOrder = rebuiltOrderLaw
    lawOf NameBinderListOfOrder = \(PatternCase _ p) -> nameBinderListOfLaw p

-- * Laws of 'UnifiablePattern'

-- | Two patterns out of the same scope, which bind the same number of names.
data PatPair p n where
  PatPair :: (DExt n l, DExt n r) => p n l -> p n r -> PatPair p n

-- | A generator of pairs of patterns of the same shape.
type GenPatternPair p = forall n. Ctx n -> Gen (PatPair p n)

-- | Two lists of the same length, of up to three hinted binders each.
genNameBinderListPair :: GenPatternPair NameBinderList
genNameBinderListPair ctx = withCtx ctx $ \scope -> do
  k <- chooseInt (0, 3)
  withHintedBinders k scope $ \l ->
    withHintedBinders k scope $ \r -> pure (PatPair l r)

-- | The verdict of 'unifyPatternsIn' on two patterns of the same shape
-- pairs their binders by position: its renamings send the @j@-th binder of
-- each side to the same name, and distinct positions to distinct names.
unifyPatternsLaw :: UnifiablePattern p => PatternNames p -> Ctx n -> PatPair p n -> Property
unifyPatternsLaw binders ctx (PatPair l r) = withCtx ctx $ \scope ->
  let xs = binders l
      ys = binders r
      positional us vs =
        counterexample ("left binders become " <> show us) $
          counterexample ("right binders become " <> show vs) $
            us === vs .&&. counterexample "two positions are merged" (distinct us)
   in counterexample ("left pattern = " <> showPatternWith binders l) $
        counterexample ("right pattern = " <> showPatternWith binders r) $
          case unifyPatternsIn scope l r of
            SameNameBinders _ ->
              counterexample "SameNameBinders" $ positional xs ys
            RenameLeftNameBinder _ f ->
              counterexample "RenameLeftNameBinder" $ positional (map (renamed f) xs) ys
            RenameRightNameBinder _ g ->
              counterexample "RenameRightNameBinder" $ positional xs (map (renamed g) ys)
            RenameBothBinders _ f g ->
              counterexample "RenameBothBinders" $ positional (map (renamed f) xs) (map (renamed g) ys)
            NotUnifiable ->
              counterexample "NotUnifiable" False
  where
    -- The name a binder renaming assigns to a bound name.
    renamed :: (NameBinder a b -> NameBinder a c) -> Int -> Int
    renamed f x = nameId (nameOf (f (UnsafeNameBinder (UnsafeName x))))
    distinct us = and [ u /= v | (i, u) <- zip [0 :: Int ..] us, (j, v) <- zip [0 :: Int ..] us, i < j ]

-- | The positional law of 'unifyPatternsIn' on pairs of patterns.
unifyPatternsSpec :: UnifiablePattern p => PatternNames p -> GenPatternPair p -> Verdict -> Spec
unifyPatternsSpec binders genPair verdict =
  law verdict "unifyPatternsIn pairs binders position by position" $
    forAllShow (genSomePair genPair) showSomePair $ \(SomePair ctx pair) -> unifyPatternsLaw binders ctx pair
  where
    showSomePair (SomePair ctx _) = "n = " <> showCtx ctx

-- | A pair of patterns out of an unknown scope.
data SomePair p where
  SomePair :: Ctx n -> PatPair p n -> SomePair p

genSomePair :: GenPatternPair p -> Gen (SomePair p)
genSomePair genPair = do
  SomeCtx ctx <- genCtx
  SomePair ctx <$> genPair ctx

-- * Running laws

-- | What we expect of a law.
data Verdict
  = Holds
    -- | The law fails by design, for the reason given. The test checks that
    -- it still fails ('expectFailure'), so that the suite notices a change.
    -- Some counterexamples are rare, so the search runs up to 50000 cases
    -- and stops at the first.
  | ByDesign String

-- | Check a law on at least 1000 cases, or check that a law that fails by
-- design still fails.
law :: Testable p => Verdict -> String -> p -> Spec
law Holds name p =
  modifyMaxSuccess (max 1000) (it name (property p))
law (ByDesign why) name p =
  it (name <> " (fails by design: " <> why <> ")") (expectFailure (withMaxSuccess 50000 p))
