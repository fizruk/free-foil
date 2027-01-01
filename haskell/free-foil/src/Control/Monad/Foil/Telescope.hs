{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE InstanceSigs        #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE RoleAnnotations     #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies        #-}
{-# OPTIONS_GHC -Wno-redundant-constraints #-}

-- | The labelled telescope: a chain of binders, each carrying a label and a
-- payload in the scope before it.
--
-- This is the pattern behind a module's parameter block, a record signature,
-- or an algebraic theory: @(A : 𝕌) (m : A → A → A)@ is a two-step
-- telescope whose second payload mentions the first binder. Because a
-- telescope is a pattern ('CoSinkable', 'UnifiablePattern'), scope extension,
-- the names of a block, and α-equivalence of blocks come from the pattern
-- machinery, with the payloads compared through 'AlphaEquiv'.
--
-- Use 'closeSelection' to find the declarations needed by a term and
-- the names it needs from the starting scope. Each payload determines
-- its own dependencies through 'supportOf'. To keep the required
-- declarations and restrict their payloads, use 'closeAndThin'.
module Control.Monad.Foil.Telescope
  ( Telescope (..)
  , withOpenedTelescope
  , foldrTelescope
  , telescopePayloads
  , payloadsAgree
  , Param (..)
  , telescopeParams
  , telescopeBinders
  , Selection (..)
  , closeSelection
  , closeOverTelescope
  , MissingDependencies (..)
  , Thinned
  , thin
  , openThinned
  , withThinned
  , closeAndThin
  ) where

import           Control.Monad.Foil.Internal
import           Control.Monad.Foil.Restriction (Restrictable, restrictToAll, supportOf)
import           Data.Coerce                 (coerce)

-- | A labelled telescope: a chain of binders, each carrying a label and a
-- payload in the scope before it.
--
-- The payload of a step lives in the scope the steps before it extend to, which
-- is what makes this a telescope rather than a list. For a module's parameters
-- the label is how the parameter is spelled and the payload is its type, so
-- that @(A : 𝕌) (m : A → A → A)@ is a two-step telescope whose second payload
-- mentions the first binder.
--
-- See 'NameBinderList', which this follows almost line for line.
--
-- @since 0.4.0
data Telescope label e n l where
  TelescopeEmpty :: Telescope label e n n
  TelescopeCons
    :: label                        -- ^ How the step is labelled.
    -> e n                          -- ^ Its payload, in the scope before it.
    -> NameBinder n i          -- ^ The binder it introduces.
    -> Telescope label e i l        -- ^ The steps after it.
    -> Telescope label e n l

-- Rebuild a telescope by processing a declaration in its own prefix.
-- Both the payload and the state for the next declaration can use the
-- same result, for instance the evaluated type of the current variable.
walkTelescope
  :: Distinct o
  => (forall x x' y r'. Distinct y
      => Scope y -> m x y -> label -> a x -> NameBinder x x'
      -> (forall y'. DExt y y' => b y -> NameBinder y y' -> Scope y' -> m x' y' -> r')
      -> r')
  -> Scope o -> m i o -> Telescope label a i j
  -> (forall l. DExt o l => m j l -> Telescope label b o l -> Scope l -> r)
  -> r
walkTelescope _ scope m TelescopeEmpty k = k m TelescopeEmpty scope
walkTelescope step scope m (TelescopeCons label a x rest) k =
  step scope m label a x $ \b x' s m' ->
    walkTelescope step s m' rest $ \end out s' ->
      k end (TelescopeCons label b x' out) s'

-- | Weaken and map each type in the prefix before its binder.
-- The caller of 'withMappedPattern' supplies the action on types.
instance Sinkable e => CoSinkable (Telescope label e) where
  coSinkabilityProof rename TelescopeEmpty cont = cont rename TelescopeEmpty
  coSinkabilityProof rename (TelescopeCons label payload binder rest) cont =
    coSinkabilityProof rename binder $ \rename' binder' ->
      coSinkabilityProof rename' rest $ \rename'' rest' ->
        cont rename''
          (TelescopeCons label (sinkabilityProof rename payload) binder' rest')

  nameBinderListOf = telescopeBinders

  type Payload (Telescope label e) = e

  -- Each payload goes through the map reached before its own binder, so that
  -- a substitution reaches the types of the steps.
  withMappedPattern
    :: forall m o n l r. Distinct o
    => (forall x y z r'. Distinct z => Scope z -> NameBinder x y -> (forall z'. DExt z z' => NameBinder z z' -> r') -> r')
    -> (forall x x' y y'. DExt y y' => m x y -> NameBinder x x' -> NameBinder y y' -> m x' y')
    -> (forall x y y'. DExt y y' => m x y -> m x y')
    -> (forall x y. Distinct y => Scope y -> m x y -> e x -> e y)
    -> Scope o
    -> m n o
    -> Telescope label e n l
    -> (forall o'. DExt o o' => m l o' -> Telescope label e o o' -> Scope o' -> r)
    -> r
  withMappedPattern refresh extend _sinkMap mapPayload =
    walkTelescope $ \scope m _ ty x k ->
      refresh scope x $ \x' ->
        k (mapPayload scope m ty) x' (extendScope x' scope) (extend m x x')

  foldrPattern field bind = foldrTelescope (\_ ty b z -> field ty (bind b z))

-- | Open a telescope one declaration at a time. In @(x : A) (y : B x)@,
-- the step can evaluate @A@ once, use the result to rebuild the first
-- field, and assume @x : A@ when evaluating @B x@. The rebuilt field
-- belongs to the scope before its binder. The new state belongs to the
-- scope after it.
--
-- > step s (Context env types) _ ty fresh extend =
-- >   let v = eval s env ty
-- >   in (v, Context (extend env) (addNameBinder fresh (sink v) (sink1 types)))
--
-- The continuation can extend another substitution using the same
-- binders. This use of two environments follows Renata Shakirova and
-- Nikolai Kudasov's dependent types example in free-foil-NBE.
--
-- @since 0.7.0
withOpenedTelescope
  :: Distinct o
  => Scope o -> m i o
  -> (forall x x' y y'. (Distinct y, DExt y y')
      => Scope y -> m x y -> label -> a x -> FreshBinder y y'
      -> (forall e. (Sinkable e, InjectName e)
          => Substitution e x y -> Substitution e x' y')
      -> (b y, m x' y'))
  -> Telescope label a i j
  -> (forall l. DExt o l => FreshPattern (Telescope label b) o l
      -> Scope l -> m j l
      -> (forall e. (Sinkable e, InjectName e)
          => Substitution e i o -> Substitution e j l)
      -> r)
  -> r
withOpenedTelescope scope m step tel k =
  walkTelescope
    (\s (Frame state (PatternExtension past)) label a x next ->
      withOpenedBinder s x $ \fresh s' extend ->
        let (b, state') = step s state label a fresh extend
        in next b (binderOf fresh) s' (Frame state' (PatternExtension (extend . past))))
    scope (Frame m (PatternExtension id)) tel $ \(Frame end (PatternExtension ext)) out s ->
      k (UnsafeFreshPattern out) s end ext

data Frame m i o j l = Frame (m j l) (PatternExtension i o j l)

-- | Fold declarations from right to left. Each step sees the label,
-- the field in its own scope, and the binder that follows it.
--
-- @since 0.7.0
foldrTelescope
  :: (forall i j. label -> e i -> NameBinder i j -> r j -> r i)
  -> Telescope label e n l -> r l -> r n
foldrTelescope _ TelescopeEmpty z = z
foldrTelescope step (TelescopeCons label ty b rest) z =
  step label ty b (foldrTelescope step rest z)

-- | A telescope is sinkable through its 'coSinkabilityProof', so that it can
-- be the binder of a term ('Control.Monad.Free.Foil.substitute' asks for
-- 'SinkableK').
instance Sinkable e => SinkableK (Telescope label e) where
  sinkabilityProofK = sinkabilityProofKViaCoSinkable

-- | Visit each type before its binder. The binder callback receives
-- both spellings.
instance Align (Telescope label e) where
  type Label (Telescope label e) = label
  align _ _ c TelescopeEmpty TelescopeEmpty = Just c
  align field step c (TelescopeCons x a u xs) (TelescopeCons y b v ys) = do
    c' <- field c a b
    align field step (step c' x u y v) xs ys
  align _ _ _ _ _ = Nothing

-- | Labels do not affect α-equivalence.
instance AlphaEquiv e => MatchPattern (Telescope label e) where
  matchUnder = matchBy alphaEquivUnder

-- | 'unifyPatterns' pairs the binders by position. 'unifyPatternsIn'
-- additionally compares the types starting in a common outer scope.
instance (Sinkable e, AlphaEquiv e)
    => UnifiablePattern (Telescope label e) where
  -- The shape of a telescope is its length, so pairing its binders in order is
  -- enough here.
  unifyPatterns tele1 tele2 =
    coerce (unifyPatterns (telescopeBinders tele1) (telescopeBinders tele2))

  unifyPatternsIn scope tele1 tele2
    | payloadsAgree scope tele1 tele2 verdict = verdict
    | otherwise                               = NotUnifiable
    where
      verdict = unifyPatterns tele1 tele2

-- | The payloads of a telescope, each moved into its innermost scope.
--
-- Sinking is free, so putting them all in one scope costs nothing and lets a
-- renaming be applied to the whole block at once.
--
-- @since 0.4.0
telescopePayloads
  :: (Sinkable e, Distinct l) => Telescope label e n l -> [e l]
telescopePayloads = map paramType . telescopeParams

-- | Do the types agree when the binders are paired by position?
-- Compare the two types at each prefix, since a later binder can hide
-- a name used in either type. A failed unification always gives 'False'.
--
-- @since 0.4.0
payloadsAgree
  :: AlphaEquiv e
  => Scope n
  -> Telescope label e n l
  -> Telescope label e n r
  -> UnifyNameBinders (Telescope label e) n l r
  -> Bool
payloadsAgree _ _ _ NotUnifiable = False
payloadsAgree _ xs ys _ = case matchUnder identity xs ys of
  Nothing -> False
  Just _  -> True

-- | One step of a telescope, with everything about it moved into the innermost
-- scope.
--
-- Sinking is free, so this is the convenient form for anything that has to
-- compare parameters with the names of a term checked under all of them.
--
-- @since 0.4.0
data Param label e l = Param
  { paramLabel :: label
  , paramName  :: Name l
  , paramType  :: e l
  }

-- | The steps of a telescope, outermost first. Producing the first
-- parameter evaluates the whole chain of binders. Labels and payloads
-- remain lazy.
--
-- @since 0.4.0
telescopeParams
  :: (Sinkable e, Distinct l)
  => Telescope label e n l -> [Param label e l]
telescopeParams = snd . go
  where
    -- Share the evidence for each suffix with the preceding step.
    go :: (Sinkable e, Distinct l)
       => Telescope label e i l -> (ExtEvidence i l, [Param label e l])
    go TelescopeEmpty = (Ext, [])
    go (TelescopeCons label ty binder rest) =
      case (assertExt binder, go rest) of
        (Ext, (Ext, ps)) -> (Ext, Param label (sink (nameOf binder)) (sink ty) : ps)

-- | The chain of binders a telescope forms.
--
-- This is 'nameBinderListOf' at a telescope, as a function of its own, which
-- needs no 'Sinkable' instance for the payloads.
--
-- @since 0.4.0
telescopeBinders :: Telescope label e n l -> NameBinderList n l
telescopeBinders TelescopeEmpty = NameBinderListEmpty
telescopeBinders (TelescopeCons _ _ binder rest) =
  NameBinderListCons binder $! telescopeBinders rest

-- | The dependencies of a request in a particular telescope.
-- Two telescopes with the same binders can have different payloads.
--
-- @since 0.7.0
data Selection n l = Selection
  { selected :: NameSet l  -- ^ Required declarations of the telescope.
  , external :: NameSet n  -- ^ Required names from the starting scope.
  }

-- | Find the least selection containing the requested declarations and
-- their dependencies. For example, in @(A : U) (x : A) (f : A → B)@ over
-- @B@, requesting @f@ selects @A@ and @f@ and reports @B@ as external.
-- Requesting only @B@ selects no declarations.
--
-- Start with 'checkFreshPattern' or take the fresh telescope from
-- 'withOpenedTelescope'. Freshness ensures that a later binder cannot
-- hide a dependency of an earlier declaration.
--
-- @since 0.7.0
closeSelection
  :: forall label e n l. (Distinct n, Restrictable e)
  => FreshPattern (Telescope label e) n l -> NameSet l -> Selection n l
closeSelection fresh roots = withFreshPatternExt fresh $
  snd (go (patternOf fresh))
  where
    -- At each step the external names are exactly those still needed
    -- from the prefix. Share the suffix inclusion as in telescopeParams.
    go :: Distinct l => Telescope label e i l -> (ExtEvidence i l, Selection i l)
    go TelescopeEmpty = (Ext, Selection emptyNameSet roots)
    go (TelescopeCons _ ty b rest) =
      case (assertExt b, go rest) of
        (Ext, (Ext, Selection kept need))
          | nameSetMember (nameOf b) need ->
              (Ext, Selection (nameSetInsert (sink (nameOf b)) kept)
                              (unsinkNameSet b need <> supportOf ty))
          | otherwise -> (Ext, Selection kept (unsinkNameSet b need))

-- | Close a set of parameters under the parameters their payloads need.
--
-- Keeping a parameter puts its payload into the result, so whatever that
-- payload mentions has to be kept too. A payload mentions only the parameters
-- before it, so working from the inside out settles it in one pass.
--
-- Supply parameters in declaration order from a fresh telescope.
-- For a 'Restrictable' payload, 'closeSelection' takes the fresh telescope
-- directly and separates the external names.
--
-- The support of a payload is the caller's to supply, since the library does
-- not know what a payload is. For terms of the free foil it is
-- 'Control.Monad.Free.Foil.supportOf'.
--
-- @since 0.4.0
closeOverTelescope
  :: Distinct l
  => (e l -> NameSet l)  -- ^ The support of a payload.
  -> [Param label e l] -> NameSet l -> NameSet l
closeOverTelescope supportOfPayload params wanted = foldr close wanted params
  where
    close p keep
      | nameSetMember (paramName p) keep = keep <> supportOfPayload (paramType p)
      | otherwise                        = keep


-- | The first retained declaration whose payload needs discarded names,
-- together with all such names in that payload. Both are in the original
-- final scope.
--
-- @since 0.7.0
data MissingDependencies l = MissingDependencies (Name l) (NameSet l)

-- | A fresh telescope over the original base, with its final scope
-- included in the original final scope. As in Conor McBride's
-- /Everybody's Got To Be Somewhere/ (§5), we package a value with
-- its inclusion. The selection may keep unused declarations.
--
-- @since 0.7.0
data Thinned label e n l where
  Kept :: (DExt n m, DExt m l)
       => FreshPattern (Telescope label e) n m -> Scope m -> Thinned label e n l
type role Thinned nominal nominal nominal nominal

-- | Keep exactly the requested declarations in their original order.
-- The starting scope stays intact. Restrict each retained payload to
-- the prefix before its binder. For example, if only a disposable cache
-- on @x@ mentions an earlier @a@, keeping @x@ alone succeeds. The payload's
-- 'Restrictable' instance must drop or rebuild that cache.
--
-- In @(A : U) (x : A) (f : A → A)@, keeping just @f@ fails with
-- @MissingDependencies f {A}@. Use 'closeAndThin' to include @A@.
--
-- @since 0.7.0
thin
  :: (Distinct n, Restrictable e)
  => Scope n -> FreshPattern (Telescope label e) n l -> NameSet l
  -> Either (MissingDependencies l) (Thinned label e n l)
thin base fresh keep = withThinned base fresh keep Kept

-- | Open the result once to restrict several terms to the same scope.
--
-- @since 0.7.0
openThinned
  :: Thinned label e n l
  -> (forall m. (DExt n m, DExt m l)
      => FreshPattern (Telescope label e) n m -> Scope m -> r)
  -> r
openThinned (Kept fresh scope) k = k fresh scope

-- | Like 'thin' followed by 'openThinned', for immediate use.
--
-- @since 0.7.0
withThinned
  :: forall label e n l r. (Distinct n, Restrictable e)
  => Scope n -> FreshPattern (Telescope label e) n l -> NameSet l
  -> (forall m. (DExt n m, DExt m l)
      => FreshPattern (Telescope label e) n m -> Scope m -> r)
  -> Either (MissingDependencies l) r
withThinned base fresh keep k = withFreshPatternExt fresh $
  go base (patternOf fresh) $ \out -> k (UnsafeFreshPattern out)
  where
    -- j is the retained part of the original prefix i. Every suffix
    -- of the fresh input is fresh for its own prefix.
    go :: (Distinct j, DExt j i, DExt i l)
       => Scope j -> Telescope label e i l
       -> (forall m. (DExt j m, DExt m l) => Telescope label e j m -> Scope m -> r)
       -> Either (MissingDependencies l) r
    go small TelescopeEmpty done = Right (done TelescopeEmpty small)
    go small (TelescopeCons label ty b rest) done =
      let freshB = UnsafeFreshBinder b
      in withFreshExt freshB $
        withFreshPatternExt (UnsafeFreshPattern rest) $
          let x = sink (nameOf b)
          in if nameSetMember x keep
             then case restrictToAll small ty of
               Left missing -> Left (MissingDependencies x (sink missing))
               Right ty' -> withRetainedBinder small freshB $ \b' ->
                 go (extendScope b' small) rest $ \suffix ->
                   done (TelescopeCons label ty' b' suffix)
             else go small rest done

-- The binder is fresh for i, hence also for its subset j. Thus
-- withRefreshed preserves its id. Adding the same id to both prefixes
-- preserves the inclusion j ⊆ i.
withRetainedBinder
  :: forall j i i' r. (Distinct j, DExt j i, DExt i i')
  => Scope j -> FreshBinder i i'
  -> (forall j'. (DExt j j', DExt j' i') => NameBinder j j' -> r)
  -> r
withRetainedBinder small b k =
  withRefreshed small (nameOf (binderOf b)) $ \(b' :: NameBinder j j') ->
    case unsafeExt :: ExtEvidence j' i' of
      Ext -> k b'

-- | Close the request under dependencies and keep the resulting
-- declarations. For example, requesting @f@ in the example for 'thin'
-- gives @(A : U) (f : A → A)@.
--
-- @since 0.7.0
closeAndThin
  :: (Distinct n, Restrictable e)
  => Scope n -> FreshPattern (Telescope label e) n l -> NameSet l
  -> Either (MissingDependencies l) (Thinned label e n l)
closeAndThin base fresh roots = thin base fresh (selected (closeSelection fresh roots))
