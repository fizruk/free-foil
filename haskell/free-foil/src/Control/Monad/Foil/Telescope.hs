{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE InstanceSigs        #-}
{-# LANGUAGE RankNTypes          #-}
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
-- What this module does not fix is what a payload /is/. The payload type is a
-- parameter, and the operations that need to look inside one, such as the
-- support a dependency closure needs, take the looking function as an
-- argument. A client instantiates the labels and payloads to its own types.
-- To close a declaration over the fields it uses, apply 'closeOverTelescope'
-- and then 'withThinnedNameBinderList'.
module Control.Monad.Foil.Telescope
  ( Telescope (..)
  , withOpenedTelescope
  , foldrTelescope
  , telescopePayloads
  , payloadsAgree
  , Param (..)
  , telescopeParams
  , telescopeBinders
  , closeOverTelescope
  ) where

import           Control.Monad.Foil.Internal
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

-- | A telescope is a pattern, so the foil's own machinery walks it.
--
-- 'coSinkabilityProof' typechecks only because a payload is sunk by the
-- renaming of the scope /before/ its binder, rather than by the extended one.
--
-- 'withPattern' has to be written out rather than derived. The generic
-- implementation refuses a pattern with a field indexed by a scope, since it
-- would leave a payload that names a refreshed binder pointing at the name
-- that binder used to have. This instance follows the recipe in
-- 'transportPayload': a 'PatternTransport' threaded through the traversal,
-- with each payload moved by the transport and the scope reached /before/ its
-- own binder. Moving a payload may refresh its own binders, which is why the
-- instance needs @'RelMonad' 'Name' e@.
--
-- 'nameBinderListOf' is 'telescopeBinders', which reads the binders off the
-- telescope rather than rebuilding it with 'withPattern'.
instance (Sinkable e, RelMonad Name e) => CoSinkable (Telescope label e) where
  coSinkabilityProof rename TelescopeEmpty cont = cont rename TelescopeEmpty
  coSinkabilityProof rename (TelescopeCons label payload binder rest) cont =
    coSinkabilityProof rename binder $ \rename' binder' ->
      coSinkabilityProof rename' rest $ \rename'' rest' ->
        cont rename''
          (TelescopeCons label (sinkabilityProof rename payload) binder' rest')

  withPattern
    :: forall f o n l r. Distinct o
    => (forall x y z r'. Distinct z
          => Scope z
          -> NameBinder x y
          -> (forall z'. DExt z z' => f x y z z' -> NameBinder z z' -> r')
          -> r')
    -> (forall x z z'. DExt z z' => f x x z z')
    -> (forall x y y' z z' z''. (DExt z z', DExt z' z'')
          => f x y z z' -> f y y' z' z'' -> f x y' z z'')
    -> Scope o
    -> Telescope label e n l
    -> (forall o'. DExt o o' => f n l o o' -> Telescope label e o o' -> Scope o' -> r)
    -> r
  withPattern withBinder unit comp = go verbatimTransport
    where
      go :: forall n' l' o' r'. Distinct o'
         => PatternTransport n' o'
         -> Scope o'
         -> Telescope label e n' l'
         -> (forall o''. DExt o' o''
               => f n' l' o' o'' -> Telescope label e o' o'' -> Scope o'' -> r')
         -> r'
      go _transport scope TelescopeEmpty cont = cont unit TelescopeEmpty scope
      go transport scope (TelescopeCons label payload binder rest) cont =
        withBinder scope binder $ \fbinder binder' ->
          go (transportUnderBinder transport binder binder')
             (extendScope binder' scope)
             rest $ \frest rest' scope'' ->
            cont (comp fbinder frest)
              (TelescopeCons label (transportPayload scope transport payload) binder' rest')
              scope''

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
instance (Sinkable e, RelMonad Name e) => SinkableK (Telescope label e) where
  sinkabilityProofK = sinkabilityProofKViaCoSinkable

-- | Visit each type before its binder. Following Nikolai Kudasov's
-- telescope comparison, labels record spellings. A client can read both
-- labels when it pairs the binders.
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
instance (Sinkable e, AlphaEquiv e, RelMonad Name e)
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

-- | The steps of a telescope, outermost first.
--
-- @since 0.4.0
telescopeParams
  :: (Sinkable e, Distinct l)
  => Telescope label e n l -> [Param label e l]
telescopeParams TelescopeEmpty = []
telescopeParams (TelescopeCons label ty binder rest) =
  -- 'assertExt' does not look at its argument. The binders of the rest are a
  -- pattern without the 'RelMonad' constraint that the telescope itself needs.
  case (assertExt binder, assertExt (telescopeBinders rest)) of
    (Ext, Ext) ->
      Param label (sink (nameOf binder)) (sink ty)
        : telescopeParams rest

-- | The chain of binders a telescope forms.
--
-- This is 'nameBinderListOf' at a telescope, as a function of its own, which
-- needs no 'RelMonad' instance for the payloads.
--
-- @since 0.4.0
telescopeBinders :: Telescope label e n l -> NameBinderList n l
telescopeBinders TelescopeEmpty = NameBinderListEmpty
telescopeBinders (TelescopeCons _ _ binder rest) =
  NameBinderListCons binder $! telescopeBinders rest

-- | Close a set of parameters under the parameters their payloads need.
--
-- Keeping a parameter puts its payload into the result, so whatever that
-- payload mentions has to be kept too. A payload mentions only the parameters
-- before it, so working from the inside out settles it in one pass.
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

