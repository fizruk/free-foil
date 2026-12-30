{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE KindSignatures      #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE TypeFamilies        #-}

-- | A chain of declarations distinguishes a reference to an outer name
-- from one to an earlier binder. Both must follow the map of their prefix.
module Control.Monad.Foil.PatternTransportSpec (spec) where

import           Test.Hspec

import qualified Control.Monad.Foil as Foil
import           Control.Monad.Foil.Example (Expr (..))

-- | A chain of binders, each carrying a name in the scope before it.
data Chain (n :: Foil.S) (l :: Foil.S) where
  ChainEmpty :: Chain n n
  ChainCons  :: Foil.Name n -> Foil.NameBinder n i -> Chain i l -> Chain n l

instance Foil.CoSinkable Chain where
  type Payload Chain = Foil.Name

  foldrPattern _ _ ChainEmpty z = z
  foldrPattern field bind (ChainCons a x rest) z =
    field a (bind x (Foil.foldrPattern field bind rest z))

  withMappedPattern _ _ _ _ scope m ChainEmpty cont = cont m ChainEmpty scope
  withMappedPattern refresh extend weaken field scope m (ChainCons a x rest) cont =
    refresh scope x $ \x' ->
      Foil.withMappedPattern refresh extend weaken field
        (Foil.extendScope x' scope) (extend m x x') rest $ \m' rest' inner ->
          cont m' (ChainCons (field scope m a) x' rest') inner

  coSinkabilityProof rename ChainEmpty cont = cont rename ChainEmpty
  coSinkabilityProof rename (ChainCons payload binder rest) cont =
    Foil.coSinkabilityProof rename binder $ \rename' binder' ->
      Foil.coSinkabilityProof rename' rest $ \rename'' rest' ->
        cont rename'' (ChainCons (Foil.weakenName rename payload) binder' rest')

  nameBinderListOf ChainEmpty = Foil.NameBinderListEmpty
  nameBinderListOf (ChainCons _ b rest) =
    Foil.NameBinderListCons b (Foil.nameBinderListOf rest)

refreshChain
  :: Foil.Distinct o
  => Foil.Scope o -> Foil.PatternTransport n o -> Chain n l
  -> (forall o'. Foil.DExt o o' => Chain o o' -> r)
  -> r
refreshChain scope transport chain cont =
  Foil.withMappedPattern Foil.refreshBinder Foil.transportUnderBinder Foil.sink
    Foil.transportPayload scope transport chain (\_ chain' _ -> cont chain')

-- | A chain of two binders, allocated under one binder that it does not bind.
--
-- The binders are the raw names 1 and 2. The first payload is the raw name 0,
-- which the chain does not bind; the second is the raw name 1, which it does.
withChain
  :: (forall i l. (Foil.Distinct i, Foil.DExt i l) =>
       Foil.Scope i -> Chain i l -> Foil.Scope l -> r) -> r
withChain cont =
  Foil.withFresh Foil.emptyScope $ \a ->
    let s = Foil.extendScope a Foil.emptyScope in
    Foil.withFresh s $ \x ->
      let s' = Foil.extendScope x s in
      Foil.withFresh s' $ \y ->
        cont s (ChainCons (Foil.nameOf a) x (ChainCons (Foil.nameOf x) y ChainEmpty))
          (Foil.extendScope y s')

binders :: Chain n l -> [Foil.RawName]
binders ChainEmpty                  = []
binders (ChainCons _ binder rest)   = Foil.nameId (Foil.nameOf binder) : binders rest

payloads :: Chain n l -> [Foil.RawName]
payloads ChainEmpty                 = []
payloads (ChainCons payload _ rest) = Foil.nameId payload : payloads rest

spec :: Spec
spec = do
  describe "a pattern with scoped payloads" $ do
    it "is built with the binders and payloads the tests expect" $
      withChain $ \_ chain _ ->
        (binders chain, payloads chain) `shouldBe` ([1, 2], [0, 1])

    it "visits both fields when folding the chain" $
      withChain $ \_ chain _ ->
        Foil.foldMapPayloads (const [()]) chain `shouldBe` [(), ()]

    it "keeps both references in the original scope" $
      withChain $ \s chain _ ->
        refreshChain s Foil.verbatimTransport chain $ \out ->
          (binders out, payloads out) `shouldBe` ([1, 2], [0, 1])

    it "keeps the outer name and follows the refreshed first binder" $
      withChain $ \_ chain target ->
        refreshChain target (Foil.sink Foil.verbatimTransport) chain $ \out ->
          (binders out, payloads out) `shouldBe` ([3, 4], [0, 3])

    it "maps the first field even if both binder ids stay available" $
      withChain $ \_ chain _ ->
        Foil.withFreshIn (Foil.NameRange 7 7) Foil.emptyScope $ \b ->
          let target = Foil.extendScope b Foil.emptyScope
              transport = Foil.renamingTransport (const (Foil.nameOf b))
          in refreshChain target transport chain $ \out ->
            (binders out, payloads out) `shouldBe` ([1, 2], [7, 1])

    it "avoids capture when the image of a free name occurs as a binder" $
      Foil.withFresh Foil.emptyScope $ \a ->
        Foil.withFresh (Foil.extendScope a Foil.emptyScope) $ \x ->
          Foil.withFreshIn (Foil.NameRange 1 1) Foil.emptyScope $ \b ->
            let term = LamE x (VarE (Foil.sink (Foil.nameOf a)))
                target = Foil.extendScope b Foil.emptyScope
                transport = Foil.renamingTransport (const (Foil.nameOf b))
            in case Foil.transportPayload target transport term of
              LamE y (VarE v) ->
                (Foil.nameId (Foil.nameOf y), Foil.nameId v) `shouldBe` (2, 1)
              _ -> expectationFailure "expected an abstraction over a variable"

  describe "the traversals that never refresh" $
    it "see the binders without walking the payloads" $
      withChain $ \_ chain _ ->
        map Foil.nameId (Foil.namesOfPattern chain) `shouldBe` binders chain
