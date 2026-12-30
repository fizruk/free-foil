{-# LANGUAGE DataKinds         #-}
{-# LANGUAGE GADTs             #-}
{-# LANGUAGE KindSignatures    #-}
{-# LANGUAGE RankNTypes        #-}
{-# LANGUAGE TemplateHaskell   #-}
{-# LANGUAGE TypeFamilies      #-}

-- | What the default 'Foil.unifyPatterns' ('Foil.gunifyPatterns') tells
-- apart, and what 'Foil.unsafeUnifyPatternBinders' ignores when used on its
-- own.
module Control.Monad.Foil.UnifiablePatternSpec (spec) where

import           Test.Hspec

import qualified Control.Monad.Foil          as Foil
import           Generics.Kind.TH            (deriveGenericK)

-- | A pattern type with just enough structure to observe the default:
-- two constructors binding one name each, a nesting constructor, and a
-- constructor carrying a non-binding field.
data DemoPattern (n :: Foil.S) (l :: Foil.S) where
  DemoVar   :: Foil.NameBinder n l -> DemoPattern n l
  DemoBox   :: Foil.NameBinder n l -> DemoPattern n l
  DemoPair  :: DemoPattern n i -> DemoPattern i l -> DemoPattern n l
  DemoLabel :: String -> Foil.NameBinder n l -> DemoPattern n l

-- The configuration every client uses: derive the generic representation, then
-- take all four instances from their defaults.
deriveGenericK ''DemoPattern
instance Foil.SinkableK DemoPattern
instance Foil.HasNameBinders DemoPattern
instance Foil.CoSinkable DemoPattern where
  type Payload DemoPattern = Foil.NoPayload
instance Foil.UnifiablePattern DemoPattern

-- | The same pattern type, with 'Foil.unsafeUnifyPatternBinders' used on
-- its own, to show what it ignores when its precondition is not checked.
data BinderPattern (n :: Foil.S) (l :: Foil.S) where
  BinderVar   :: Foil.NameBinder n l -> BinderPattern n l
  BinderBox   :: Foil.NameBinder n l -> BinderPattern n l
  BinderPair  :: BinderPattern n i -> BinderPattern i l -> BinderPattern n l
  BinderLabel :: String -> Foil.NameBinder n l -> BinderPattern n l

deriveGenericK ''BinderPattern
instance Foil.SinkableK BinderPattern
instance Foil.HasNameBinders BinderPattern
instance Foil.CoSinkable BinderPattern where
  type Payload BinderPattern = Foil.NoPayload
instance Foil.UnifiablePattern BinderPattern where
  unifyPatterns = Foil.unsafeUnifyPatternBinders

-- | Do the two patterns unify, with or without a renaming?
unifies
  :: Foil.UnifiablePattern pattern
  => pattern n l -> pattern n r -> Bool
unifies l r =
  case Foil.unifyPatterns l r of
    Foil.NotUnifiable -> False
    _                 -> True

-- | Do the binders already agree?
unifiesWithoutRenaming
  :: Foil.UnifiablePattern pattern
  => pattern n l -> pattern n r -> Bool
unifiesWithoutRenaming l r =
  case Foil.unifyPatterns l r of
    Foil.SameNameBinders{} -> True
    _                      -> False

-- | Run a continuation with three binders nested in 'Foil.emptyScope'.
withThreeBinders
  :: (forall i1 i2 l.
        Foil.NameBinder Foil.VoidS i1
     -> Foil.NameBinder i1 i2
     -> Foil.NameBinder i2 l
     -> r)
  -> r
withThreeBinders cont =
  Foil.withFresh Foil.emptyScope $ \x ->
    Foil.withFresh (Foil.extendScope x Foil.emptyScope) $ \y ->
      Foil.withFresh (Foil.extendScope y (Foil.extendScope x Foil.emptyScope)) $ \z ->
        cont x y z

-- Neither the prefix nor its extension comes with a distinctness witness.
sameIn :: Foil.Scope n -> DemoPattern n l -> DemoPattern n r -> Bool
sameIn scope p q = case Foil.unifyPatternsIn scope p q of
  Foil.SameNameBinders{} -> True
  _ -> False

spec :: Spec
spec = do
  defaultSpec
  binderSpec

-- | What the default 'Foil.unifyPatterns' tells apart: constructors and their
-- nesting, as well as binders.
defaultSpec :: Spec
defaultSpec = describe "the default unifyPatterns" $ do
  it "compares a suffix in the scope of the first binder" $
    withThreeBinders $ \x y _ -> do
      let scope = Foil.extendScope x Foil.emptyScope
      unifiesWithoutRenaming (DemoVar y) (DemoVar y) `shouldBe` True
      sameIn scope (DemoVar y) (DemoVar y) `shouldBe` True
      sameIn scope (DemoVar y) (DemoBox y) `shouldBe` False

  it "tells apart different constructors with equal binders" $
    Foil.withFresh Foil.emptyScope (\x ->
      unifies (DemoVar x) (DemoBox x))
      `shouldBe` False

  it "tells apart different constructors under a common one" $
    withThreeBinders (\x y _z ->
      unifies
        (DemoPair (DemoVar x) (DemoVar y))
        (DemoPair (DemoBox x) (DemoVar y)))
      `shouldBe` False

  it "tells apart (x, (y, z)) and ((x, y), z)" $
    withThreeBinders (\x y z ->
      unifies
        (DemoPair (DemoVar x) (DemoPair (DemoVar y) (DemoVar z)))
        (DemoPair (DemoPair (DemoVar x) (DemoVar y)) (DemoVar z)))
      `shouldBe` False

  it "tells apart patterns binding different numbers of names" $
    withThreeBinders (\x y _z ->
      unifies
        (DemoVar x)
        (DemoPair (DemoVar x) (DemoVar y)))
      `shouldBe` False

  it "ignores non-binding fields, whatever their values" $
    Foil.withFresh Foil.emptyScope (\x ->
      unifiesWithoutRenaming (DemoLabel "left" x) (DemoLabel "right" x))
      `shouldBe` True

  it "pairs the binders of two patterns of one shape in order" $
    -- For (x0, x1) against (x1, x0), the right binders are renamed to the
    -- left ones by position, so x1 goes to x0 and x0 to x1.
    withThreeBinders (\x y _z ->
      Foil.withRefreshed Foil.emptyScope (Foil.nameOf y) (\x' ->
        Foil.withRefreshed (Foil.extendScope x' Foil.emptyScope) (Foil.nameOf x) (\y' ->
          case Foil.unifyPatterns
                 (DemoPair (DemoVar x) (DemoVar y))
                 (DemoPair (DemoVar x') (DemoVar y')) of
            Foil.RenameRightNameBinder _ rename ->
              map (Foil.nameId . Foil.fromNameBinderRenaming rename)
                  [Foil.sink (Foil.nameOf x'), Foil.nameOf y']
            _ -> [])))
      `shouldBe` [0, 1]

-- | What 'Foil.unsafeUnifyPatternBinders' does not tell apart.
binderSpec :: Spec
binderSpec = describe "unsafeUnifyPatternBinders" $ do
  it "ignores the constructor, so different constructors with equal binders unify" $
    -- For a pattern type whose constructors mean different things (the
    -- branches of a @match@, say), this calls two of them equal.
    Foil.withFresh Foil.emptyScope (\x ->
      unifiesWithoutRenaming (BinderVar x) (BinderBox x))
      `shouldBe` True

  it "ignores non-binding fields, whatever their values" $
    Foil.withFresh Foil.emptyScope (\x ->
      unifiesWithoutRenaming (BinderLabel "left" x) (BinderLabel "right" x))
      `shouldBe` True

  it "ignores nesting, so (x, (y, z)) unifies with ((x, y), z)" $
    -- Both flatten to the same three binders in the same order.
    withThreeBinders (\x y z ->
      unifiesWithoutRenaming
        (BinderPair (BinderVar x) (BinderPair (BinderVar y) (BinderVar z)))
        (BinderPair (BinderPair (BinderVar x) (BinderVar y)) (BinderVar z)))
      `shouldBe` True

  it "still tells apart patterns binding different numbers of names" $
    -- The binders themselves are compared. This is a regression test for a
    -- missing case of the 'NameBinderList' instance.
    withThreeBinders (\x y _z ->
      unifiesWithoutRenaming
        (BinderVar x)
        (BinderPair (BinderVar x) (BinderVar y)))
      `shouldBe` False
