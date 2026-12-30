{-# LANGUAGE GADTs                 #-}
{-# LANGUAGE LambdaCase            #-}
{-# LANGUAGE PatternSynonyms       #-}
{-# LANGUAGE TemplateHaskellQuotes #-}
{-# LANGUAGE TypeOperators         #-}
{-# LANGUAGE ViewPatterns          #-}
module Control.Monad.Foil.TH.Util where

import qualified Control.Monad.Foil as Foil
import Data.Type.Equality ((:~:)(Refl))
import Language.Haskell.TH

-- The generated traversal only visits binders. Check the same condition
-- on each nested pattern, where GHC knows its full type.
noPayloadEquation :: Type -> Dec
noPayloadEquation pat =
  TySynInstD (TySynEqn Nothing (AppT (ConT ''Foil.Payload) pat) (ConT ''Foil.NoPayload))

namesOnly :: Name -> Exp
namesOnly x = VarE 'checkPayload `AppE` ConE 'Refl `AppE` VarE x

checkPayload :: (Foil.Payload p :~: Foil.NoPayload) -> p n l -> p n l
checkPayload Refl x = x
{-# INLINE checkPayload #-}

peelConT :: Type -> Maybe (Name, [Type])
peelConT (ConT name) = Just (name, [])
peelConT (AppT f x) =
  case peelConT f of
    Just (g, xs) -> Just (g, xs ++ [x])
    Nothing -> Nothing
peelConT _ = Nothing

unpeelConT :: Name -> [Type] -> Type
unpeelConT = foldl AppT . ConT

pattern PeelConT :: Name -> [Type] -> Type
pattern PeelConT name types <- (peelConT -> Just (name, types)) where
  PeelConT name types = unpeelConT name types

tvarName :: TyVarBndr a -> Name
tvarName = \case
  PlainTV name _ -> name
  KindedTV name _ _ -> name

removeName :: VarBangType -> BangType
removeName (_name, bang_, type_) = (bang_, type_)
