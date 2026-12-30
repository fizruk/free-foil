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

-- | Thread the map and scope through the binding fields of one constructor.
-- A name binder is itself a pattern. Other fields, such as labels, stay put.
--
-- @since 0.7.0
mappedPatternClause :: Name -> [Bool] -> Q Clause
mappedPatternClause con binding = do
  args <- mapM newName ["_refresh", "_extend", "_sinkMap", "_field"]
  scope <- newName "scope"
  env <- newName "env"
  cont <- newName "cont"
  xs <- mapM (\i -> newName ("x" ++ show i)) [1 .. length binding]
  let go s m acc [] = pure (foldl AppE (VarE cont) [VarE m, acc, VarE s])
      go s m acc ((False, x) : rest) = go s m (AppE acc (VarE x)) rest
      go s m acc ((True, x) : rest) = do
        s' <- newName "scope'"
        m' <- newName "env'"
        x' <- newName (nameBase x ++ "'")
        body <- go s' m' (AppE acc (VarE x')) rest
        let call = foldl AppE (VarE 'Foil.withMappedPattern)
                     (map VarE args ++ [VarE s, VarE m, namesOnly x])
        pure (AppE call (LamE [VarP m', VarP x', VarP s'] body))
  body <- go scope env (ConE con) (zip binding xs)
  pure (Clause (map VarP args ++ [VarP scope, VarP env, ConP con [] (map VarP xs), VarP cont])
               (NormalB body) [])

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
