{-# LANGUAGE MonoLocalBinds #-}
{-# LANGUAGE RankNTypes     #-}

-- | Check source modules independently against one immutable environment.
-- Open the base once before starting workers. A worker receives the base,
-- its stripe index and the resolved source module. Only successful checks
-- produce units that can be linked.
module Language.MLTT.Link (
  Base, Unit, LinkError (..),
  withBase, checkUnit, linkUnits, unitResults, withUnit,
) where

import qualified Control.Monad.Foil          as Foil
import qualified Control.Monad.Foil.Blocks   as Blocks
import qualified Control.Monad.Foil.Link     as Link
import           Control.Monad.Foil.Registry (StripeError, StripeIndex,
                                               checkedStripeBelowZero)
import           Data.Map                    (Map)
import qualified Data.Map                    as Map

import           Language.MLTT.Impl
import qualified Language.MLTT.Syntax.Abs    as Raw
import           Language.MLTT.Typecheck     (ctxScope)

-- | Admission checks the imports and stripe. Linking also checks that
-- the branches introduce distinct modules in disjoint stripes.
data LinkError
  = DuplicateModule Raw.VarIdent
  | MissingImport Raw.VarIdent
  | InvalidStripe StripeError
  | OccupiedStripe Blocks.ReservationError
  | CheckFailed [CommandResult]
  | OverlappingStripes
  deriving (Eq, Show)

type Result = Either LinkError
type Results = Map Raw.VarIdent [CommandResult]
data Payload n = Payload Results (Env n)

-- | One opening of the environment at scope @c@. Pass the same value
-- to every worker in the wave identified by @w@.
newtype Base w c = Base (Link.Base w c (StripeIndex, Raw.Module) Result Payload)

-- | One or more successfully checked modules from opening @w@. Only
-- 'checkUnit' and 'linkUnits' can construct a unit.
newtype Unit w c = Unit (Link.Unit w c Result Payload)

-- | Start a wave over the modules already present in the environment.
withBase :: Foil.Distinct c => Env c -> (forall w. Base w c -> r) -> r
withBase env k = Link.withBase build rules (\base -> k (Base base))
  where
    build (index, m)
      | Map.member name (envModules env) = Left (DuplicateModule name)
      | x : _ <- [i | Raw.AnImport _ i <- moduleImports m, Map.notMember i (envModules env)] =
          Left (MissingImport x)
      | otherwise = do
          range <- either (Left . InvalidStripe) Right (checkedStripeBelowZero stripeSize index)
          let scope = ctxScope (envCtx env)
          case Blocks.reserveRanges scope Blocks.emptyReservations [range] of
            Left err -> Left (OccupiedStripe err)
            Right _ -> withCheckedModule (checkModule range env m) $ \ext checked results ->
              if succeeded results
              then Right (Link.Extension ext (ctxScope (envCtx checked))
                            (Payload (Map.singleton name results) checked))
              else Left (CheckFailed results)
      where
        name = moduleName m

    rules = Link.Merge (Left OverlappingStripes) $ \union scope (Payload xs a) (Payload ys b) ->
      case Map.lookupMin (Map.intersection xs ys) of
        Just (name, _) -> Left (DuplicateModule name)
        Nothing -> Right (Payload (Map.union xs ys) (mergeEnvs union scope a b))

-- | Check a resolved source module in a stripe clear of the base.
checkUnit :: Base w c -> StripeIndex -> Raw.Module -> Either LinkError (Unit w c)
checkUnit (Base base) index m = Unit <$> Link.admit base (index, m)

-- | Link siblings with disjoint module names and reservations.
linkUnits :: Unit w c -> Unit w c -> Either LinkError (Unit w c)
linkUnits (Unit a) (Unit b) = Unit <$> Link.link a b

-- | Results for the modules added by this unit, indexed by module name.
unitResults :: Unit w c -> Map Raw.VarIdent [CommandResult]
unitResults (Unit unit) = Link.withUnit unit $ \_ _ (Payload results _) -> results

-- | Use the resulting environment, e.g. as the base of another wave.
withUnit :: Unit w c -> (forall n. Foil.DExt c n => Env n -> r) -> r
withUnit (Unit unit) k = Link.withUnit unit $ \_ _ (Payload _ env) -> k env
