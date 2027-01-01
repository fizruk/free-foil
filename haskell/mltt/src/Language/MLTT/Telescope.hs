{-# LANGUAGE DataKinds           #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE GADTs               #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
-- | Closing a declaration over its module parameters. For example, in
-- @(A : 𝕌) (unit : A) (mul : A → A → A)@, the definition
-- @square : A → A := λ x ⇒ mul x x@ needs @A@ and @mul@.
-- 'discharge' abstracts both its type and its value over these two
-- parameters in telescope order. 'checkDischarge' compares this list
-- with an optional @over@ clause.
module Language.MLTT.Telescope (
  module Control.Monad.Foil.Telescope,
  ParamTelescope,
  Discharged (..),
  discharge,
  checkDischarge,
) where

import qualified Control.Monad.Foil           as Foil
import           Control.Monad.Foil.Restriction (restrictToAll, supportOf)
import           Control.Monad.Foil.Telescope
import           Data.List                    (intercalate, sort)
import           Data.Maybe                   (fromMaybe)
import           Language.MLTT.Impl.Generated
import           Language.MLTT.Resolve        (prettyVarIdent)
import qualified Language.MLTT.Syntax.Abs     as Raw

-- | A module\'s parameters: the labels are spellings, the payloads are types.
type ParamTelescope a = Telescope Raw.VarIdent (Term' a)

-- | A declaration after being closed over the module's parameters.
data Discharged a n = Discharged
  { dischargedType  :: Term' a n
    -- ^ The type, wrapped in a @Π@ for each parameter kept.
  , dischargedValue :: Term' a n
    -- ^ The value, wrapped in a @λ@ for each parameter kept.
  , dischargedOver  :: [Raw.VarIdent]
    -- ^ Which parameters those were, outermost first.
  }

-- | Close a checked declaration over a given set of the module's parameters.
--
-- The type and the value are closed over together, over the same parameters,
-- since @f : T@ and @f := v@ have to stay a matching pair: if only the value
-- mentions a parameter, the type still gains a (non-dependent) @Π@ for it.
--
-- Given 'Nothing', the set is the computed one and the result is a 'Right'.
-- Given a /declared/ set, 'Left' lists the missing parameters in telescope
-- order. This includes dependencies of parameters kept explicitly. For
-- example, keeping @x@ from @(A : 𝕌) (x : A)@ requires @A@ even when the
-- declaration itself is closed.
discharge
  :: forall a n l. (Foil.Distinct n, Foil.Distinct l)
  => a                        -- ^ The position to put on the abstractions introduced.
  -> Foil.Scope n             -- ^ The module's scope, which the result lives in.
  -> Foil.FreshPattern (ParamTelescope a) n l
  -> Maybe (Foil.NameSet l)   -- ^ A declared set of parameters, if there is one.
  -> Term' a l                -- ^ The declaration's type, checked with parameters in scope.
  -> Term' a l                -- ^ Its value, likewise.
  -> Either [Raw.VarIdent] (Discharged a n)
discharge loc scope fresh declared ty value
  | Just keep <- declared, omitted@(_ : _) <- missing keep = Left omitted
  | otherwise =
      case withThinned scope fresh (fromMaybe needed declared) build of
        Left (MissingDependencies _ xs) -> Left (labels xs)
        Right result -> either (Left . labels) Right result
  where
    roots = supportOf ty <> supportOf value <> fromMaybe Foil.emptyNameSet declared
    needed = selected (closeSelection fresh roots)

    params = telescopeParams (Foil.patternOf fresh)
    labels xs = [paramLabel p | p <- params, Foil.nameSetMember (paramName p) xs]
    missing keep =
      [ paramLabel p
      | p <- params
      , Foil.nameSetMember (paramName p) needed
      , not (Foil.nameSetMember (paramName p) keep)
      ]

    build :: Foil.DExt m l => Foil.FreshPattern (ParamTelescope a) n m
          -> Foil.Scope m -> Either (Foil.NameSet l) (Discharged a n)
    build kept smaller =
      abstract (Foil.patternOf kept) <$> restrictToAll smaller ty <*> restrictToAll smaller value

    -- Each parameter type already belongs to the prefix before its binder.
    abstract :: ParamTelescope a i m -> Term' a m -> Term' a m -> Discharged a i
    abstract TelescopeEmpty t v = Discharged t v []
    abstract (TelescopeCons name domain binder rest) t v =
      let Discharged t' v' names = abstract rest t v
          pat = PatternVar loc binder
      in Discharged (Pi loc domain pat t') (Lam loc pat v') (name : names)

-- | Check a declared @over@ clause against the parameters actually kept.
--
-- The clause is optional, and it never changes what is defined: the computed
-- list is authoritative either way, so an accepted clause is one that agrees
-- with it. Both directions are reported, since listing a parameter that is not
-- used is as much a mistake in the documentation as omitting one that is.
--
-- It is spelled @over@ rather than @uses@ because rzk has a @uses@ clause that
-- is a different thing: mandatory, and listing the implicit assumptions of a
-- definition rather than the parameters of its module.
checkDischarge :: Raw.Discharge -> [Raw.VarIdent] -> Either String ()
checkDischarge (Raw.NoDischarge _loc) _ = Right ()
checkDischarge (Raw.DischargeOver _loc declared) over
  | sort declared == sort over = Right ()
  | otherwise = Left $ unlines
      [ "declared: over (" <> render declared <> ")"
      , "  actual: over (" <> render over <> ")" ]
  where
    -- The clause may be written in any order; the report gives telescope order.
    render = intercalate ", " . map prettyVarIdent
