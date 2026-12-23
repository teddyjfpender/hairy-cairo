{-# LANGUAGE OverloadedStrings #-}

-- | The off-chain rules on Sierra as one pure function: ranges, the value analysis and loops, with
-- the refusals that apply to all of them and an UNCHECKED @hc-cert/sierra-opt/v0@ certificate.
module HairyCairo.Opt.Source
  ( Options (..)
  , Gas (..)
  , Outcome (..)
  , candidate
  , optimise
  ) where

import Data.Aeson (Value, object, (.=))
import Data.Either (rights)
import qualified Data.Map.Strict as Map
import HairyCairo.Compile (compileProgramWithGas, renderCompileError)
import HairyCairo.Opt.Certificate
import HairyCairo.Opt.Loop
import HairyCairo.Opt.Range (RangeOutcome (..), rangePass)
import HairyCairo.Opt.Repr (ReprResult (..), reprPass)
import HairyCairo.Opt.Repr.Analysis (Analysis (..))
import HairyCairo.Sierra.Program

-- | What the caller says about gas.
data Gas
  = -- | nothing: a metered program is refused
    Refuse
  | -- | the program is unmetered, even with implicit @GasBuiltin@ parameters
    Unmeasured
  | -- | metered, and a budget that is large enough may be assumed
    Spend
  deriving stock (Eq, Show)

-- | The passes to run: ranges first, so that the facts see the original loops, then loops.
data Options = Options
  { optLoop :: !(Maybe (String -> Maybe EntryMode))
  -- ^ how to enter the loop of each named function, or nothing to leave it alone
  , optRange :: !Bool
  , optRepr :: !Bool
  -- ^ the value analysis, which includes the range rule
  , optGas :: !Gas
  }

-- | A rewritten program with what the rules say about it.
data Outcome = Outcome
  { oProgram :: !Program
  , oCertificate :: !Certificate
  , oReport :: !Value
  , oLoops :: ![LoopOutcome]
  , oRepr :: !(Maybe (Program, ReprResult))
  , oLowers :: Either String ()
  -- ^ whether the compiler still takes the program
  }

declaresGeneric :: Program -> String -> Bool
declaresGeneric p g = any ((== g) . longGeneric . ldLong) (progLibfuncs p) || any ((== g) . longGeneric . tdLong) (progTypes p)

-- | A program that still lowers, or the rules decline.
optimise :: Options -> Program -> Either String Outcome
optimise opts p = do
  made <- candidate opts p
  made <$ oLowers made

-- | A program that may not lower. Each rewrite is fine by itself, but one with an unknown change of
-- AP can spoil its callers.
candidate :: Options -> Program -> Either String Outcome
candidate opts p0 = do
  -- Syscalls and dictionary operations can thread a GasBuiltin even
  -- when compiled without automatic withdrawals. A declaration alone
  -- cannot distinguish those two lowering modes. Remain conservative
  -- unless the caller selected the unmetered mode explicitly.
  let unmeasured = optGas opts == Unmeasured
      gasOps = filter (declaresGeneric p0) ["withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_builtin_costs"]
      metered = not unmeasured && (declaresGeneric p0 "GasBuiltin" || not (null gasOps))
  case filter (declaresGeneric p0) refusedGasObservers of
    o : _ -> Left ("refused: the program observes gas (" <> o <> "), ADR 0009 decision 8")
    [] -> pure ()
  case gasOps of
    g : _ | unmeasured -> Left ("refused: --no-gas with gas operation " <> g)
    _ -> pure ()
  if metered && optGas opts == Refuse
    then Left "refused: the program is gas-metered; pass --allow-metered to accept the gas relation recorded in the certificate"
    else pure ()
  (p1, ranges, repr) <-
    if optRepr opts
      then (\(p, r) -> (p, rrRanges r, Just (p, r))) <$> reprPass p0
      else (\(p, r) -> (p, r, Nothing)) <$> (if optRange opts then rangePass p0 else pure (p0, []))
  (p2, loops) <- maybe (pure (p1, [])) (`loopPass` p1) (optLoop opts)
  let lowers = either (Left . ("local lowering rejected the candidate: " <>) . renderCompileError) (const (Right ())) (compileProgramWithGas metered p2)
      applied = rights (map loApplied loops)
      stores = sum [loEntryStores o | o <- loops, Right _ <- [loApplied o]]
      peeled = and [m == Just EntryPeel | Just pick <- [optLoop opts], o <- loops, m <- [pick (loFunction o)]]
      gas
        | not metered = Unmetered
        | peeled || null applied = GasMonotone
        | otherwise = GasExcess stores
      cert =
        Certificate
          { certSource = "source"
          , certOptimised = "program"
          , certGas = gas
          , certAssumptions =
              [ "Sierra semantics of function_call/return and every rewritten libfunc under the selected Cairo version"
              , "the selected Sierra-to-CASM compiler rechecks references, types and ap changes at every merge"
              ]
                <> [ "no gas observer anywhere in the transaction and sufficient gas (ADR 0009 decision 8); gas-monotone and gas-excess are not observation-equivalent, and under gas-excess a budget the source fits in may run out"
                   | metered
                   ]
          , certObligations = concatMap roObligations ranges <> applied
          }
      report =
        object
          [ "gas_relation" .= gasRelationName gas
          , "loops"
              .= [ object
                     [ "function" .= loFunction o
                     , "applied" .= either (const False) (const True) (loApplied o)
                     , "reason" .= either id (const "applied") (loApplied o)
                     ]
                 | o <- loops
                 ]
          , "ranges"
              .= [ object ["function" .= roFunction r, "rewrites" .= length (roObligations r), "notes" .= roNotes r]
                 | r <- ranges
                 ]
          , "repr"
              .= fmap
                ( \(_, r) ->
                    object
                      [ "strengthened" .= length (rrStrengthened r)
                      , "fact_statements" .= length (Map.toList (anEnv (rrAnalysis r)))
                      , "analysis_rounds" .= anRounds (rrAnalysis r)
                      ]
                )
                repr
          , "obligations" .= length (certObligations cert)
          , "certificate_status" .= ("UNCHECKED" :: String)
          ]
  pure (Outcome p2 cert report loops repr (if p2 == p0 then Right () else lowers))
