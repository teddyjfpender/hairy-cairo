{-# LANGUAGE OverloadedStrings #-}

-- | The representation pass (docs/spec/07-optimiser.repr-addendum.md): whole-program value
-- analysis ("HairyCairo.Opt.Repr.Analysis"), check strengthening
-- ("HairyCairo.Opt.Repr.Strengthen"), then O1-RANGE ("HairyCairo.Opt.Range"), which carries the
-- strengthened ranges in Sierra types and discharges the checks they prove.
--
-- The pass emits an @hc-cert/sierra-repr/v0@ certificate: the analysis' facts on the /source/
-- program (one fact environment per reachable statement, parameter facts per function). It is
-- what @hc-check sierra-repr <source> <optimised> <certificate>@ reads: the checker re-verifies
-- the facts as an inductive invariant of the source, then walks both programs in step and accepts
-- only rewrites whose side conditions the facts prove (certified-or-refuse, L6). Nothing here is
-- trusted.
module HairyCairo.Opt.Repr
  ( ReprResult (..)
  , reprPass
  , reprCertificate
  , factJson
  ) where

import Data.Aeson (Value, object, (.=))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Opt.Range (RangeOutcome (..), rangePass)
import HairyCairo.Opt.Repr.Analysis
import HairyCairo.Opt.Repr.Domain
import HairyCairo.Opt.Repr.Strengthen
import HairyCairo.Sierra.Program

-- | What the pass did.
data ReprResult = ReprResult
  { rrAnalysis :: !Analysis
  , rrStrengthened :: ![Strengthened]
  , rrRanges :: ![RangeOutcome]
  }

-- | Analysis, strengthening, O1-RANGE.
reprPass :: Program -> Either String (Program, ReprResult)
reprPass p0 = do
  a <- analyse p0
  (p1, sites) <- strengthen p0 a
  (p2, ranges) <- rangePass p1
  pure (p2, ReprResult a sites ranges)

-- | A fact as JSON: @{"lo", "hi", "mod", "res"}@ (@mod@ 0: the constant @res@).
factJson :: Fact -> Value
factJson f = object ["lo" .= fLo f, "hi" .= fHi f, "mod" .= fMod f, "res" .= fRes f]

-- | The @hc-cert/sierra-repr/v0@ certificate for a source program and its optimised form.
reprCertificate :: FilePath -> FilePath -> ReprResult -> Value
reprCertificate src out r =
  let a = rrAnalysis r
      maybeFact = maybe (object []) factJson
   in object
        [ "format" .= ("hc-cert/sierra-repr/v0" :: String)
        , "inputs" .= object ["source" .= src, "optimised" .= out]
        , "checker" .= ("hc-check sierra-repr <source> <optimised> <certificate>" :: String)
        , "entries" .= [n | FunctionId n <- Set.toList (anEntries a)]
        , "params"
            .= [ object ["function" .= n, "facts" .= map maybeFact ps]
               | (FunctionId n, ps) <- Map.toList (anParams a)
               ]
        , "facts"
            .= [ object ["statement" .= i, "env" .= [object ["var" .= v, "fact" .= factJson f] | (VarId v, f) <- Map.toList env]]
               | (i, env) <- Map.toList (anEnv a)
               ]
        , "strengthened"
            .= [ object
                   [ "statement" .= stStatement s
                   , "function" .= stFunction s
                   , "cast_from" .= pair (stFrom s)
                   , "cast_to" .= pair (stTarget s)
                   , "strengthened_to" .= pair (stNew s)
                   , "fact" .= factJson (stFact s)
                   ]
               | s <- rrStrengthened r
               ]
        , "range_rewrites" .= sum [length (roObligations o) | o <- rrRanges r]
        , "analysis_rounds" .= anRounds a
        ]
  where
    pair (x, y) = [x, y]
