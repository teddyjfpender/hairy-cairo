-- | The cost model the optimiser minimises (spec: @spec/HairyCairoSpec/Cost/Model.lean@).
-- Costs are estimated trace cells from measured resources and a versioned cost table; never
-- instruction or node counts with hand-picked weights.
module HairyCairo.Opt.Cost
  ( Weight (..)
  , CostTable (..)
  , Estimate (..)
  , estimate
  ) where

import qualified Data.Map.Strict as Map
import HairyCairo.Core.Resources (ResourceReport (..))

-- | Cells per unit of a resource and whether that number was calibrated.
data Weight = Weight
  { cellsPerUnit :: !Integer
  , calibrated :: !Bool
  }
  deriving stock (Eq, Show)

-- | A versioned cost table (@bench/cost-tables/*.json@).
data CostTable = CostTable
  { stepWeight :: !Weight
  , holeWeight :: !Weight
  , builtinWeights :: !(Map.Map String Weight)
  }
  deriving stock (Eq, Show)

-- | An estimate with its honesty flags.
data Estimate = Estimate
  { cells :: !Integer
  , allCalibrated :: !Bool
  , unknownBuiltins :: ![String]
  }
  deriving stock (Eq, Show)

-- | Estimated trace cells of a run. Builtins missing from the table are listed, not guessed.
estimate :: CostTable -> ResourceReport -> Estimate
estimate table report =
  Estimate
    { cells = steps report * cellsPerUnit (stepWeight table) + memoryHoles report * cellsPerUnit (holeWeight table) + builtinCells
    , allCalibrated = calibrated (stepWeight table) && calibrated (holeWeight table) && all calibrated used && null unknown
    , unknownBuiltins = unknown
    }
  where
    known = Map.intersectionWith (,) (builtins report) (builtinWeights table)
    used = map snd (Map.elems known)
    builtinCells = sum [n * cellsPerUnit w | (n, w) <- Map.elems known]
    unknown = Map.keys (Map.difference (builtins report) (builtinWeights table))
