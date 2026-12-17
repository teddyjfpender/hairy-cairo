module Main (main) where

import qualified Data.Map.Strict as Map
import HairyCairo.Core.Resources (ResourceReport (..), emptyReport)
import HairyCairo.Opt.Cost
import TestKit (runTests, test, unit)

table :: CostTable
table = CostTable (Weight 3 False) (Weight 1 False) (Map.fromList [("range_check", Weight 2 True)])

main :: IO ()
main =
  runTests
    [ unit "empty run costs nothing" (cells (estimate table emptyReport) == 0)
    , unit "uncalibrated weights are reported" (not (allCalibrated (estimate table emptyReport)))
    , unit "unknown builtins are listed, not guessed" $
        unknownBuiltins (estimate table emptyReport {builtins = Map.fromList [("poseidon", 1)]}) == ["poseidon"]
    , test "estimate is monotone in steps" $ \(a, b) ->
        let r n = emptyReport {steps = abs n}
         in (abs a <= abs b) == (cells (estimate table (r a)) <= cells (estimate table (r b)))
    ]
