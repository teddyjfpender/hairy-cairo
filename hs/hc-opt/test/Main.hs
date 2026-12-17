module Main (main) where

import qualified Data.Map.Strict as Map
import HairyCairo.Core.Resources (ResourceReport (..), emptyReport)
import Data.List (nub)
import HairyCairo.Opt.Cost
import HairyCairo.Opt.Loop (sequentialise)
import HairyCairo.Sierra.Program (TypeId (..), VarId (..))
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
    , test "sequentialised moves implement the parallel move" parallelMove
    , unit "a swap goes through one fresh variable" $
        sequentialise 9 [(VarId 1, VarId 2, ty), (VarId 2, VarId 1, ty)]
          == [(VarId 1, VarId 9, ty), (VarId 2, VarId 1, ty), (VarId 9, VarId 2, ty)]
    ]

ty :: TypeId
ty = TypeId 0

-- | Sierra variables are linear, so a tail call's moves have distinct sources and distinct
-- destinations; any permutation (with cycles) or chain must come out right when run in order.
parallelMove :: ([Int], [Int]) -> Bool
parallelMove (xs, ys) =
  let ds = nub (map (`mod` 8) xs)
      ss = take (length ds) (nub (map (`mod` 16) ys) <> [100 ..])
      moves = [(VarId (fromIntegral s), VarId (fromIntegral d), ty) | (s, d) <- zip ss ds, s /= d]
      run env (VarId s, VarId d, _) = Map.insert d (Map.findWithDefault s s env) env
      final = foldl run Map.empty (sequentialise 1000 moves)
   in and [Map.findWithDefault d d final == s | (VarId s, VarId d, _) <- moves]
