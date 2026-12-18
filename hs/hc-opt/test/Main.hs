module Main (main) where

import qualified Data.Map.Strict as Map
import HairyCairo.Core.Resources (ResourceReport (..), emptyReport)
import Data.List (nub)
import HairyCairo.Opt.Cost
import HairyCairo.Opt.Loop (sequentialise)
import HairyCairo.Sierra.Program (TypeId (..), VarId (..))
import TestKit (Test, runTests, test, unit)
import CasmVm (Outcome (..), runMain)
import Fuzz (fuzzTests)
import O2Check (o1CheckTests, o2CheckTests)
import Gate (gateTests)
import Data.Aeson (eitherDecodeStrict')
import qualified Data.ByteString as BS
import HairyCairo.Opt.O2.Casm (CasmDoc, decodeDoc)
import HairyCairo.Opt.O2.Loop (LoopReport (..), defaultO2Options, o2Program)

table :: CostTable
table = CostTable (Weight 3 False) (Weight 1 False) (Map.fromList [("range_check", Weight 2 True)])

main :: IO ()
main = do
  o2 <- concat <$> mapM o2Tests fixtures
  o2r <- concat <$> mapM o2Regression regressions
  o2c <- o2CheckTests
  o1c <- o1CheckTests
  fz <- fuzzTests
  gt <- gateTests
  runTests $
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
      <> o2
      <> o2r
      <> o2c
      <> o1c
      <> fz
      <> gt

-- | Upstream's CASM for O1's Sierra of five bench/o1 workloads (o2-run casm), the name of
-- @main@, whether @main@ takes a range-check pointer first, and the trip counts to try.
fixtures :: [(String, String, Bool, Int)]
fixtures =
  [ ("felt_loop", "felt_loop::felt_loop::main", False, 80)
  , ("fib", "fib::fib::main", True, 80)
  , ("recurrence", "recurrence::recurrence::main", True, 80)
  , ("u128_checked", "u128_checked::u128_checked::main", True, 40)
  , ("div12289", "div12289::div12289::main", True, 300)
  ]

-- | O2 must rewrite the loop, keep every result of the CASM interpreter, and save steps.
o2Tests :: (String, String, Bool, Int) -> IO [Test]
o2Tests (w, mainName, rc, maxN) = do
  bytes <- BS.readFile ("test/fixtures/" <> w <> ".o1.casm.json")
  let old = either error id (eitherDecodeStrict' bytes >>= decodeDoc) :: CasmDoc
      (new, loops) = either error id (o2Program defaultO2Options old)
      args n = [2 ^ (120 :: Int) | rc] <> [toInteger n]
      out d n = runMain d mainName (args n)
  pure
    [ unit ("o2 rewrites the loop of " <> w) (any (either (const False) (const True) . lrApplied) loops)
    , test ("o2 " <> w <> " returns what upstream's CASM returns") $ \x ->
        let n = abs x `mod` (maxN + 1) :: Int
         in fmap oReturn (out new n) == fmap oReturn (out old n) && either (const False) (const True) (out old n)
    , unit ("o2 " <> w <> " saves steps at n = 40") $
        case (out old (40 :: Int), out new (40 :: Int)) of
          (Right a, Right b) -> oSteps b < oSteps a
          _ -> False
    ]

-- | Review 3 (conformance/forgeries/review3/o2): loops whose body reads the accumulator the
-- affine add just wrote (@x = x * 3 + i; y = y + x@ and @y = y * x@). OBL-O2-AFFINE carried
-- @w = x + c@ in that cell, so the reader saw @x + c@. O2 may rewrite these loops or not, but
-- must return what upstream's CASM returns for every trip count.
regressions :: [(String, String)]
regressions =
  [ ("two_acc", "two_acc::two_acc::main")
  , ("acc_mul2", "acc_mul2::acc_mul2::main")
  ]

o2Regression :: (String, String) -> IO [Test]
o2Regression (w, mainName) = do
  bytes <- BS.readFile ("test/fixtures/" <> w <> ".o1.casm.json")
  let old = either error id (eitherDecodeStrict' bytes >>= decodeDoc) :: CasmDoc
      (new, _) = either error id (o2Program defaultO2Options old)
      out d n = fmap oReturn (runMain d mainName [toInteger n])
  pure
    [ unit ("o2 " <> w <> " returns what upstream's CASM returns for n = 0..40") $
        and [out new n == out old n && either (const False) (const True) (out old n) | n <- [0 .. 40 :: Int]]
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
