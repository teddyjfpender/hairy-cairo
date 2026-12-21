-- Timed replay of the complete compiler bytecode, with a fresh VM per window.
module Main where

import qualified Cairo.Field.Felt as F
import qualified Cairo.VM.Interpreter as VM
import qualified Cairo.VM.Machine as M
import qualified Cairo.VM.Memory as R
import Cairo.VM.Value
import Control.Monad (replicateM_, unless, when)
import Data.Primitive.SmallArray (smallArrayFromList)
import GHC.Clock (getMonotonicTime)
import System.Mem (performGC)

main :: IO ()
main = do
  [steps, n, batches] <- map read . words <$> getLine
  code <- map (Scalar . F.fromInteger' . read) . words <$> getLine
  windows <- map (map (F.fromInteger' . read) . words) . lines <$> getContents
  let exit = Relocatable 0 (length code)
      hints = smallArrayFromList (replicate (length code) [])
      run window = do
        let (input, expected) = splitAt (2*n) window
            frame = map Scalar input ++ [Pointer (Relocatable 1 0), Pointer exit]
        mem <- R.new
        p <- R.addSegment mem
        e <- R.addSegment mem
        _ <- R.insertMany mem p code
        _ <- R.insertMany mem e frame
        m <- M.new mem Nothing [] hints
        M.setPc m (Relocatable 0 0)
        M.setAp m (length frame)
        M.setFp m (length frame)
        VM.runSteps m steps
        pc <- M.getPc m
        a <- M.getAp m
        values <- mapM (R.getFelt mem . Relocatable 1) [a-n-2 .. a-1]
        unless (pc == exit && values == expected) (fail "incorrect return")
      sweep = mapM_ run windows
  unless (batches > 0 && not (null windows)) (fail "empty benchmark")
  when (batches > 1) sweep
  performGC
  t <- getMonotonicTime
  replicateM_ batches sweep
  end <- getMonotonicTime
  print ((end-t)*1000)
