-- | Explicit benchmark only. Emit a callable o2-casm/v0 function, never an
-- automatic replacement for a user's program.
module Main (main) where

import Control.Monad (foldM, forM, unless, zipWithM)
import Control.Monad.Trans.State.Strict (State, get, put, runState)
import Data.Aeson (encode)
import qualified Data.ByteString.Lazy.Char8 as BS
import HairyCairo.Opt.O2.Casm
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

-- Negative references number the input frame. Nonnegative references
-- number fresh AP pushes. The largest program pushes 32640 + 128 cells.
type Ref = Int
type Gen = State (Int, [Instr])
type Plan = [Ref] -> [Ref] -> Gen [Ref]

emit :: (Int -> Body) -> Gen Ref
emit f = do
  (i, is) <- get
  put (i + 1, Instr (f i) True [] : is)
  pure i

ref :: Int -> Ref -> Cell
ref i x
  | x < 0 = Cell FP (x - 2)
  | x < i && i - x <= 32768 = Cell AP (x - i)
  | otherwise = error "invalid convolution reference"

binary :: Op -> Ref -> Ref -> Gen Ref
binary op a b = emit $ \i ->
  BAssert (Cell AP 0) (RBin op (ref i a) (DCell (ref i b)))

add, mul, sub :: Ref -> Ref -> Gen Ref
add = binary OAdd
mul = binary OMul
sub a b = emit $ \i ->
  BAssert (ref i a) (RBin OAdd (ref i b) (DCell (Cell AP 0)))

scale :: Integer -> Ref -> Gen Ref
scale 1 x = pure x
scale k x = emit $ \i -> BAssert (Cell AP 0) (RBin OMul (ref i x) (DImm k))

sumOf :: [Ref] -> Gen Ref
sumOf (x : xs) = foldM add x xs
sumOf [] = error "empty convolution coefficient"

direct :: Plan
direct xs ys = forM [0 .. n-1] $ \k ->
  zipWithM mul xs [ys !! ((k-i) `mod` n) | i <- [0 .. n-1]] >>= sumOf
  where n = length xs

-- First multiply in F[X], then reduce by X^n - 1 exactly once.
kar :: Int -> Plan
kar cut xs ys = do
  z <- rec xs ys
  let (a,b) = splitAt (length xs) z
  (++ [last a]) <$> zipWithM add a b
  where
    rec a b
      | n <= cut = forM [0 .. 2*n-2] $ \k ->
          mapM (\i -> mul (a !! i) (b !! (k-i))) [max 0 (k-n+1) .. min k (n-1)] >>= sumOf
      | otherwise = do
          let h = n `div` 2
              (a0,a1) = splitAt h a
              (b0,b1) = splitAt h b
          lo <- rec a0 b0
          hi <- rec a1 b1
          sa <- zipWithM add a0 a1
          sb <- zipWithM add b0 b1
          both <- rec sa sb
          mid <- zipWithM sub both lo >>= \t -> zipWithM sub t hi
          forM [0 .. 2*n-2] $ \k ->
            sumOf [vs !! (k-off) | (off,vs) <- [(0,lo),(h,mid),(n,hi)], k >= off, k-off < length vs]
      where n = length a

power :: Integer -> Integer -> Integer
power _ 0 = 1
power x n = let t = power (x*x `mod` primeP) (n `div` 2)
            in if even n then t else t*x `mod` primeP

ntt :: Integer -> [Ref] -> Gen [Ref]
ntt _ [x] = pure [x]
ntt w xs = do
  let w2 = w*w `mod` primeP
      sel b = [x | (k,x) <- zip [0::Int ..] xs, even k == b]
  a <- ntt w2 (sel True)
  b <- ntt w2 (sel False)
  t <- zipWithM scale (iterate (\z -> z*w `mod` primeP) 1) b
  (++) <$> zipWithM add a t <*> zipWithM sub a t

fourier :: Plan
fourier xs ys = do
  let n = toInteger (length xs)
      root = power 3 ((primeP-1) `div` n)
      inv = power root (primeP-2)
      norm = power n (primeP-2)
  unless (power root n == 1 && power root (n `div` 2) == primeP-1
          && inv*root `mod` primeP == 1 && norm*n `mod` primeP == 1) (error "bad NTT domain")
  a <- ntt root xs
  b <- ntt root ys
  z <- zipWithM mul a b
  t <- ntt inv z
  mapM (scale norm) t

generate :: Int -> Plan -> CasmDoc
generate n plan = CasmDoc [Func "program::program::main" 0 (2*n) n (Just 0)]
                          (reverse code ++ [Instr BRet False []])
  where
    body = do
      outputs <- plan [-2*n .. -n-1] [-n .. -1]
      mapM (\x -> emit $ \i -> BAssert (Cell AP 0) (RCell (ref i x))) outputs
    (_, (_, code)) = runState body (0, [])

main :: IO ()
main = do
  args <- getArgs
  let plans = [("direct",direct),("kar2",kar 2),("kar4",kar 4),("kar8",kar 8),("ntt",fourier)]
  case args of
    [name,size] | Just plan <- lookup name plans, Just n <- readMaybe size,
                  n `elem` [4,8,16,32,64,128] ->
        BS.putStrLn (encode (encodeDoc "hc-convolution" (generate n plan)))
    _ -> die "usage: hc-convolution (direct|kar2|kar4|kar8|ntt) (4|8|16|32|64|128)"
