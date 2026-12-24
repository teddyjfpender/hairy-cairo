{-# LANGUAGE OverloadedStrings #-}

-- | Untrusted generator and recognizer for exact cyclic multiplication.
-- Input slots are negative argument indices. A nonnegative index denotes
-- the fresh AP cell written by that instruction in a straight-line entry.
module HairyCairo.Opt.O2.Convolution (generate, plans, candidate) where

import Control.Monad (foldM, forM, guard, unless, zipWithM)
import Control.Monad.Trans.State.Strict (State, get, put, runState)
import Data.Aeson (Value, object, (.=))
import Data.List (minimumBy)
import qualified Data.Map.Strict as M
import Data.Maybe (mapMaybe)
import Data.Ord (comparing)
import qualified Data.Set as S
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Rewrite (Block, sizeOf)
import HairyCairo.Sierra.Program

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

plans :: [(String, Plan)]
plans = [("direct",direct),("kar2",kar 2),("kar4",kar 4),("kar8",kar 8),("ntt",fourier)]

kernel :: Plan -> [Ref] -> [Ref] -> [Instr]
kernel plan xs ys = reverse code
  where
    body = do
      outputs <- plan xs ys
      mapM (\x -> emit $ \i -> BAssert (Cell AP 0) (RCell (ref i x))) outputs
    (_, (_, code)) = runState body (0, [])

generate :: Int -> Plan -> CasmDoc
generate n plan = CasmDoc [Func "program::program::main" 0 (2*n) n (Just 0)]
  (kernel plan [-2*n .. -n-1] [-n .. -1] ++ [Instr BRet False []])

-- The scanner records a bounded sum of argument products for each push.
-- No function names, variable names or source annotations enter the match.
type Products = [(Ref, Ref)]
type Group = ([Ref], [Ref])
type Roots = M.Map Int Ref

data Node = Node !Res ![Ref] !Products

walk :: (Cell -> Maybe Cell) -> Res -> Maybe Res
walk f (RCell c) = RCell <$> f c
walk _ (RImm k) = pure (RImm k)
walk f (RBin op a b) = RBin op <$> f a <*> case b of
  DCell d -> DCell <$> f d
  DImm k -> pure (DImm k)
walk _ RDD{} = Nothing

-- Convert relative addressing to stable cell numbers and keep exact source
-- operands for later relocation. Never interpret an unknown as zero.
nodes :: Int -> [Instr] -> Maybe (M.Map Ref Node)
nodes arity code = foldM visit M.empty (zip [0..] code)
  where
    visit table (i, Instr (BAssert (Cell AP 0) r) True []) = do
      let resolve (Cell FP k) = guard (k >= -arity-2 && k <= -3) >> pure (Cell FP (k+2))
          resolve (Cell AP k) = guard (k < 0 && i+k >= 0) >> pure (Cell AP (i+k))
          terms (Cell AP j) = case M.lookup j table of
            Just (Node _ _ products) -> products
            _ -> []
          terms _ = []
      rhs <- walk resolve r
      let operands = case rhs of
            RBin _ a (DCell b) -> [a,b]
            RBin _ a _ -> [a]
            RCell a -> [a]
            _ -> []
          ps = case rhs of
            RBin OMul (Cell FP x) (DCell (Cell FP y)) -> [(min x y, max x y)]
            RBin OAdd a (DCell b)
              | u <- terms a, v <- terms b, not (null u || null v),
                length u + length v <= 128 -> u ++ v
            RCell a -> terms a
            _ -> []
      pure (M.insert i (Node rhs [j | Cell AP j <- operands] ps) table)
    visit _ _ = Nothing

-- Try the ordered halves and interleaved layouts, including gaps for other
-- arguments. A row must be a perfect matching at one cyclic displacement.
rows :: Products -> [(Group,Int)]
rows ps
  | n `notElem` [4,8,16,32,64,128] || length slots /= 2*n = []
  | otherwise = mapMaybe classify
      [(xs, order ys) | (xs,ys) <- [splitAt n slots, (every slots, every (drop 1 slots))],
                         order <- [id, reflect]]
  where
    -- Cross-correlation uses the same cyclic product with a reflected RHS.
    -- The concrete FP permutation is included in the checked witness.
    reflect [] = []
    reflect (y:ys) = y : reverse ys
    n = length ps
    slots = S.toAscList (S.fromList (concatMap (\(x,y) -> [x,y]) ps))
    every (a:_:xs) = a : every xs
    every xs = xs
    classify group@(xs,ys) = do
      let mx = M.fromList (zip xs [0..])
          my = M.fromList (zip ys [0..])
          orient (x,y) = case (M.lookup x mx, M.lookup y my) of
            (Just i, Just j) -> Just (i,j)
            _ -> (,) <$> M.lookup y mx <*> M.lookup x my
      pairs <- mapM orient ps
      [k] <- pure (S.toList (S.fromList [(i+j) `mod` n | (i,j) <- pairs]))
      pure (group,k)

groups :: M.Map Ref Node -> [(Group,Roots)]
groups table =
  [(g,r) | (g@(xs,_),r) <- M.toAscList allRows, M.size r == length xs]
  where
    allRows = M.fromListWith (M.unionWith min)
      [(g,M.singleton k i) | (i, Node _ _ ps) <- M.toList table, (g,k) <- rows ps]

-- Hoist the pure kernel. Rebuild only the live surrounding graph. The last n
-- cells are the only values visible from the kernel. Hence this suffix has
-- the same relative offsets for every plan, regardless of scratch space.
suffix :: Int -> M.Map Ref Node -> Roots -> Maybe [Instr]
suffix width table roots = do
  let boundary = M.fromList [(i,k) | (k,i) <- M.toList roots]
      results = [M.size table-width .. M.size table-1]
      mark i (Node _ deps _) live
        | S.member i live && M.notMember i boundary = S.union live (S.fromList deps)
        | otherwise = live
      liveNodes = M.foldrWithKey mark (S.fromList results) table
      retained = S.toAscList (liveNodes S.\\ M.keysSet boundary)
      n = M.size roots
      dest = M.union boundary (M.fromList (zip retained [n..]))
      relocate j (Cell AP i) = do
        k <- M.lookup i dest
        guard (k < j && j-k <= 32768)
        pure (Cell AP (k-j))
      relocate _ (Cell FP i) = pure (Cell FP (i-2))
      push r = Instr (BAssert (Cell AP 0) r) True []
  guard (all (`S.member` liveNodes) (M.keys boundary))
  kept <- forM retained $ \i -> do
    Node rhs _ _ <- M.lookup i table
    j <- M.lookup i dest
    push <$> walk (relocate j) rhs
  out <- zipWithM (\i j -> push . RCell <$> relocate j (Cell AP i)) results [n+length kept..]
  pure (kept ++ out ++ [Instr BRet False []])

-- Only a sole entry has no compiled caller depending on its AP change.
candidate :: Program -> Func -> Block -> Maybe ([Instr],Value)
candidate prog fn block = do
  [sf] <- pure (progFunctions prog)
  let types = M.fromList [(tdId t, tdLong t) | t <- progTypes prog]
      felt t = M.lookup t types == Just (LongId "felt252" [])
      input = map snd block
      arity = fParams fn
  guard (arity >= 8 && arity <= 1024 && arity == length (fnParamTypes sf))
  guard (all felt (fnParamTypes sf) && fReturns fn > 0 && length input <= 32769)
  Instr BRet False [] : rev <- pure (reverse input)
  guard (fReturns fn <= length rev)
  table <- nodes arity (reverse rev)
  ((xs,ys), roots) : _ <- pure (groups table)
  post <- suffix (fReturns fn) table roots
  let options = [(name, kernel plan xs ys) | (name,plan) <- plans]
      cost (_,code) = (length code + length post, sizeOf code + sizeOf post)
      eligible opt = let (steps,words') = cost opt
                     in steps < length input && words' <= sizeOf input
      -- Every accepted body is one fresh cell per push and a single ret.
      -- No jumps, builtins or internal holes. The runner adds a common hole.
      stats name (steps,words') = object
        ["plan" .= name, "steps" .= steps, "words" .= words', "ap_cells" .= (steps-1),
         "internal_holes" .= (0 :: Int), "builtins" .= object []]
      report selected = object ["selected" .= selected, "candidates" .=
        (stats ("incumbent" :: String) (length input, sizeOf input) :
          [stats name (cost opt) | opt@(name,_) <- options])]
  viable@(_:_) <- pure (filter eligible options)
  let (name,code) = minimumBy (comparing cost) viable
  pure (code ++ post, object
    ["kind" .= ("cyclic" :: String), "function" .= fName fn, "n" .= length xs,
     "inputs" .= (xs ++ ys), "roots" .= M.elems roots,
     "pushes" .= length code, "algorithm" .= name, "search" .= report name])
