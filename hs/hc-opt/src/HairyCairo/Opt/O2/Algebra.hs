{-# LANGUAGE OverloadedStrings #-}

-- | Untrusted local search for unmetered felt pushes. The checker interprets
-- both programs independently. A variable is a particular input cell, never
-- a value guessed from a trace.
module HairyCairo.Opt.O2.Algebra (search, standalone) where

import Control.Monad (foldM, guard)
import Control.Monad.Trans.State.Strict (State, get, put, runState)
import Data.Aeson (Value, object, (.=))
import Data.List (delete, foldl', minimumBy, nub, sort)
import qualified Data.Map.Strict as M
import Data.Ord (comparing)
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Rewrite (sizeOf)
import HairyCairo.Sierra.Program

-- Coefficients are canonical. Sorted, repeated variables encode powers.
type Poly = M.Map [Cell] Integer

extract :: Int -> Int -> Int -> [Instr] -> Maybe [Poly]
extract args frame outputs code = do
  guard (length code <= 1024 && outputs > 0 && outputs <= length code)
  table <- foldM step M.empty (zip [0..] code)
  mapM (`M.lookup` table) [length code - outputs .. length code - 1]
  where
    lit k = M.singleton [] (k `mod` primeP)
    step table (pc, Instr (BAssert (Cell AP 0) rhs) True []) = do
      let readAt c@(Cell FP k) = do
            guard (k >= -args-2 && k <= -3)
            pure (M.singleton [c] 1)
          readAt (Cell AP k) = do
            guard (k < 0 && k >= -frame-pc)
            let i = pc+k
            if i < 0 then pure (M.singleton [Cell AP i] 1) else M.lookup i table
          operand (DImm k) = pure (lit k)
          operand (DCell c) = readAt c
      row <- case rhs of
        RImm k -> pure (lit k)
        RCell c -> readAt c
        RDD {} -> Nothing
        RBin op a b -> do
          x <- readAt a
          y <- operand b
          case op of
            OAdd -> pure (M.unionWith (+) x y)
            OMul -> do
              guard (M.size x * M.size y <= 1024)
              pure (M.fromListWith (+) [(sort (u++v), r*s) | (u,r) <- M.toList x, (v,s) <- M.toList y])
      let norm = M.filter (/= 0) (M.map (`mod` primeP) row)
      guard (M.size norm <= 256 && all ((<= 4) . length) (M.keys norm))
      pure (M.insert pc norm table)
    step _ _ = Nothing

data Ref = Loc !Cell | Imm !Integer deriving stock (Eq, Ord)
data Build = Build !Int ![Instr] !(M.Map (Op, Ref, Ref) Ref)
type Emit = State Build

loc :: Int -> Cell -> Cell
loc i (Cell AP k) = Cell AP (k-i)
loc _ c = c

push :: (Int -> Res) -> Emit Ref
push rhs = do
  Build n xs cache <- get
  put (Build (n+1) (Instr (BAssert (Cell AP 0) (rhs n)) True [] : xs) cache)
  pure (Loc (Cell AP n))

bin :: Op -> Ref -> Ref -> Emit Ref
bin OAdd a (Imm 0) = pure a
bin OAdd (Imm 0) b = pure b
bin OMul _ (Imm 0) = pure (Imm 0)
bin OMul (Imm 0) _ = pure (Imm 0)
bin OMul a (Imm 1) = pure a
bin OMul (Imm 1) b = pure b
bin op (Imm a) (Imm b) = pure (Imm ((if op == OAdd then a+b else a*b) `mod` primeP))
bin op a b | a > b = bin op b a
bin op a@(Loc c) b = do
  Build _ _ cache <- get
  let key = (op,a,b)
      rhs i = case b of
        Imm k -> DImm k
        Loc d -> DCell (loc i d)
  case M.lookup key cache of
    Just z -> pure z
    Nothing -> do
      z <- push (\i -> RBin op (loc i c) (rhs i))
      Build n xs m <- get
      put (Build n xs (M.insert key z m))
      pure z
bin op a b = bin op b a

data Plan = Expanded | LeftFirst | RightFirst | Frequent deriving stock (Eq, Show)

-- Three Horner orders and a distributed sum of products. Removing a
-- variable decreases total degree. Grouping also exposes common sums.
lower :: Plan -> Poly -> Emit Ref
lower plan p
  | plan == Expanded = foldM term (Imm 0) (M.toList p)
  | otherwise = case M.toAscList counts of
      [] -> pure (Imm (M.findWithDefault 0 [] p))
      vars -> do
        let pivot = fst $ case plan of
              RightFirst -> last vars
              Frequent -> minimumBy (comparing (negate . snd)) vars
              _ -> head vars
            (yes,no) = M.partitionWithKey (\xs _ -> pivot `elem` xs) p
        u <- lower plan (M.mapKeys (delete pivot) yes)
        v <- bin OMul (Loc pivot) u
        lower plan no >>= bin OAdd v
  where
    counts = M.fromListWith (+) [(c,1::Int) | xs <- M.keys p, c <- nub xs]
    term z (xs,k) = foldM (bin OMul) (Imm k) (map Loc xs) >>= bin OAdd z

emit :: Plan -> [Poly] -> [Instr]
emit plan polys = reverse code
  where
    action = do
      refs <- traverse (lower plan) polys
      Build n _ _ <- get
      let suffix = [Loc (Cell AP i) | i <- [n-length refs .. n-1]]
      if n >= length refs && refs == suffix then pure () else
        mapM_ (\case
          Imm k -> push (const (RImm k))
          Loc c -> push (RCell . (`loc` c))) refs
    (_,Build _ code _) = runState action (Build 0 [] M.empty)

-- Steps dominate, then encoded words. Never grow either resource. Stable
-- tie breaking retains the incumbent. Refuse large polynomial expansions.
search :: Int -> Int -> Int -> [Instr] -> [(String,[Instr])] -> ([Instr], Value)
search args frame outputs stock extra = (winner, report)
  where
    choices = ("incumbent",stock) : extra ++ case extract args frame outputs stock of
      Just ps | sum (map M.size ps) <= 1024 ->
        [(show plan, emit plan ps) | plan <- [Expanded, LeftFirst, RightFirst, Frequent]]
      _ -> []
    cost xs = (length xs, sizeOf xs)
    allowed xs = length xs < length stock && sizeOf xs <= sizeOf stock
    choose best (_,xs) | not (allowed xs) = best
    choose best next = minimumBy (comparing (cost . snd)) [best,next]
    (name,winner) = foldl' choose (head choices) (tail choices)
    -- Count logical operand reads, not distinct addresses or hardware loads.
    -- Every supported instruction pushes one fresh cell. Immediates occupy
    -- code words and are excluded from data reads.
    readsOf (RCell _) = 1 :: Int
    readsOf (RBin _ _ (DCell _)) = 2
    readsOf (RBin _ _ (DImm _)) = 1
    readsOf _ = 0
    metrics (k,xs) =
      let ops = [op | Instr (BAssert _ (RBin op _ _)) _ _ <- xs]
          cellReads = sum [readsOf rhs | Instr (BAssert _ rhs) _ _ <- xs]
      in object ["plan" .= k, "steps" .= length xs, "words" .= sizeOf xs,
                 "products" .= length (filter (== OMul) ops), "adds" .= length (filter (== OAdd) ops),
                 "field_ops" .= length ops, "cell_reads" .= cellReads, "cell_writes" .= length xs]
    report = object ["selected" .= name, "candidates" .= map metrics choices]

-- A sole scalar entry has no caller in the program relying on its AP
-- change. Unsupported types, hints, effects, branches and aliases refuse.
standalone :: Program -> Func -> [(Int,Instr)] -> Maybe ([Instr],Value)
standalone prog fn block = do
  [sf] <- pure (progFunctions prog)
  let feltTy t = M.lookup t types == Just (LongId "felt252" [])
      types = M.fromList [(tdId t, tdLong t) | t <- progTypes prog]
  guard (all feltTy (fnParamTypes sf ++ fnRetTypes sf))
  guard (fParams fn == length (fnParamTypes sf) && fReturns fn == length (fnRetTypes sf))
  ret@(Instr BRet False []) : rest <- pure (reverse (map snd block))
  let old = reverse rest
      (new,stats) = search (fParams fn) 0 (fReturns fn) old []
  guard (length new < length old)
  pure (new ++ [ret], object ["kind" .= ("algebra" :: String), "function" .= fName fn,
                                "search" .= stats])
