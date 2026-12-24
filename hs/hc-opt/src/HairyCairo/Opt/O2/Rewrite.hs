{-# LANGUAGE OverloadedStrings #-}

-- | Shared unmetered block replacement and direct-call relocation.
module HairyCairo.Opt.O2.Rewrite
  ( Block
  , Rewritten
  , sizeOf
  , rewriteProgram
  ) where

import Control.Monad (forM, unless, when)
import Data.Aeson (Value, object, (.=))
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Sierra.Program

type Block = [(Int, Instr)]

-- | The new program, its witness and the rewritten functions.
type Rewritten = (CasmDoc, Value, [String])

sizeOf :: [Instr] -> Int
sizeOf = sum . map instrSize

-- | Rewrite the functions that @pick@ allows. Keep all others, relocating direct calls by entry.
-- An indirect edge, a cross-function jump or a reference to a constant
-- segment invalidates the entire plan.
rewriteProgram
  :: String -> String -> (Program -> Func -> Block -> Maybe ([Instr], Value))
  -> (String -> Bool) -> Program -> CasmDoc -> Either String Rewritten
rewriteProgram fmt reason candidate pick prog (CasmDoc fs ins) = do
  when (any ((== "GasBuiltin") . longGeneric . tdLong) (progTypes prog)) (Left "metered Sierra")
  let pcs = scanl (+) 0 (map instrSize ins)
      ordered = sortOn fEntry fs
      ends = drop 1 (map fEntry ordered) <> [last pcs]
      blocks = zipWith (\f stop -> (f, [(pc, i) | (pc, i) <- zip pcs ins, pc >= fEntry f, pc < stop])) ordered ends
      plans = [(f, b, if pick (fName f) then candidate prog f b else Nothing) | (f, b) <- blocks]
      changes = mapMaybe (\(_, _, r) -> snd <$> r) plans
      sizes = [maybe (sizeOf (map snd b)) (sizeOf . fst) r | (_, b, r) <- plans]
      entries = Map.fromList (zip (map fEntry ordered) (scanl (+) 0 sizes))
      entry pc = maybe (Left ("call to non-entry pc " <> show pc)) Right (Map.lookup pc entries)
  when (null changes) (Left reason)
  unless (length fs == Set.size (Set.fromList (map fName fs))) (Left "duplicate function name")
  unless (not (null fs) && fEntry (head ordered) == 0 && Map.size entries == length fs) (Left "invalid entries")
  fns <- forM fs $ \f -> do
    e <- entry (fEntry f)
    pure f {fEntry = e}
  code <- fmap concat $ forM plans $ \(f, block, plan) -> do
    e <- entry (fEntry f)
    let stop = fEntry f + sizeOf (map snd block)
    case plan of
      Just (new, _) -> pure new
      Nothing -> forM block $ \(pc, i) -> do
        let local k = do
              let target = toInteger pc + k
              unless (target >= toInteger (fEntry f) && target < toInteger stop) (Left "cross-function branch")
              pure i
        case iBody i of
          BCall (DImm rel) True -> do
            let target = toInteger pc + rel
            unless (target >= 0 && target < toInteger (last pcs)) (Left "invalid call target")
            dest <- entry (fromInteger target)
            pure i {iBody = BCall (DImm (toInteger (dest - (pc - fEntry f + e)))) True}
          BJnz (DImm rel) _ -> local rel
          BJump (DImm rel) True -> local rel
          BCall _ _ -> Left "indirect call"
          BJump _ _ -> Left "indirect jump"
          BJnz _ _ -> Left "indirect branch"
          _ -> pure i
  pure (CasmDoc fns code, object ["format" .= fmt, "loops" .= changes], [fName f | (f, _, Just _) <- plans])
