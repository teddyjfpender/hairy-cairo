-- | Arrange straight-line units so a final relative jump can fall through.
-- All labels and displacements still refer to the original word addresses.
module HairyCairo.Superopt.Traces (orderTraces) where

import Control.Monad (guard)
import Data.IntMap.Strict qualified as IM
import Data.IntSet (IntSet)
import Data.IntSet qualified as IS
import HairyCairo.Opt.O2.Casm

type Labelled = (Int, Instr)

-- Keep the terminal instruction separate, including its original PC.
data Unit = Unit [Labelled] Labelled

-- A conditional branch or a call must keep its fallthrough instruction.
-- Keep a final unterminated unit pinned at its original function boundary.
partitionUnits :: IntSet -> [Labelled] -> Maybe [(Int, Unit)]
partitionUnits entries = start []
  where
    start done [] = Just (reverse done)
    start done code@((pc, _) : _) = collect done pc [] code

    collect _ _ _ [] = Nothing
    collect done begin prefix (item@(pc, i) : rest)
      | (next, _) : _ <- rest, next <= pc = Nothing
      | not (null prefix) && IS.member pc entries = Nothing
      | terminal (iBody i) || boundary rest = start ((begin, Unit (reverse prefix) item) : done) rest
      | otherwise = collect done begin (item : prefix) rest

    boundary [] = True
    boundary ((next, _) : _) = IS.member next entries

terminal :: Body -> Bool
terminal BRet = True
terminal BJump {} = True
terminal _ = False

-- | Start traces in ascending PC order, following each eligible jump to a
-- fresh unit in the same function. The current unit is marked before its
-- target is inspected, so self-loops and back edges retain their jumps.
orderTraces :: IntSet -> IntSet -> [(Int, Instr)] -> [(Int, Instr)]
orderTraces entries incoming code
  | (first, _) : _ <- code
  , IS.member first entries
  , Just units <- partitionUnits entries code = walk (IM.fromDistinctAscList units) units
  | otherwise = code
  where
    -- Removing visited units from the index leaves only valid destinations.
    walk _ [] = []
    walk unseen ((pc, block) : rest)
      | IM.member pc unseen = emit unseen pc block rest
      | otherwise = walk unseen rest

    emit unseen begin (Unit prefix end) rest =
      let remaining = IM.delete begin unseen
      in prefix <> case follow remaining prefix end of
           Just (target, block) -> emit remaining target block rest
           Nothing -> end : walk remaining rest

    follow unseen prefix (pc, Instr (BJump (DImm k) True) False []) = do
      guard (not (null prefix) && IS.notMember pc incoming)
      let address = toInteger pc + k
      guard (toInteger (minBound :: Int) <= address && address <= toInteger (maxBound :: Int))
      let target = fromInteger address
      guard (IS.notMember target entries && IS.lookupLE pc entries == IS.lookupLE target entries)
      block@(Unit _ (_, lastIns)) <- IM.lookup target unseen
      guard (terminal (iBody lastIns))
      pure (target, block)
    follow _ _ _ = Nothing
