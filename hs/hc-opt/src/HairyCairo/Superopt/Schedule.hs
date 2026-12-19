{-# LANGUAGE OverloadedStrings #-}

-- | Fold a constant AP reservation into a straight-line run of assertions.
-- Every PC here is a label in the original program. Relocation happens later.
module HairyCairo.Superopt.Schedule (schedule) where

import Control.Monad (guard)
import Data.Aeson (Value (..))
import Data.Aeson.Key (Key)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.IntSet (IntSet)
import Data.IntSet qualified as IS
import HairyCairo.Opt.O2.Casm

type Labelled = (Int, Instr)

-- | Scan left to right. Failure keeps the reservation and retries from its
-- successor. Success consumes the shortest prefix that restores the old AP.
schedule :: IntSet -> [(Int, Instr)] -> [(Int, Instr)]
schedule incoming = scan
  where
    scan [] = []
    scan (item : rest)
      | Just (prefix, suffix) <- foldReservation item rest = prefix <> scan suffix
      | otherwise = item : scan rest

    foldReservation (pc, Instr (BAddAp (RImm n)) False hints) rest = do
      guard (1 <= n && n <= 16)
      case hints of
        [] -> pure ()
        [h] -> do
          tag <- hintTag h
          guard (tag == "AllocSegment" || tag == "WideMul128")
          -- Validate cells, but retain these hints exactly as supplied.
          -- They execute before the original reservation and see the old AP.
          _ <- shiftHint 0 h
          pure ()
        _ -> Nothing
      ((_, first) : more, suffix) <- absorb 24 (fromInteger n) rest
      let start = first {iHints = hints <> iHints first}
      pure ((pc, start) : more, suffix)
    foldReservation _ _ = Nothing

    -- Debt is original AP minus scheduled AP on entry to this assertion.
    -- An existing ap++ advances both machines. Only a new ap++ repays debt.
    absorb :: Int -> Int -> [Labelled] -> Maybe ([Labelled], [Labelled])
    absorb _ 0 rest = Just ([], rest)
    absorb budget debt ((pc, Instr (BAssert dst rhs) inc hints) : rest) = do
      guard (budget > 0 && IS.notMember pc incoming)
      body <- BAssert <$> shiftCell debt dst <*> shiftRes debt rhs
      shifted <- traverse (shiftHint debt) hints
      let remaining = if inc then debt else debt - 1
      (more, suffix) <- absorb (budget - 1) remaining rest
      pure ((pc, Instr body True shifted) : more, suffix)
    absorb _ _ _ = Nothing

signed16 :: Int -> Bool
signed16 n = -32768 <= n && n <= 32767

shiftCell :: Int -> Cell -> Maybe Cell
shiftCell debt (Cell reg off) = do
  guard (signed16 off)
  let adjusted = if reg == AP then off + debt else off
  guard (signed16 adjusted)
  pure (Cell reg adjusted)

shiftRes :: Int -> Res -> Maybe Res
shiftRes debt = \case
  RCell c -> RCell <$> shiftCell debt c
  RDD c off -> do
    -- The second displacement is relative to the loaded pointer.
    guard (signed16 off)
    base <- shiftCell debt c
    pure (RDD base off)
  RImm n -> pure (RImm n)
  RBin op lhs rhs -> RBin op <$> shiftCell debt lhs <*> operand rhs
  where
    operand (DCell c) = DCell <$> shiftCell debt c
    operand (DImm n) = pure (DImm n)

hintTag :: Value -> Maybe Key
hintTag (Object o) | [tag] <- KeyMap.keys o = Just tag
hintTag _ = Nothing

shiftHint :: Int -> Value -> Maybe Value
shiftHint debt h = do
  tag <- hintTag h
  guard (tag `elem`
    [ "AllocSegment", "WideMul128", "DivMod", "TestLessThan", "TestLessThanOrEqual"
    , "LinearSplit", "SquareRoot", "Uint256SquareRoot", "Uint256DivMod", "Uint512DivModByUint256"
    ])
  let rewrite = maybe (Left "invalid cell offset") (Right . HCell) . shiftCell debt
  either (const Nothing) Just (mapHintCells rewrite h)
