{-# LANGUAGE OverloadedStrings #-}

-- | Join consecutive stack reservations or fold a single-cell advance
-- into an assertion. An instruction reached by a branch stays separate.
module HairyCairo.Superopt.Compact (compact) where

import Control.Monad (guard)
import Data.Aeson (Value, object, (.=))
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Superopt.Code

alloc :: Integer -> Value
alloc offset = object ["AllocSegment" .= object
  ["dst" .= object ["register" .= ("AP" :: String), "offset" .= offset]]]

fuse :: Instr -> Instr -> Maybe Instr
fuse (Instr first False hints) (Instr (BAddAp (RImm n)) False second) =
  case first of
    BAddAp (RImm m) -> do
      guard (0 < m && 0 < n && m + n <= 32767)
      guard (null hints || (m == 1 && hints == [alloc 0]))
      guard (null second || (n == 1 && second == [alloc 0]))
      pure (Instr (BAddAp (RImm (m+n))) False (hints <> [alloc m | not (null second)]))
    BAssert {} | n == 1 && null hints && null second -> pure (Instr first True [])
    _ -> Nothing
fuse _ _ = Nothing

-- | Loop rewrites and straight-line rewrites have different witnesses.
-- Keep their function sets disjoint and relocate every cut after packing.
compact :: [String] -> CasmDoc -> Either String (CasmDoc, [(Int, Int)], [String])
compact skip doc = do
  p <- fromDoc doc
  let targets = Set.fromList (mapMaybe itTarget (concatMap fcItems (pgFns p)))
      pack (a : b : more)
        | all (\l -> Set.notMember l targets) (itLabels b)
        , Just fused <- fuse (itInstr a) (itInstr b) =
            a {itInstr = fused} : pack more
      pack (a : more) = a : pack more
      pack [] = []
      change f
        | fName (fcFunc f) `elem` skip = f
        | otherwise = f {fcItems = pack (fcItems f)}
      packed = map change (pgFns p)
      names = [fName (fcFunc f) | (f,g) <- zip (pgFns p) packed, fcItems f /= fcItems g]
  (new, pcs) <- assemble p {pgFns = packed}
  pure (new, pcs, names)
