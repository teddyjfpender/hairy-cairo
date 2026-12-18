{-# LANGUAGE OverloadedStrings #-}

-- | Join consecutive stack reservations or fold a single-cell advance
-- into an assertion. An instruction reached by a branch stays separate.
module HairyCairo.Superopt.Compact (compact, meteredCompact) where

import Control.Monad (guard)
import qualified Data.IntMap.Strict as IM
import qualified Data.IntSet as IS
import Data.Aeson (Value, object, (.=))
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Superopt.Code
import HairyCairo.Superopt.Schedule (schedule)
import HairyCairo.Superopt.Traces (orderTraces)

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

-- | Keep all original labels until the last pass. Index once even when a
-- class has hundreds of entry wrappers. Entry boundaries and all incoming
-- destinations are protected, including those of bypassed jump blocks.
meteredCompact :: Int -> CasmDoc -> Either String (CasmDoc, [(Int, Int)], [String])
meteredCompact tailSize (CasmDoc fs instructions) = do
  let oldPC = scanl (+) 0 (map instrSize instructions)
      ending = last oldPC
      old = zip oldPC instructions
      code = IM.fromDistinctAscList old
      entries = IM.fromList [(fEntry f, fName f) | f <- fs]
      target pc i = case iBody i of
        BJump (DImm k) True -> Just (pc + fromInteger k)
        BJnz (DImm k) _ -> Just (pc + fromInteger k)
        BCall (DImm k) True -> Just (pc + fromInteger k)
        _ -> Nothing
      incoming = IM.keysSet entries <> IS.fromList (mapMaybe (uncurry target) old)
      external pc k =
        let dest = toInteger pc + k
        in dest >= toInteger ending && dest <= toInteger ending + toInteger tailSize
      returnAddresses = IS.fromList
        [pc + 2 | (pc, Instr (BCall (DImm k) True) False []) <- old, external pc k]
      shorten pc k =
        let via = pc + fromInteger k
         in case IM.lookup via code of
              Just (Instr (BJump (DImm delta) True) False [])
                | via /= pc && delta /= 0 && k + delta /= 0 -> k + delta
              _ -> k
      direct pc i = case iBody i of
        BJump (DImm k) True -> i {iBody = BJump (DImm (shorten pc k)) True}
        BJnz (DImm k) c -> i {iBody = BJnz (DImm (shorten pc k)) c}
        _ -> i
      -- A deletion is allowed only on the fallthrough path. Keep the
      -- bypassed jump itself for any other predecessors.
      pack ((pc,Instr (BJump (DImm 2) True) False []) : xs)
        | IS.notMember pc incoming = pack xs
      pack ((pc,a) : (next,b) : xs)
        | IS.notMember next incoming, Just c <- fuse a b = (pc,c) : pack xs
      pack ((pc,a) : xs) = (pc,direct pc a) : pack xs
      pack [] = []
      packed = orderTraces (IM.keysSet entries) incoming (schedule incoming (pack old))
      starts = scanl (+) 0 (map (instrSize . snd) packed)
      limit = last starts
      labels = IM.fromList (zip (map fst packed <> [ending]) starts)
      retained = IM.fromList packed
      owners = Set.fromList
        [name | (pc,i) <- old, IM.lookup pc retained /= Just i, Just (_,name) <- [IM.lookupLE pc entries]]
      locate label = maybe (Left ("missing metered target " <> show label)) Right (IM.lookup label labels)
      rel pc q k = DImm . toInteger . subtract q <$> locate (pc + fromInteger k)
      -- Segment and footer calls store a return address. A const_as_box
      -- or gas-table pair adds a displacement to that address. Keep the
      -- offset inside the data tail, including its leading returns.
      move pc q k = DImm (k + toInteger pc - toInteger q + toInteger limit - toInteger ending)
      resolve (pc,i) q
        | IS.member pc returnAddresses
        , Instr (BAssert dst@(Cell AP 0) (RBin OAdd src@(Cell AP (-1)) (DImm k))) True [] <- i
        , let address = toInteger pc + k
        , address > toInteger ending && address <= toInteger ending + toInteger tailSize + 1 =
            Right (Instr (BAssert dst (RBin OAdd src (move pc q k))) True [])
        | otherwise = case iBody i of
            BCall (DImm k) True | external pc k -> Right i {iBody = BCall (move pc q k) True}
            BCall (DImm k) True -> (\t -> i {iBody = BCall t True}) <$> rel pc q k
            BJump (DImm k) True -> (\t -> i {iBody = BJump t True}) <$> rel pc q k
            BJnz (DImm k) c -> (\t -> i {iBody = BJnz t c}) <$> rel pc q k
            _ -> Right i
      entry f = (\q -> f {fEntry = q}) <$> locate (fEntry f)
  if limit >= ending then Left "no smaller metered layout" else do
    placed <- sequence (zipWith resolve packed starts)
    functions <- mapM entry fs
    pure (CasmDoc functions placed, [], [fName f | f <- fs, Set.member (fName f) owners])
