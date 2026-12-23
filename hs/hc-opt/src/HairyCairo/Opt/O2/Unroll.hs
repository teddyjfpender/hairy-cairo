{-# LANGUAGE OverloadedStrings #-}

-- | Combine adjacent pointer advances. Retain every conditional exit,
-- including the zero-trip return and the final partial block.
module HairyCairo.Opt.O2.Unroll (unrollProgram) where

import Control.Monad (guard, zipWithM)
import Data.Aeson (Value, object, (.=))
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Rewrite
import HairyCairo.Sierra.Program (Program)

ap :: Int -> Cell
ap = Cell AP

pushAddr :: Int -> Integer -> Instr
pushAddr off n = Instr (BAssert (ap 0) (RBin OAdd (ap off) (DImm n))) True []

-- The first word of a w-word state is a pointer. The first i copies
-- have omitted one word each. Their common base is now w+i*(w-1)
-- words below ap. Rebase operands by their position in the old state.
copy :: Int -> Integer -> Int -> Bool -> [Instr] -> [Instr] -> [Instr] -> Maybe ([Instr], [Instr])
copy w stride i final inputs stores exit = do
  let base = -w - i * (w - 1)
      advance = toInteger i * stride
      removed = if final then 0 else 1
      addr j (Cell AP o)
        | j + o == -w = Just (ap (base - j + (if j == 0 then 0 else removed)), advance)
        | j > 0 && j + o == 0 = Just (ap (base - j + removed), advance + stride)
      addr _ _ = Nothing
      plain _ c@(Cell FP _) = Just c
      plain j (Cell AP o)
        | j + o <= -w = Nothing
        | j > 0 && j + o == 0 = Nothing
        | j + o < 0 && j > 0 = Just (ap (o + removed))
        | otherwise = Just (ap o)
      operand j (DCell c) = DCell <$> plain j c
      operand _ k = Just k
      rhs j (RCell c) = RCell <$> plain j c
      rhs j (RDD c k) = do
        (ptr, add) <- addr j c
        let off = toInteger k + add
        guard (off >= 0 && off <= 32767)
        pure (RDD ptr (fromInteger off))
      rhs j (RBin op a b) = RBin op <$> plain j a <*> operand j b
      rhs _ k = Just k
      relocate j (Instr (BAssert a r) inc []) = do
        guard (inc == (j /= 0))
        body <- BAssert <$> plain j a <*> rhs j r
        pure (Instr body inc [])
      relocate _ _ = Nothing
  args <- traverse (relocate 0) inputs
  tailCode <- zipWithM relocate [1 ..] stores
  let delta = advance + stride
      bump = [pushAddr base delta | final]
      ret = if final then exit else pushAddr (base - w + 1) delta : drop 1 exit
  pure (args <> bump <> tailCode, ret)

-- | Take only a rotated loop in which a record pointer advances by a
-- positive constant, then returns as the first word of the exit frame.
candidate :: Int -> Program -> Func -> Block -> Maybe ([Instr], Value)
candidate factor _ fn block = do
  let assertion (_, Instr (BAssert _ _) _ []) = True
      assertion _ = False
      (prefix, test) = span assertion block
  (pc, enter@(Instr (BJnz (DImm k) (Cell AP d)) False [])) : rest <- pure test
  let (exitBlock, fromBody) = span ((< toInteger pc + k) . toInteger . fst) rest
      exit = map snd exitBlock
      (body, after) = span assertion fromBody
      (inputs, pushes) = span (not . iIncAp) (map snd body)
  (cut, _) : _ <- pure body
  (back, Instr (BJnz (DImm target) (Cell AP d')) False []) : end <- pure after
  guard (toInteger cut == toInteger pc + k && toInteger cut == toInteger back + target && d == d')
  guard (exit == map snd end && not (null exit) && last exit == Instr BRet False [])
  Instr (BAssert dst (RBin OAdd (Cell AP old) (DImm stride))) True [] : stores <- pure pushes
  let w = length pushes
  guard (old == -w && dst == ap 0 && stride > 0 && stride * toInteger factor <= 32767)
  guard (not (null inputs) && w >= 2 && d > -w && d < 0 && w <= 32)
  guard (head exit == Instr (BAssert (ap 0) (RCell (ap (-w)))) True [])
  blocks <- traverse (\i -> copy w stride i (i + 1 == factor) inputs stores exit) [0 .. factor - 1]
  let put n ((step, ret) : more) =
        let pc' = n + sizeOf step
            offset = if null more then -pc' else 2 + sizeOf ret
            branch = Instr (BJnz (DImm (toInteger offset)) (ap d)) False []
         in step <> [branch] <> ret <> put (pc' + 2 + sizeOf ret) more
      put _ [] = []
      code = map snd prefix <> [enter] <> exit <> put 0 blocks
      witness = object ["function" .= fName fn, "factor" .= factor, "width" .= w, "stride" .= stride]
  pure (code, witness)

-- | Four copies amortise three increments without assuming a trip count.
unrollProgram :: (String -> Bool) -> Program -> CasmDoc -> Either String Rewritten
unrollProgram = rewriteProgram "hc-cert/casm-unroll/v1" "no eligible pointer loop" (candidate 4)
