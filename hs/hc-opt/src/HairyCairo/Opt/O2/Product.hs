{-# LANGUAGE OverloadedStrings #-}

-- | Materialise a proposed local verifier replacement. The checker derives
-- the program point, depth and operands again before accepting any bytes.
module HairyCairo.Opt.O2.Product (productProgram) where

import Control.Monad (unless)
import Data.Aeson (Value, withObject, (.:))
import Data.Aeson.Types (Parser, parseEither)
import qualified Data.IntMap.Strict as M
import HairyCairo.Opt.O2.Casm

data Plan = Plan
  { start :: Int, stop :: Int, buffer :: Cell, first :: Int
  , lhs :: Cell, rhs :: Cell, depths :: M.IntMap Int }

parsePlan :: Value -> Parser Plan
parsePlan = withObject "product" $ \o -> do
  let getCell key = o .: key >>= either fail pure . parseCell
  Plan <$> o .: "start" <*> o .: "stop" <*> getCell "rc" <*> o .: "index"
       <*> getCell "lhs" <*> getCell "rhs" <*> (M.fromList <$> o .: "post")

-- The hint has allocated high then low at [ap-2] and [ap-1].
replacement :: Plan -> [Instr]
replacement p =
  [ push (RBin OMul (operand (lhs p)) (DCell (operand (rhs p))))
  , push (RBin OMul (ap (-3)) (DImm radix))
  , check (-2) (RBin OAdd (ap (-1)) (DCell (ap (-3))))
  , check (-4) (rc 0)
  , check (-3) (rc 1)
  , push (RBin OAdd (ap (-4)) (DImm (radix - 2 ^ (64 :: Int))))
  , check (-1) (rc 2)
  ]
  where
    ap = Cell AP
    operand (Cell AP k) = ap (k - 2)
    operand c = c
    push val = Instr (BAssert (ap 0) val) True []
    check k val = Instr (BAssert (ap k) val) False []
    rc k = RDD (buffer p) (first p + k)
    radix = 2 ^ (128 :: Int)

transport :: Plan -> Int -> Instr -> Either String Instr
transport p depth (Instr body inc hints) = do
  let adjust c@(Cell AP k)
        | depth + k < -15 = Cell AP (k + 12)
        | otherwise = c
      adjust c = c
      res (RCell c) = RCell (adjust c)
      res (RDD c k) | c == buffer p = RDD c (k - 6)
                    | otherwise = RDD (adjust c) k
      res (RBin OAdd c (DImm k)) | c == buffer p = RBin OAdd c (DImm (k - 6))
      res (RBin op a (DCell b)) = RBin op (adjust a) (DCell (adjust b))
      res (RBin op a k) = RBin op (adjust a) k
      res r@(RImm _) = r
      next = case body of
        BAssert c r -> BAssert (adjust c) (res r)
        BJnz k c -> BJnz k (adjust c)
        _ -> body
  hs <- traverse (mapHintCells (Right . HCell . adjust)) hints
  pure (Instr next inc hs)

-- | Shift entries and all affected relative control transfers, including
-- jumps across the edited region in functions with internal subroutines.
productProgram :: Value -> CasmDoc -> Either String CasmDoc
productProgram witness (CasmDoc funcs code) = do
  p <- parseEither parsePlan witness
  let block = replacement p
      delta = stop p - start p - sum (map instrSize block)
      move n = if n >= stop p then n - delta else n
      adjustFunc f = f {fEntry = move (fEntry f)}
      edit (pc, ins)
        | pc == start p = Right block
        | pc > start p && pc < stop p = Right []
        | otherwise = do
            next <- maybe (Right ins) (\depth -> transport p depth ins) (M.lookup pc (depths p))
            let rel k = DImm (toInteger (move (pc + fromInteger k) - move pc))
                body = case iBody next of
                  BCall (DImm k) True -> BCall (rel k) True
                  BJump (DImm k) True -> BJump (rel k) True
                  BJnz (DImm k) c -> BJnz (rel k) c
                  b -> b
            pure [next {iBody = body}]
  unless (delta == 21) (Left "unexpected product layout")
  result <- traverse edit (zip (scanl (+) 0 (map instrSize code)) code)
  pure (CasmDoc (map adjustFunc funcs) (concat result))
