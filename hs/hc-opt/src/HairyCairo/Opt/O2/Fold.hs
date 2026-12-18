{-# LANGUAGE OverloadedStrings #-}

-- | Lower guarded unmetered integer folds. Plans are treated as proposals.
-- The verifier reads Sierra again and checks the complete replacement,
-- including the unchanged program used on overflow.
module HairyCairo.Opt.O2.Fold (foldProgram) where

import Control.Applicative ((<|>))
import Control.Monad (unless)
import Control.Monad.Trans.State.Strict (State, execState, get, gets, modify', put)
import Data.Aeson (Value, object, withObject, (.:), (.=))
import Data.Aeson.Types (Parser, parseEither)
import Numeric (showHex)
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Rewrite (sizeOf)

data Input = Param Int | Constant Integer
data Rule = Square Input Input Integer Integer
data Plan = Plan {target :: String, statement :: Int, params :: Int, count :: Int, rule :: Rule}

parseInput :: Value -> Parser Input
parseInput = withObject "input" $ \x -> (Param <$> x .: "param") <|> (Constant <$> x .: "constant")

parsePlan :: Value -> Parser Plan
parsePlan = withObject "fold" $ \o -> do
  kind <- o .: "kind"
  r <- case kind :: String of
    "square" -> do
      scale <- o .: "scale"
      unless (scale > 0) (fail "nonpositive scale")
      Square <$> (o .: "step" >>= parseInput) <*> (o .: "base" >>= parseInput)
             <*> o .: "bias" <*> pure scale
    _ -> fail "unsupported fold"
  Plan <$> o .: "function" <*> o .: "entry" <*> o .: "params" <*> o .: "count" <*> pure r

ap :: Int -> Cell
ap = Cell AP

arg :: Plan -> Int -> Cell
arg p k = Cell FP (k - params p - 2)

operand :: Plan -> Input -> Res
operand p (Param k) = RCell (arg p k)
operand _ (Constant k) = RImm k

cellJSON :: Cell -> Value
cellJSON (Cell r k) = object ["register" .= show r, "offset" .= k]

immJSON :: Integer -> Value
immJSON k = object ["Immediate" .= ("0x" <> showHex k "")]

less :: Cell -> Integer -> Value
less x k = object ["TestLessThan" .= object ["lhs" .= object ["Deref" .= cellJSON x],
                      "rhs" .= immJSON k, "dst" .= cellJSON (ap 0)]]

push :: Res -> Instr
push r = Instr (BAssert (ap 0) r) True []

plain :: Body -> Instr
plain b = Instr b False []

skip :: Cell -> [Instr] -> [Instr]
skip c body = plain (BJnz (DImm (toInteger (2 + sizeOf body))) c) : body

pointer :: Plan -> Int -> Instr
pointer p 0 = push (RCell (arg p 0))
pointer p k = push (RBin OAdd (arg p 0) (DImm (toInteger k)))

result :: Instr -> Res -> Res -> [Instr]
result rc hi lo = [rc, push (RImm 0), push hi, push lo, plain BRet]

-- Resolve all calls to the original entry after sizing the prefix.
fallback :: Plan -> Int -> [Instr]
fallback p rc = pointer p rc : [push (RCell (arg p i)) | i <- [1 .. params p - 1]]
                <> [plain (BCall (DImm 0) True), plain BRet]

data Build = Build {stream :: [Instr], used :: Int, consumed :: Int}
type Gen = State Build

emit :: [Instr] -> Gen ()
emit xs = modify' $ \st -> st {stream = reverse xs <> stream st}

fresh :: Instr -> Gen Cell
fresh i = do
  st <- get
  put st {stream = i : stream st, used = used st + 1}
  pure (Cell FP (used st))

load :: Res -> Gen Cell
load = fresh . push

plus, mul :: Cell -> Cell -> Gen Cell
plus x y = load (RBin OAdd x (DCell y))
mul x y = load (RBin OMul x (DCell y))

add, times :: Cell -> Integer -> Gen Cell
add x k = load (RBin OAdd x (DImm k))
times x k = load (RBin OMul x (DImm k))

rangeCell :: Plan -> Cell -> Gen ()
rangeCell p x = do
  k <- gets consumed
  emit [plain (BAssert x (RDD (arg p 0) k))]
  modify' $ \st -> st {consumed = k+1}

bound128 :: Integer
bound128 = 2 ^ (128 :: Int)

-- Both arms constrain the hinted bit against the same half-open bound.
guardLt :: Plan -> Cell -> Integer -> Gen ()
guardLt p x k = do
  bit <- fresh (Instr (BAssert (ap 0) (RBin OMul (ap 0) (DCell (ap 0)))) True [less x k])
  rc <- gets consumed
  emit (skip bit ([push (RBin OAdd x (DImm (-k))), plain (BAssert (ap (-1)) (RDD (arg p 0) rc))]
                 <> fallback p (rc+1)))
  add x (bound128-k) >>= rangeCell p

linear :: Plan -> Cell -> Input -> Input -> Integer -> Gen (Cell, Cell)
linear p n step base limit = do
  s <- load (operand p step)
  t <- load (operand p base)
  guardLt p n limit
  lastIndex <- add n (-1)
  top <- mul s lastIndex >>= flip plus t
  guardLt p top (2 ^ (32 :: Int))
  pure (s, t)

-- Sum a + b*i + c*i*i by evaluating its sixfold numerator in the field.
square :: Plan -> Cell -> Input -> Input -> Integer -> Integer -> Gen ()
square p n step base bias scale = do
  (s,t) <- linear p n step base (((2 ^ (64 :: Int)) - 1) `div` scale + 1)
  a6 <- mul t t >>= flip add bias >>= flip times (6*scale)
  b3 <- mul s t >>= flip times (6*scale)
  c <- mul s s >>= flip times scale
  h <- mul c n >>= flip times 2 >>= flip plus b3
  k <- times c (-3) >>= plus h
  y <- mul k n >>= flip plus a6
  z <- times b3 (-1) >>= plus y
  num <- plus z c >>= flip mul n
  answer <- fresh (Instr (BAssert num (RBin OMul (ap 0) (DImm 6))) True [])
  rc <- gets consumed
  emit (result (pointer p rc) (RImm 0) (RCell answer))

program :: Plan -> Gen ()
program p = do
  let n = arg p (count p)
  emit (skip n (result (pointer p 0) (RImm 0) (RImm 0)))
  case rule p of
    Square a b c d -> square p n a b c d

-- | Move the original program as a unit. The new main enters at word zero.
foldProgram :: Value -> CasmDoc -> Either String CasmDoc
foldProgram claim (CasmDoc fs old) = do
  p <- parseEither parsePlan claim
  f <- case filter ((== target p) . fName) fs of
    [f] -> pure f
    _ -> Left "missing or duplicate entry"
  unless (fParams f == params p && fReturns f == 4 && fEntryStatement f == Just (statement p))
    (Left "entry mismatch")
  let body = reverse (stream (execState (program p) (Build [] 0 0)))
      shift = sizeOf body
      move fn = fn {fEntry = if fName fn == target p then 0 else fEntry fn + shift}
      resolve pc i = case iBody i of
        BCall (DImm 0) True -> plain (BCall (DImm (toInteger (shift + fEntry f - pc))) True)
        _ -> i
      entry = zipWith resolve (scanl (+) 0 (map instrSize body)) body
  pure (CasmDoc (map move fs) (entry <> old))
