{-# LANGUAGE OverloadedStrings #-}

-- | A small CASM interpreter for the O2 tests: field arithmetic, write-once memory with
-- deduction, ap/fp, relative jumps, calls, and the hints upstream emits in the test fixtures
-- (TestLessThan, TestLessThanOrEqual, DivMod, AllocSegment). Builtin segments are plain memory:
-- range checks are not enforced (both programs are run alike, and only their results compared).
--
-- It is test code, independent of the O2 transformation: it only shares the CASM data types.
module CasmVm
  ( Outcome (..)
  , runMain
  ) where

import Data.Aeson (Value (..))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.Aeson.Key as Key
import qualified Data.Map.Strict as Map
import HairyCairo.Opt.O2.Casm

data Outcome = Outcome {oReturn :: [Integer], oSteps :: Int}
  deriving stock (Eq, Show)

data St = St {sMem :: !(Map.Map Integer Integer), sAp :: !Integer, sFp :: !Integer, sPc :: !Integer, sSteps :: !Int, sSeg :: !Integer}

norm :: Integer -> Integer
norm x = x `mod` primeP

-- | Runs the named function with the given argument cells; returns its return cells.
runMain :: CasmDoc -> String -> [Integer] -> Either String Outcome
runMain doc name args = do
  f <- case [x | x <- docFunctions doc, fName x == name] of
    x : _ -> Right x
    [] -> Left ("no function " <> name)
  let pcs = scanl (+) 0 (map instrSize (docInstrs doc))
      code = Map.fromList (zip (map toInteger pcs) (docInstrs doc))
      base = 2 ^ (100 :: Int)
      sentinel = -1
      frame = zip [base ..] (args <> [0, sentinel])
      start = base + toInteger (length args) + 2
      st0 = St (Map.fromList [(a, norm v) | (a, v) <- frame]) start start (toInteger (fEntry f)) 0 (2 ^ (140 :: Int))
  final <- loop code st0
  pure (Outcome [Map.findWithDefault 0 a (sMem final) | a <- [sAp final - toInteger (fReturns f) .. sAp final - 1]] (sSteps final))
  where
    loop code st
      | sSteps st > 2000000 = Left "step limit"
      | sPc st == norm (-1) = Right st
      | otherwise = case Map.lookup (sPc st) code of
          Nothing -> Left ("pc " <> show (sPc st) <> " is not an instruction")
          Just i -> do
            st1 <- foldl (\acc h -> acc >>= hint h) (Right st) (iHints i)
            st2 <- exec i st1
            loop code st2 {sSteps = sSteps st2 + 1}

addr :: St -> Cell -> Integer
addr st (Cell AP k) = sAp st + toInteger k
addr st (Cell FP k) = sFp st + toInteger k

rd :: St -> Integer -> Maybe Integer
rd st a = Map.lookup a (sMem st)

wr :: Integer -> Integer -> St -> Either String St
wr a v st = case rd st a of
  Just old | old /= norm v -> Left ("assertion failed at address " <> show a)
  _ -> Right st {sMem = Map.insert a (norm v) (sMem st)}

cellV :: St -> Cell -> Maybe Integer
cellV st = rd st . addr st

resV :: St -> Res -> Maybe Integer
resV st = \case
  RCell c -> cellV st c
  RDD c k -> cellV st c >>= \p -> rd st (p + toInteger k)
  RImm v -> Just (norm v)
  RBin op a b -> do
    x <- cellV st a
    y <- case b of DCell c -> cellV st c; DImm v -> Just (norm v)
    pure (norm (case op of OAdd -> x + y; OMul -> x * y))

exec :: Instr -> St -> Either String St
exec i st = do
  let size = toInteger (instrSize i)
      inc s = if iIncAp i then s {sAp = sAp s + 1} else s
      doiV = \case DCell c -> maybe (Left "unknown jump operand") Right (cellV st c); DImm v -> Right v
  case iBody i of
    BAssert a r -> do
      st' <- assertEq st a r
      pure (inc st' {sPc = sPc st + size})
    BJump t True -> doiV t >>= \k -> pure (inc st {sPc = sPc st + k})
    BJnz t c -> do
      v <- maybe (Left "jnz on unknown cell") Right (cellV st c)
      k <- doiV t
      pure (inc st {sPc = if v /= 0 then sPc st + k else sPc st + size})
    BCall t True -> do
      k <- doiV t
      st' <- wr (sAp st) (sFp st) st >>= wr (sAp st + 1) (sPc st + size)
      pure st' {sAp = sAp st + 2, sFp = sAp st + 2, sPc = sPc st + k}
    BRet -> do
      pc <- maybe (Left "ret without return pc") Right (rd st (sFp st - 1))
      fp <- maybe (Left "ret without saved fp") Right (rd st (sFp st - 2))
      pure st {sPc = pc, sFp = fp}
    BAddAp (RImm k) -> pure st {sAp = sAp st + k, sPc = sPc st + size}
    _ -> Left "unsupported instruction"

-- | @dst = res@ with deduction of one unknown cell.
assertEq :: St -> Cell -> Res -> Either String St
assertEq st a r = case (cellV st a, resV st r) of
  (Just x, Just y) -> if x == y then Right st else Left "assertion failed"
  (Nothing, Just y) -> wr (addr st a) y st
  (Just x, Nothing) -> case r of
    RCell c -> wr (addr st c) x st
    RDD c k -> maybe (Left "double deref through an unknown cell") (\p -> wr (p + toInteger k) x st) (cellV st c)
    RBin op b c -> do
      let other = case c of DCell cc -> cellV st cc; DImm v -> Just (norm v)
      case (cellV st b, other, c) of
        (Nothing, Just y, _) -> wr (addr st b) (solve op x y) st
        (Just y, Nothing, DCell cc) -> wr (addr st cc) (solve op x y) st
        _ -> Left "two unknowns"
    RImm _ -> Left "unreachable"
  (Nothing, Nothing) -> Left "assertion with no known side"
  where
    solve OAdd x y = norm (x - y)
    solve OMul x y = norm (x * inv y)
    inv y = pow y (primeP - 2)
    pow _ 0 = 1
    pow b k
      | even k = let h = pow b (k `div` 2) in norm (h * h)
      | otherwise = norm (b * pow b (k - 1))

hint :: Value -> St -> Either String St
hint (Object o) st = case KeyMap.toList o of
  [(k, Object b)] -> case Key.toString k of
    "TestLessThan" -> cmp (<) b
    "TestLessThanOrEqual" -> cmp (<=) b
    "DivMod" -> do
      x <- res b "lhs"
      y <- res b "rhs"
      q <- cell b "quotient"
      r <- cell b "remainder"
      let (qq, rr) = x `divMod` y
      wr (addr st q) qq st >>= wr (addr st r) rr
    "AllocSegment" -> do
      d <- cell b "dst"
      st' <- wr (addr st d) (sSeg st) st
      pure st' {sSeg = sSeg st + 2 ^ (40 :: Int)}
    other -> Left ("unsupported hint " <> other)
  _ -> Left "hint shape"
  where
    field b k = maybe (Left ("hint field " <> k)) Right (KeyMap.lookup (Key.fromString k) b)
    res b k = field b k >>= parseRes >>= \r -> maybe (Left "hint reads an unknown cell") Right (resV st r)
    cell b k = field b k >>= parseCell
    cmp f b = do
      x <- res b "lhs"
      y <- res b "rhs"
      d <- cell b "dst"
      wr (addr st d) (if f x y then 1 else 0) st
hint _ _ = Left "hint shape"
