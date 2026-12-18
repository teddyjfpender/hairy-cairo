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
import Text.Read (readMaybe)
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Merge (mergeProgram)
import HairyCairo.Opt.O2.Rewrite (sizeOf)

data Input = Param Int | Constant Integer
data Rule
  = Square Input Input Integer Integer
  | Wide Int Int Int
  | Division Input Input Integer
  | Ledger Int Int Integer Integer
  | Merge
  | Recurrence Input Integer Integer Integer
  | SecondOrder Integer Integer Integer Integer Integer
data Plan = Plan {target :: String, statement :: Int, params :: Int, count :: Int, rule :: Rule}

parseInput :: Value -> Parser Input
parseInput = withObject "input" $ \x -> (Param <$> x .: "param") <|> (Constant <$> x .: "constant")

-- Field elements in this plan use canonical decimal text because
-- a certificate can pass through a JSON reader with u64 precision.
fieldValue :: String -> Parser Integer
fieldValue raw
  | length raw <= 76, Just n <- readMaybe raw, n >= 0, n < prime, show n == raw = pure n
  | otherwise = fail "invalid felt252 coefficient"
  where
    prime = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

parsePlan :: Value -> Parser Plan
parsePlan = withObject "fold" $ \o -> do
  kind <- o .: "kind"
  r <- case kind :: String of
    "square" -> do
      scale <- o .: "scale"
      unless (scale > 0) (fail "nonpositive scale")
      Square <$> (o .: "step" >>= parseInput) <*> (o .: "base" >>= parseInput)
             <*> o .: "bias" <*> pure scale
    "ledger" -> Ledger <$> o .: "rounds" <*> o .: "funds" <*> o .: "rate" <*> o .: "fee"
    "merge" -> pure Merge
    "wide" -> Wide <$> o .: "low" <*> o .: "high" <*> o .: "factor"
    "division" -> do
      m <- o .: "modulus"
      unless (m > 0) (fail "zero divisor")
      Division <$> (o .: "step" >>= parseInput) <*> (o .: "base" >>= parseInput) <*> pure m
    "second_order" -> do
      let value k = o .: k >>= fieldValue
      SecondOrder <$> value "first" <*> value "second" <*> value "recent"
                  <*> value "older" <*> value "bias"
    "recurrence" -> do
      m <- o .: "modulus"
      unless (m > 1) (fail "invalid modulus")
      Recurrence <$> (o .: "seed" >>= parseInput) <*> o .: "a" <*> o .: "b" <*> pure m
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

linear :: Plan -> Cell -> Input -> Input -> Integer -> Gen (Cell, Cell, Cell)
linear p n step base limit = do
  s <- load (operand p step)
  t <- load (operand p base)
  guardLt p n limit
  lastIndex <- add n (-1)
  top <- mul s lastIndex >>= flip plus t
  guardLt p top (2 ^ (32 :: Int))
  pure (s, t, top)

-- Sum a + b*i + c*i*i by evaluating its sixfold numerator in the field.
square :: Plan -> Cell -> Input -> Input -> Integer -> Integer -> Gen ()
square p n step base bias scale = do
  (s,t,_) <- linear p n step base (((2 ^ (64 :: Int)) - 1) `div` scale + 1)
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

-- A virtual register is a cell allocated at an offset from the beginning
-- of this iteration. Its AP displacement changes on every push.
type Slot = Int
type Locate = Slot -> Cell

allocate :: (Locate -> Instr) -> Gen Slot
allocate make = do
  k <- gets used
  _ <- fresh (make (\slot -> ap (slot-k)))
  pure k

write :: (Locate -> Res) -> Gen Slot
write expression = allocate (push . expression)

divHint :: Cell -> Value -> Value
divHint x divisor = object ["DivMod" .= object
  ["lhs" .= object ["Deref" .= cellJSON x], "rhs" .= divisor,
   "quotient" .= cellJSON (ap 0), "remainder" .= cellJSON (ap 1)]]

-- Split the whole low sum once. Its quotient needs an additional
-- eight-bit margin to prevent wrapping the split equation modulo PRIME.
wide :: Plan -> Cell -> Int -> Int -> Int -> Gen ()
wide p n low high factor = do
  let lo = arg p low
      hi = arg p high
      b = arg p factor
  guardLt p n (2 ^ (16 :: Int))
  guardLt p lo (bound128 - 2 ^ (16 :: Int) + 1)
  guardLt p hi (2 ^ (7 :: Int))
  guardLt p b (2 ^ (104 :: Int))
  doubled <- times lo 2
  line <- add n (-1) >>= plus doubled
  twice <- mul n line >>= flip mul b
  x <- fresh (Instr (BAssert twice (RBin OMul (ap 0) (DImm 2))) True [])
  q <- fresh (Instr (BAssert (ap 2) (RBin OMul (ap 0) (DImm bound128))) True
              [divHint x (immJSON bound128)])
  r <- fresh (Instr (BAssert x (RBin OAdd (ap 1) (DCell (ap 0)))) True [])
  rc <- gets consumed
  _ <- fresh (Instr (BAssert q (RDD (arg p 0) rc)) True [])
  modify' $ \s -> s {consumed = rc+1}
  rangeCell p r
  add q (bound128 - 2 ^ (120 :: Int)) >>= rangeCell p
  upper <- mul hi b >>= mul n >>= plus q
  k <- gets consumed
  emit (result (pointer p k) (RCell r) (RCell upper))

-- Immediate divisor. The quotient and remainder are four and three
-- cells behind the final AP respectively.
fixedDiv :: Plan -> Int -> Integer -> Int -> [Instr]
fixedDiv p x m offset =
  let ptr = arg p 0
   in [ Instr (BAssert (ap 2) (RBin OMul (ap 0) (DImm m))) True [divHint (ap x) (immJSON m)]
      , Instr (BAssert (ap (x-1)) (RBin OAdd (ap 1) (DCell (ap 0)))) True []
      , Instr (BAssert (ap (-2)) (RDD ptr offset)) True []
      , plain (BAssert (ap (-2)) (RDD ptr (offset+1)))
      , push (RBin OAdd (ap (-2)) (DImm (bound128-m)))
      , plain (BAssert (ap (-1)) (RDD ptr (offset+2)))
      ]

-- Assert x = q*m+r, q and r in u128, r + (2^128-m) in u128.
divide :: Slot -> Slot -> Slot -> Slot -> Int -> Gen (Slot, Slot)
divide x m gap rc k = do
  q <- allocate $ \at ->
    Instr (BAssert (ap 2) (RBin OMul (ap 0) (DCell (at m)))) True
      [divHint (at x) (object ["Deref" .= cellJSON (at m)])]
  r <- allocate $ \at -> Instr (BAssert (at x) (RBin OAdd (ap 1) (DCell (ap 0)))) True []
  _ <- allocate $ \at -> Instr (BAssert (at q) (RDD (at rc) k)) True []
  let constrain value offset = do
        here <- gets used
        emit [plain (BAssert (ap (value-here)) (RDD (ap (rc-here)) offset))]
  constrain r (k+1)
  checked <- write $ \at -> RBin OAdd (at r) (DCell (at gap))
  constrain checked (k+2)
  pure (q,r)

euclid :: [Instr]
euclid =
  let m = 0
      a = 1
      b = 2
      n = 3
      acc = 4
      rc = 5
      bin op i j = write $ \at -> RBin op (at i) (DCell (at j))
      body = do
        neg <- write $ \at -> RBin OMul (at m) (DImm (-1))
        gap <- write $ \at -> RBin OAdd (at neg) (DImm bound128)
        (ka, u) <- divide a m gap rc 0
        (kb, v) <- divide b m gap rc 3
        prev <- write $ \at -> RBin OAdd (at n) (DImm (-1))
        twice <- bin OMul prev n
        tri <- allocate $ \at -> Instr (BAssert (at twice) (RBin OMul (ap 0) (DImm 2))) True []
        rows <- bin OMul tri ka
        cols <- bin OMul n kb
        total <- bin OAdd acc rows >>= flip (bin OAdd) cols
        y <- bin OMul u n >>= flip (bin OAdd) v
        (height, intercept) <- divide y m gap rc 6
        mapM_ (\slot -> write $ \at -> RCell (at slot)) [u,m,intercept,height,total]
        _ <- write $ \at -> RBin OAdd (at rc) (DImm 9)
        pure ()
      code = reverse (stream (execState body (Build [] 6 0)))
   in code <> [plain (BJnz (DImm (negate (toInteger (sizeOf code)))) (ap (n-6)))]

division :: Plan -> Cell -> Input -> Input -> Integer -> Gen ()
division p n step base m = do
  prior <- add n (-1)
  let singleton = [push (operand p base)] <> fixedDiv p (-1) m 0
                  <> result (pointer p 3) (RCell (ap (-6))) (RCell (ap (-6)))
  emit (skip prior singleton)
  (a,b,top) <- linear p n step base (min m (div ((2 ^ (32 :: Int))-1) m) + 1)
  twice <- plus top b >>= flip mul n
  total <- fresh (Instr (BAssert twice (RBin OMul (ap 0) (DImm 2))) True [])
  rc <- gets consumed
  emit [push (RImm m), push (RCell a), push (RCell b), push (RCell n), push (RImm 0), pointer p rc]
  emit euclid
  -- The final frame holds the quotient sum. Recover the residue sum
  -- by subtracting its contribution from the original linear total.
  emit [push (RBin OMul (ap (-2)) (DImm m)),
        Instr (BAssert total (RBin OAdd (ap 0) (DCell (ap (-1))))) True []]
  emit (result (push (RCell (ap (-3)))) (RCell (ap (-6))) (RCell (ap (-4))))

-- Apply a pre-squared map exactly when the next bit is set. Both arms
-- leave the state and the next count in the top two stack slots.
bitCode :: Integer -> Integer -> [Instr]
bitCode a b =
  let setBit = [plain (BAssert (ap (-2)) (RImm 1)),
                push (RBin OMul (ap (-5)) (DImm a)), push (RBin OAdd (ap (-1)) (DImm b)),
                push (RCell (ap (-5)))]
      clear = [push (RCell (ap (-5))), push (RCell (ap (-4))),
               plain (BJump (DImm (2+toInteger (sizeOf setBit))) True)]
   in [ Instr (BAssert (ap 2) (RBin OMul (ap 0) (DImm 2))) True [divHint (ap (-1)) (immJSON 2)]
      , Instr (BAssert (ap (-2)) (RBin OAdd (ap 1) (DCell (ap 0)))) True []
      , Instr (BJnz (DImm (2+toInteger (sizeOf clear))) (ap (-1))) True []
      ] <> clear <> setBit

recurrence :: Plan -> Cell -> Input -> Integer -> Integer -> Integer -> Gen ()
recurrence p n seed a b m = do
  x <- load (operand p seed)
  guardLt p x m
  emit [push (RCell x), push (RCell n)]
  rc <- gets consumed
  loop 1 (mod a m) (mod b m) rc
  where
    loop :: Int -> Integer -> Integer -> Int -> Gen ()
    loop i u v rc = do
      emit (bitCode u v)
      let step = loop (i+1) (mod (u*u) m) (mod (u*v+v) m)
      if mod i 3 /= 0 && i < 32 then step rc else do
        emit (fixedDiv p (-2) m rc)
        let done = result (pointer p (rc+3)) (RImm 0) (RCell (ap (-6)))
        if i == 32 then emit (plain (BAssert (ap (-5)) (RImm 0)) : done)
        else do
          emit (skip (ap (-5)) done)
          emit [push (RCell (ap (-3))), push (RCell (ap (-6)))]
          step (rc+3)

-- Check a dynamic lower bound. If available is smaller, only the
-- wrapped difference fits in the range check segment. A refusal runs
-- the complete original program, starting with the advanced RC pointer.
funded :: Plan -> Cell -> Cell -> Gen ()
funded p available required = do
  let deref x = object ["Deref" .= cellJSON x]
      hint = object ["TestLessThanOrEqual" .= object ["lhs" .= deref required,
              "rhs" .= deref available, "dst" .= cellJSON (ap 0)]]
  gap <- fresh (Instr (BAssert available (RBin OAdd (ap 0) (DCell required))) True [])
  bit <- fresh (Instr (BAssert (ap 0) (RBin OMul (ap 0) (DCell (ap 0)))) True [hint])
  rc <- gets consumed
  emit (skip bit ([push (RBin OAdd gap (DImm bound128)), plain (BAssert (ap (-1)) (RDD (arg p 0) rc))]
                 <> fallback p (rc+1)))
  rangeCell p gap

-- Account contents are private. The final gas token is observable even
-- without automatic withdrawals. Return the unused arena and refund all
-- repeated accesses made by the original program.
ledger :: Plan -> Cell -> Cell -> Cell -> Integer -> Integer -> Gen ()
ledger p n t s rate fee = do
  guardLt p n (2 ^ (16 :: Int))
  guardLt p t (2 ^ (16 :: Int))
  guardLt p s (2 ^ (96 :: Int))
  accepted <- mul n t
  funded p s accepted
  required <- times t rate >>= plus n >>= flip add fee
  funded p s required
  total <- mul n s
  base <- times s 3 >>= plus t
  factor <- fresh (Instr (BAssert base (RBin OAdd (ap 0) (DCell accepted))) True [])
  six <- add n 1 >>= mul n >>= mul factor
  weight <- fresh (Instr (BAssert six (RBin OMul (ap 0) (DImm 6))) True [])
  gas <- times accepted 4 >>= plus n >>= flip times 4050 >>= plus (arg p 2)
  rc <- gets consumed
  emit [pointer p rc, push (RCell (arg p 1)), push (RCell gas), push (RImm 0),
        push (RCell total), push (RCell weight), push (RCell accepted), plain BRet]

program :: Plan -> Gen ()
program p = do
  let n = arg p (count p)
      zero = case rule p of
        Recurrence seed _ _ _ -> operand p seed
        _ -> RImm 0
  case rule p of
    Ledger {} -> pure ()
    _ -> emit (skip n (result (pointer p 0) (RImm 0) zero))
  case rule p of
    Ledger t s rate fee -> ledger p n (arg p t) (arg p s) rate fee
    Merge -> pure ()  -- emitted as a separate recursive routine below
    SecondOrder {} -> pure ()
    Wide lo hi b -> wide p n lo hi b
    Square a b c d -> square p n a b c d
    Division a b m -> division p n a b m
    Recurrence x a b m -> recurrence p n x a b m

-- The result and remaining count end each frame. An earlier result
-- sits exactly one iteration behind, even when the transition needs
-- extra cells to multiply by coefficients or add a bias.
rolling :: Cell -> Integer -> Integer -> Integer -> Integer -> Integer -> [Instr]
rolling n first second recent older bias =
  let weights = length (filter (/= 1) [recent, older])
      pad = weights + fromEnum (bias /= 0)
      prior = -3 - pad
      left = [push (RBin OMul (ap (-1)) (DImm recent)) | recent /= 1]
      right = [push (RBin OMul (ap (prior - length left)) (DImm older)) | older /= 1]
      x = if recent == 1 then -1 else 0
      y = if older == 1 then prior else length left
      sumAt k = push (RBin OAdd (ap (x-k)) (DCell (ap (y-k))))
      dec = push (RBin OAdd (ap (-2-pad)) (DImm (-1)))
      body = left <> right <> if bias == 0
        then [dec, sumAt (weights + 1)]
        else [sumAt weights, dec, push (RBin OAdd (ap (-2)) (DImm bias))]
      ret = plain BRet
   in skip n [push (RImm first), ret] <> [push (RImm first)] <> replicate pad (push (RCell n))
      <> [push (RBin OAdd n (DImm (-1))), push (RImm second)] <> skip (ap (-2)) [ret]
      <> body <> [plain (BJnz (DImm (negate (toInteger (sizeOf body)))) (ap (-2))), ret]

-- | Move the original program as a unit. The new main enters at word zero.
foldProgram :: Value -> CasmDoc -> Either String CasmDoc
foldProgram claim (CasmDoc fs old) = do
  p <- parseEither parsePlan claim
  f <- case filter ((== target p) . fName) fs of
    [f] -> pure f
    _ -> Left "missing or duplicate entry"
  let returns = case rule p of {Ledger {} -> 7; SecondOrder {} -> 1; _ -> 4}
  unless (fParams f == params p && fReturns f == returns && fEntryStatement f == Just (statement p))
    (Left "entry mismatch")
  case rule p of
    Merge -> mergeProgram f (CasmDoc fs old)
    _ -> scalarProgram p f fs old

scalarProgram :: Plan -> Func -> [Func] -> [Instr] -> Either String CasmDoc
scalarProgram p f fs old = do
  let body = case rule p of
        SecondOrder x y a b c -> rolling (arg p 0) x y a b c
        _ -> reverse (stream (execState (program p) (Build [] 0 0)))
      shift = sizeOf body
      move fn = fn {fEntry = if fName fn == target p then 0 else fEntry fn + shift}
      resolve pc i = case iBody i of
        BCall (DImm 0) True -> plain (BCall (DImm (toInteger (shift + fEntry f - pc))) True)
        _ -> i
      entry = zipWith resolve (scanl (+) 0 (map instrSize body)) body
  pure (CasmDoc (map move fs) (entry <> old))
