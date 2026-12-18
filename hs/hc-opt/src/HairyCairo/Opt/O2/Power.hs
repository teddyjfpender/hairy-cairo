{-# LANGUAGE OverloadedStrings #-}

-- | Binary powering of unmetered loops over field elements. The producer is
-- untrusted. 'hc-check casm-power' compares the two programs independently.
module HairyCairo.Opt.O2.Power
  ( powerProgram
  , digitCheck
  ) where

import Control.Monad (foldM, forM, forM_, guard, unless, when, zipWithM)
import Control.Monad.Trans.State.Strict (State, get, put, runState)
import Data.Aeson (Value, object, (.=))
import Data.List (find, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm
import HairyCairo.Sierra.Program

-- A row [a_1,..,a_w,c] denotes a_1*x_1 + ... + a_w*x_w + c.
type Row = [Integer]

field :: Integer -> Integer
field n = n `mod` primeP

plus :: Row -> Row -> Row
plus = zipWith (\x y -> field (x + y))

scale :: Integer -> Row -> Row
scale k = map (field . (k *))

basis :: Int -> Int -> Row
basis w i = [if j == i then 1 else 0 | j <- [0 .. w]]

-- Evaluate the body on a symbolic initial frame. The prologue can contain
-- a difference d = i - e, where e is an invariant argument. The checker
-- requires i' - d' = i - d before using e = i - d in the transition.
transition :: Int -> Maybe Int -> [Instr] -> Maybe [Row]
transition w home code = drop (length code) <$> foldM advance [basis w i | i <- [0 .. w - 1]] code
  where
    advance frame (Instr (BAssert dst r) True []) = do
      let readAt (Cell AP i) | i < 0, i >= negate (length frame) = Just (frame !! (length frame + i))
          readAt (Cell FP c) | home == Just c, w >= 2 = Just (plus (basis w (w - 2)) (scale (-1) (basis w (w - 1))))
          readAt _ = Nothing
          literal k = scale k (basis w w)
          operand (DCell c) = readAt c
          operand (DImm k) = pure (literal k)
      result <- case r of
        RBin OAdd (Cell AP 0) b | dst /= ap 0 -> plus <$> readAt dst <*> (scale (-1) <$> operand b)
        RBin OAdd a (DCell (Cell AP 0)) | dst /= ap 0 -> plus <$> readAt dst <*> (scale (-1) <$> readAt a)
        _ | dst /= ap 0 -> Nothing
        RCell c -> readAt c
        RImm k -> pure (literal k)
        RBin OAdd c b -> plus <$> readAt c <*> operand b
        RBin OMul c (DImm k) -> scale k <$> readAt c
        _ -> Nothing
      pure (frame <> [result])
    advance _ _ = Nothing

isFrame :: Instr -> Bool
isFrame (Instr (BAddAp (RImm n)) False []) = n > 0 && n <= 64
isFrame i = isPush i

isPush :: Instr -> Bool
isPush (Instr (BAssert _ r) True []) = case r of RDD _ _ -> False; _ -> True
isPush _ = False

-- int_range_pop_front lowers a range to two scalar cells.
scalarFunction :: Program -> Func -> Bool
scalarFunction prog f = Just (fParams f) == do
  entry <- fEntryStatement f
  fun <- find ((== entry) . fnEntry) (progFunctions prog)
  sum <$> traverse size (fnParamTypes fun)
  where
    decls = Map.fromList [(tdId t, tdLong t) | t <- progTypes prog]
    scalar ty = do
      LongId g [] <- Map.lookup ty decls
      guard (g `elem` ["felt252", "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"])
    size ty = do
      t <- Map.lookup ty decls
      case t of
        LongId "IntRange" [ArgType x] -> scalar x >> pure 2
        _ -> scalar ty >> pure 1

-- The working matrix stores D = M - I. A new bit replaces D by 2D + D²,
-- so only the transitive closure of its initial support needs storage.
type Slot = (Int, Int)

support :: Int -> [Row] -> [Slot]
support w rows = Set.toAscList (close direct)
  where
    direct = Set.fromList [(i, j) | (i, row) <- zip [0 ..] rows, (j, k) <- zip [0 ..] row, k /= 0]
    close s =
      let extra = Set.fromList [(i, j) | (i, k) <- Set.toList s, k < w, (l, j) <- Set.toList s, l == k]
       in if Set.isSubsetOf extra s then s else close (Set.union s extra)

ap :: Int -> Cell
ap = Cell AP

push :: Res -> Instr
push r = Instr (BAssert (ap 0) r) True []

copy :: Int -> Instr
copy i = push (RCell (ap i))

store :: Int -> Integer -> Instr
store off x = Instr (BAssert (ap off) (RImm x)) False []

jnz :: Int -> Int -> Instr
jnz c k = Instr (BJnz (DImm (toInteger k)) (ap c)) False []

jump :: Int -> Instr
jump k = Instr (BJump (DImm (toInteger k)) True) False []

sizeOf :: [Instr] -> Int
sizeOf = sum . map instrSize

-- The loop frame from bottom to top consists of sparse D, the comparison
-- flag, digit index minus 251, the unconsumed quotient, and w state cells.
-- The old entry pushes the initial vector, copied once into this frame.
start :: Int -> Int -> Integer -> [Integer] -> Set.Set Int -> [Instr]
start w counter stride elements live =
  map (push . RImm) elements <> [push (RImm 0), push (RImm (-251)), count]
    <> [if i `Set.member` live then copy (-frame) else push (RImm 0) | i <- [0 .. w - 1]]
  where
    frame = w + length elements + 3
    d = counter - length elements - 2
    count = if stride == -1 then copy d else push (RBin OMul (ap d) (DImm (-1)))

-- Split q into 2*q' + b with a constrained b in {0,1}. k=i-251.
-- Before processing digit i, bad means low i bits > low i bits of P-1.
-- For a zero modulus bit a one sets bad; for a one a zero clears it.
-- The only set bits below the top are 192 and 196. At the top require
-- q'=0, b=1 and bad=0. No primality assumption or range-check buffer.
-- Leaves b, q', 2q', k+59, k+55, their product, bad' on the stack.
digitCheck :: Int -> [Instr]
digitCheck w =
  [ Instr (BAssert (ap 2) (RBin OMul (ap 1) (DImm 2))) True [divByTwo]
  , Instr (BAssert (ap (q - 1)) (RBin OAdd (ap 1) (DCell (ap (-1))))) True []
  , Instr (BJnz (DImm 8) (ap (k - 2))) True []
  , store (bad - 3) 0
  , store (-2) 0
  , store (-3) 1
  , push (RBin OAdd (ap (k - 3)) (DImm 59))
  , push (RBin OAdd (ap (k - 4)) (DImm 55))
  , push (RBin OMul (ap (-2)) (DCell (ap (-1))))
  , jnz (-6) 8
  , jnz (-1) 10
  , push (RImm 0)
  , jump 11
  , store (-6) 1
  , jnz (-1) 5
  , copy (bad - 6)
  , jump 4
  , push (RImm 1)
  ]
  where
    q = -w - 1
    k = q - 1
    bad = k - 1
    cell i = object ["register" .= ("AP" :: String), "offset" .= (i :: Int)]
    divByTwo =
      object
        [ "DivMod" .= object
            [ "lhs" .= object ["Deref" .= cell q]
            , "rhs" .= object ["Immediate" .= ("0x2" :: String)]
            , "quotient" .= cell 1
            , "remainder" .= cell 0
            ]
        ]

-- Arithmetic instructions are an SSA graph with zero/one propagation and
-- common subexpressions. Coordinates are relative to the start of the bit.
data Ref = At !Int | Lit !Integer
  deriving stock (Eq, Ord, Show)

data Build = Build !Int ![Instr] !(Map.Map (Op, Ref, Ref) Ref)

type Emit = State Build

emit :: (Int -> Instr) -> Emit Ref
emit f = do
  Build n code cache <- get
  put (Build (n + 1) (f n : code) cache)
  pure (At n)

operandAt :: Int -> Ref -> DoI
operandAt n (At i) = DCell (ap (i - n))
operandAt _ (Lit k) = DImm k

bin :: Op -> Ref -> Ref -> Emit Ref
bin OAdd x (Lit 0) = pure x
bin OAdd (Lit 0) y = pure y
bin OMul _ (Lit 0) = pure (Lit 0)
bin OMul (Lit 0) _ = pure (Lit 0)
bin OMul x (Lit 1) = pure x
bin OMul (Lit 1) y = pure y
bin op (Lit x) (Lit y) = pure (Lit (field ((case op of OAdd -> (+); OMul -> (*)) x y)))
bin op x y | x > y = bin op y x
bin op x@(At i) y = do
  Build _ _ cache <- get
  case Map.lookup (op, x, y) cache of
    Just z -> pure z
    Nothing -> do
      z <- emit (\n -> push (RBin op (ap (i - n)) (operandAt n y)))
      Build n code m <- get
      put (Build n code (Map.insert (op, x, y) z m))
      pure z
bin op x@(Lit _) y = bin op y x

dot :: [Ref] -> [Ref] -> Emit Ref
dot xs ys = zipWithM (bin OMul) xs ys >>= foldM (bin OAdd) (Lit 0)

writeRef :: Ref -> Emit Ref
writeRef (Lit x) = emit (const (push (RImm x)))
writeRef (At i) = emit (\n -> copy (i - n))

update :: Int -> [Slot] -> [Instr]
update w slots = reverse code
  where
    width = w + 3 + length slots
    dynamic = Map.fromList (zip slots (map At [-width ..]))
    d i j = Map.findWithDefault (Lit 0) (i, j) dynamic
    indices = [0 .. w - 1]
    vec = map At [-w .. -1]
    bit = At 0
    action = do
      d' <- forM slots $ \(i, j) -> do
        prod <- dot [d i k | k <- indices] [d k j | k <- indices]
        twice <- bin OAdd (d i j) (d i j)
        bin OAdd prod twice
      v' <- forM (zip indices vec) $ \(i, v) -> do
        change <- dot [d i k | k <- [0 .. w]] (vec <> [Lit 1])
        delta <- bin OMul bit change
        bin OAdd v delta
      forM_ d' writeRef
      _ <- writeRef (At 6)
      _ <- emit (\n -> push (RBin OAdd (ap (-w - 2 - n)) (DImm 1)))
      _ <- writeRef (At 1)
      forM_ v' writeRef
    (_, Build _ code _) = runState action (Build 7 [] Map.empty)

type Block = [(Int, Instr)]

-- Accept only a straight-line prologue, one pre-test, two identical
-- return blocks and a single backwards test. No source names are inspected.
candidate :: Program -> Func -> Block -> Maybe ([Instr], Value)
candidate prog fn block = do
  guard (scalarFunction prog fn)
  let (prefix, test) = span (isFrame . snd) block
  ((pc, enter@(Instr (BJnz (DImm off) (Cell AP d)) False [])) : rest) <- pure test
  let (exit, fromBody) = span ((< toInteger pc + off) . toInteger . fst) rest
      (body, tailCode) = span (isPush . snd) fromBody
  (cut, _) : _ <- pure body
  (back, Instr (BJnz (DImm target) (Cell AP d')) False []) : end <- pure tailCode
  guard (toInteger cut == toInteger pc + off && toInteger cut == toInteger back + target && d == d')
  guard (map snd exit == map snd end && not (null exit) && snd (last exit) == Instr BRet False [])
  guard (all (isPush . snd) (init exit))
  let required code = do
        chunks <- forM (zip [0 ..] code) $ \(i, (_, inst)) -> do
          cells <- either (const Nothing) Just (instrCells inst)
          pure [-i - off' | Cell AP off' <- cells, i + off' < 0]
        pure (concat chunks)
  rBody <- required body
  rExit <- required (init exit)
  let uses = -d : rExit <> rBody
      w = maximum uses
      frameCell (Instr (BAddAp (RImm n)) _ _) = replicate (fromInteger n) False
      frameCell _ = [True]
      present = reverse (take w (reverse (concatMap (frameCell . snd) prefix)))
      home = case reverse prefix of
        (_, Instr (BAssert (Cell AP (-1)) (RBin OAdd (Cell AP 0) (DCell (Cell FP c)))) True []) : _
          | d == -1, w >= 2 -> Just c
        _ -> Nothing
  guard (d < 0 && w > 0 && w <= 12 && length present == w)
  trans <- transition w home (map snd body)
  let close active =
        let needs = Set.fromList [j | i <- Set.toList active, (j, k) <- zip [0..] (take w (trans !! i)), k /= 0]
         in if Set.isSubsetOf needs active then active else close (Set.union needs active)
      live = close (Set.fromList (map (w -) uses))
      change row i
        | Set.member i live = plus row (scale (-1) (basis w i))
        | otherwise = replicate (w + 1) 0
      delta = zipWith change trans [0 ..]
      ctr = delta !! (w + d)
  guard (all (present !!) (Set.toList live))
  guard (all (== 0) (take w ctr) && last ctr `elem` [1, primeP - 1])
  let stride = if last ctr == 1 then 1 else -1
      slots = support w delta
      initCode = start w d stride [delta !! i !! j | (i, j) <- slots] live
      bit = digitCheck w
      arithmetic = update w slots
      steps = bit <> arithmetic
      loop = steps <> [jnz (-w - 1) (-sizeOf steps)]
      new = map snd prefix <> [enter] <> map snd exit <> initCode <> loop <> map snd exit
      cert = object
        [ "function" .= fName fn, "width" .= w, "counter" .= d, "stride" .= stride
        , "live" .= Set.toAscList live
        , "slots" .= [[i, j] | (i, j) <- slots]
        , "update_instructions" .= length arithmetic
        ]
  guard (length arithmetic <= 1024)
  pure (new, cert)

-- | Keep all untouched functions, relocating direct calls by entry.
-- An indirect edge, a cross-function jump or a reference to a constant
-- segment invalidates the entire plan.
powerProgram :: Program -> CasmDoc -> Either String (CasmDoc, Value)
powerProgram prog (CasmDoc fs ins) = do
  when (any ((== "GasBuiltin") . longGeneric . tdLong) (progTypes prog)) (Left "metered Sierra")
  let pcs = scanl (+) 0 (map instrSize ins)
      ordered = sortOn fEntry fs
      ends = drop 1 (map fEntry ordered) <> [last pcs]
      blocks = zipWith (\f stop -> (f, [(pc, i) | (pc, i) <- zip pcs ins, pc >= fEntry f, pc < stop])) ordered ends
      plans = [(f, b, candidate prog f b) | (f, b) <- blocks]
      changes = mapMaybe (\(_, _, r) -> snd <$> r) plans
      sizes = [maybe (sizeOf (map snd b)) (sizeOf . fst) r | (_, b, r) <- plans]
      entries = Map.fromList (zip (map fEntry ordered) (scanl (+) 0 sizes))
      entry pc = maybe (Left ("call to non-entry pc " <> show pc)) Right (Map.lookup pc entries)
  when (null changes) (Left "no pure affine counter loop")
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
  pure (CasmDoc fns code, object ["format" .= ("hc-cert/casm-power/v1" :: String), "loops" .= changes])
