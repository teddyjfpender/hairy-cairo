{-# LANGUAGE OverloadedStrings #-}

-- | A replacement for an unsigned sweep-until-clean loop. The caller
-- supplies an arbitrary array. No observations of its contents enter the
-- plan. The checker independently rebuilds and compares the whole template.
module HairyCairo.Opt.O2.Merge (mergeProgram) where

import Control.Monad (unless)
import Data.Aeson (Value, object, (.=))
import Data.List (mapAccumL)
import HairyCairo.Opt.O2.Casm

data Label = Entry | Old | Nonempty | Scan | Inspect | Inversion
           | Sort | Split | Merge | CheckRight | Compare
           | TakeRight | Copy | Write
  deriving stock (Eq)

type Line = (Maybe Label, Instr)

a, f :: Int -> Cell
a = Cell AP
f = Cell FP

cell :: Cell -> Value
cell (Cell r off) = object ["register" .= show r, "offset" .= off]

readAt :: Cell -> Value
readAt c = object ["Deref" .= cell c]

allocate :: Cell -> Value
allocate c = object ["AllocSegment" .= object ["dst" .= cell c]]

half :: Value
half = object ["DivMod" .= object ["lhs" .= readAt (f 0),
  "rhs" .= object ["Immediate" .= ("0x2" :: String)],
  "quotient" .= cell (a 0), "remainder" .= cell (a 1)]]

smaller :: Value
smaller = object ["TestLessThan" .= object ["lhs" .= readAt (a (-1)),
  "rhs" .= readAt (a (-2)), "dst" .= cell (a 0)]]

fixed :: Body -> Line
fixed body = (Nothing, Instr body False [])

push :: Res -> Line
push r = (Nothing, Instr (BAssert (a 0) r) True [])

get :: Cell -> Line
get = push . RCell

inc :: Cell -> Line
inc c = push (RBin OAdd c (DImm 1))

load :: Int -> Line
load k = push (RDD (a k) 0)

store :: Int -> Int -> Line
store x y = fixed (BAssert (a x) (RDD (a y) 0))

diff :: Cell -> Cell -> Line
diff end start = (Nothing, Instr (BAssert end (RBin OAdd (a 0) (DCell start))) True [])

jump, call :: Label -> Line
jump label = (Just label, Instr (BJump (DImm 0) True) False [])
call label = (Just label, Instr (BCall (DImm 0) True) False [])

branch :: Cell -> Label -> Line
branch cond label = (Just label, Instr (BJnz (DImm 0) cond) False [])

ret :: Line
ret = fixed BRet

-- Arguments are rc, low, high. Results are rc, success tag, start, end.
-- FP+0..5 carry n, n-1, q, r, 2q and mid. FP+6..9 survive calls
-- with variable AP change and hold left, endLeft, endRight and output.
blocks :: [(Label, [Line])]
blocks =
  [ (Entry,
      [diff hi lo, branch (f 0) Nonempty, get rc, get lo, get hi, call Old, ret])
    -- Already sorted inputs return a fresh linear copy. At the first
    -- inversion the partial copy can be discarded. The full array is
    -- still intact and the recursive routine receives the advanced RC.
  , (Nonempty,
      [(Nothing, Instr (BAddAp (RImm 1)) False [allocate (a 0)]),
       push (RDD lo 0), store (-1) (-2), get rc, inc lo, inc (f 1)])
  , (Scan,
      [diff hi (a (-2)), branch (a (-1)) Inspect,
       get (a (-4)), push (RImm 0), get (f 1), get (a (-5)), ret])
  , (Inspect,
      [push (RDD (a (-3)) (-1)), load (-4),
       (Just Inversion, Instr (BJnz (DImm 0) (a 0)) True [smaller]),
       diff (a (-2)) (a (-3)), store (-1) (-8), store (-3) (-6),
       inc (a (-8)), inc (a (-8)), inc (a (-8)), jump Scan])
  , (Inversion,
      [diff (a (-2)) (a (-3)), push (RBin OAdd (a (-1)) (DImm (2 ^ (128 :: Int)))),
       store (-1) (-9), inc (a (-9)), get lo, get hi, call Sort, ret])
    -- Internal singleton slices never escape their parent merge.
  , (Sort,
      [diff hi lo, (Nothing, Instr (BAssert (f 0) (RBin OAdd (a 0) (DImm 1))) True []),
       branch (f 1) Split, get rc, push (RImm 0), get lo, get hi, ret])
  , (Split,
      [(Nothing, Instr (BAssert (a 0) (RDD rc 0)) True [half]),
       push (RBin OMul (a 0) (DCell (a 0))),
       push (RBin OMul (f 2) (DImm 2)),
       fixed (BAssert (f 0) (RBin OAdd (f 4) (DCell (f 3)))),
       diff hi (f 2), fixed (BAddAp (RImm 4)),
       inc rc, get lo, get (f 5), call Sort,
       fixed (BAssert (f 6) (RCell (a (-2)))), fixed (BAssert (f 7) (RCell (a (-1)))),
       get (a (-4)), get (f 5), get hi, call Sort,
       (Nothing, Instr (BAssert (f 8) (RCell (a (-1)))) False [allocate (f 9)]),
       get (a (-4)), get (f 6), get (a (-4)), get (f 9)])
    -- Merge frame is rc, left, right, destination. Exactly one input
    -- pointer advances per comparison. Drain the other when one is empty.
  , (Merge,
      [diff (f 7) (a (-3)), branch (a (-1)) CheckRight,
       get (a (-5)), get (f 8), get (a (-5)), get (a (-5)), jump Copy])
  , (CheckRight,
      [diff (f 8) (a (-3)), branch (a (-1)) Compare,
       get (a (-6)), get (f 7), get (a (-7)), get (a (-6)), jump Copy])
  , (Compare,
      [load (-5), load (-5),
       (Just TakeRight, Instr (BJnz (DImm 0) (a 0)) True [smaller]),
       diff (a (-2)) (a (-3)), store (-1) (-10), store (-4) (-7),
       inc (a (-10)), inc (a (-10)), get (a (-10)), inc (a (-10)), jump Merge])
  , (TakeRight,
      [diff (a (-2)) (a (-3)),
       push (RBin OAdd (a (-1)) (DImm (2 ^ (128 :: Int)))),
       store (-1) (-11), store (-4) (-8),
       inc (a (-11)), get (a (-11)), inc (a (-11)), inc (a (-11)), jump Merge])
    -- Copy frame is rc, end, source, destination.
  , (Copy,
      [diff (a (-3)) (a (-2)), branch (a (-1)) Write,
       get (a (-5)), push (RImm 0), get (f 9), get (a (-5)), ret])
  , (Write,
      [load (-3), store (-1) (-3), get (a (-6)), get (a (-6)), inc (a (-6)), inc (a (-6)), jump Copy])
  ]
  where
    rc = f (-5)
    lo = f (-4)
    hi = f (-3)

resolve :: Int -> Either String [Instr]
resolve entry = do
  let layout pc (label, xs) = (pc + sum (map (instrSize . snd) xs), (label, pc))
      (size, labels) = mapAccumL layout 0 blocks
      body = concatMap snd blocks
      line _ (Nothing, i) = Right i
      line pc (Just label, i) = do
        dst <- maybe (Left "missing merge label") Right (lookup label ((Old, size + entry) : labels))
        let rel = DImm (toInteger (dst - pc))
        case iBody i of
          BJump _ True -> pure i {iBody = BJump rel True}
          BCall _ True -> pure i {iBody = BCall rel True}
          BJnz _ c -> pure i {iBody = BJnz rel c}
          _ -> Left "invalid merge label"
  sequence (zipWith line (scanl (+) 0 (map (instrSize . snd) body)) body)

-- | Keep every instruction of the old program and rebase direct calls
-- to the selected routine. Other relative displacements stay identical.
mergeProgram :: Func -> CasmDoc -> Either String CasmDoc
mergeProgram target (CasmDoc fs old) = do
  unless (fParams target == 3 && fReturns target == 4) (Left "merge ABI mismatch")
  body <- resolve (fEntry target)
  let shift = sum (map instrSize body)
      move fn = fn {fEntry = if fName fn == fName target then 0 else fEntry fn + shift}
      patch pc ins = case iBody ins of
        BCall (DImm k) True | toInteger pc + k == toInteger (fEntry target) ->
          ins {iBody = BCall (DImm (negate (toInteger (pc + shift)))) True}
        _ -> ins
      suffix = zipWith patch (scanl (+) 0 (map instrSize old)) old
  pure (CasmDoc (map move fs) (body <> suffix))
