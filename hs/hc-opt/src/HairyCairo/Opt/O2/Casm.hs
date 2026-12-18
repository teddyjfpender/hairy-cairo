{-# LANGUAGE OverloadedStrings #-}

-- | The CASM intermediate form of the O2 pilot (bench/o2/README.md, docs/spec/07-optimiser.o2-addendum.md).
--
-- The input is the JSON @o2-run casm@ writes (@"format": "o2-casm/v0"@): one object per
-- instruction, with operands and hints in @cairo-lang-casm@ 2.19.6's own serde shape. Hints stay
-- opaque JSON; only their cell references are rewritten ('mapHintCells').
module HairyCairo.Opt.O2.Casm
  ( Reg (..)
  , Cell (..)
  , DoI (..)
  , Op (..)
  , Res (..)
  , Body (..)
  , Instr (..)
  , CasmDoc (..)
  , Func (..)
  , primeP
  , instrSize
  , decodeDoc
  , encodeDoc
  , instrText
  , mapHintCells
  , HintRef (..)
  , instrCells
  , parseCell
  , parseRes
  ) where

import Control.Monad (unless)
import Data.Aeson (Value (..), object, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.Text as T
import Data.Scientific (toBoundedInteger)
import qualified Data.Vector as V
import Numeric (readHex, showHex)

-- | The Starknet field prime.
primeP :: Integer
primeP = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

data Reg = AP | FP
  deriving stock (Eq, Ord, Show)

data Cell = Cell !Reg !Int
  deriving stock (Eq, Ord, Show)

-- | @DerefOrImmediate@.
data DoI = DCell !Cell | DImm !Integer
  deriving stock (Eq, Show)

data Op = OAdd | OMul
  deriving stock (Eq, Ord, Show)

-- | @ResOperand@.
data Res = RCell !Cell | RDD !Cell !Int | RImm !Integer | RBin !Op !Cell !DoI
  deriving stock (Eq, Show)

data Body
  = BAssert !Cell !Res
  | BJump !DoI !Bool
  | BJnz !DoI !Cell
  | BCall !DoI !Bool
  | BRet
  | BAddAp !Res
  deriving stock (Eq, Show)

data Instr = Instr {iBody :: !Body, iIncAp :: !Bool, iHints :: ![Value]}
  deriving stock (Eq, Show)

-- | A function: name, entry offset in words, parameter and return cells (upstream type sizes).
data Func = Func {fName :: !String, fEntry :: !Int, fParams :: !Int, fReturns :: !Int, fEntryStatement :: !(Maybe Int)}
  deriving stock (Eq, Show)

-- | A CASM program: functions and instructions in order.
data CasmDoc = CasmDoc {docFunctions :: ![Func], docInstrs :: ![Instr]}
  deriving stock (Eq, Show)

-- | Words the instruction occupies (upstream @op_size@).
instrSize :: Instr -> Int
instrSize i = case iBody i of
  BAssert _ r -> 1 + resImm r
  BJump t _ -> doiSize t
  BJnz t _ -> doiSize t
  BCall t _ -> doiSize t
  BRet -> 1
  BAddAp r -> 1 + resImm r
  where
    resImm = \case
      RImm _ -> 1
      RBin _ _ (DImm _) -> 1
      _ -> 0
    doiSize = \case
      DCell _ -> 1
      DImm _ -> 2

-- * JSON

type P a = Either String a

field :: String -> Value -> P Value
field k (Object o) = maybe (Left ("missing field " <> k)) Right (KeyMap.lookup (Key.fromString k) o)
field k _ = Left ("object expected for " <> k)

single :: Value -> P (String, Value)
single (Object o) = case KeyMap.toList o of
  [(k, v)] -> Right (Key.toString k, v)
  _ -> Left "single-key object expected"
single _ = Left "object expected"

int :: Value -> P Int
int (Number n) = maybe (Left "int expected") Right (toBoundedInteger n)
int _ = Left "int expected"

bool :: Value -> P Bool
bool (Bool b) = Right b
bool _ = Left "bool expected"

parseHex :: Value -> P Integer
parseHex (String t) = case T.unpack t of
  '-' : '0' : 'x' : ds -> negate <$> hex ds
  '0' : 'x' : ds -> hex ds
  s -> Left ("hex immediate expected: " <> s)
  where
    hex ds = case readHex ds of
      [(v, "")] -> Right v
      _ -> Left ("bad hex " <> ds)
parseHex _ = Left "hex string expected"

showHexI :: Integer -> Value
showHexI v
  | v < 0 = String (T.pack ("-0x" <> showHex (negate v) ""))
  | otherwise = String (T.pack ("0x" <> showHex v ""))

isCellObj :: Value -> Bool
isCellObj (Object o) = KeyMap.size o == 2 && KeyMap.member "register" o && KeyMap.member "offset" o
isCellObj _ = False

parseCell :: Value -> P Cell
parseCell v = do
  r <- field "register" v
  off <- int =<< field "offset" v
  reg <- case r of
    String "AP" -> Right AP
    String "FP" -> Right FP
    _ -> Left "register expected"
  pure (Cell reg off)

cellJ :: Cell -> Value
cellJ (Cell r off) = object ["register" .= (case r of AP -> "AP" :: String; FP -> "FP"), "offset" .= off]

parseDoI :: Value -> P DoI
parseDoI v =
  single v >>= \case
    ("Deref", c) -> DCell <$> parseCell c
    ("Immediate", x) -> DImm <$> parseHex x
    (k, _) -> Left ("DerefOrImmediate: " <> k)

doiJ :: DoI -> Value
doiJ = \case
  DCell c -> object ["Deref" .= cellJ c]
  DImm x -> object ["Immediate" .= showHexI x]

parseRes :: Value -> P Res
parseRes v =
  single v >>= \case
    ("Deref", c) -> RCell <$> parseCell c
    ("DoubleDeref", Array xs) | [c, k] <- V.toList xs -> RDD <$> parseCell c <*> int k
    ("Immediate", x) -> RImm <$> parseHex x
    ("BinOp", b) -> do
      op <- field "op" b >>= \case
        String "Add" -> Right OAdd
        String "Mul" -> Right OMul
        _ -> Left "op"
      RBin op <$> (parseCell =<< field "a" b) <*> (parseDoI =<< field "b" b)
    (k, _) -> Left ("ResOperand: " <> k)

resJ :: Res -> Value
resJ = \case
  RCell c -> object ["Deref" .= cellJ c]
  RDD c k -> object ["DoubleDeref" .= [cellJ c, Number (fromIntegral k)]]
  RImm x -> object ["Immediate" .= showHexI x]
  RBin op a b -> object ["BinOp" .= object ["op" .= (case op of OAdd -> "Add" :: String; OMul -> "Mul"), "a" .= cellJ a, "b" .= doiJ b]]

parseInstr :: Value -> P Instr
parseInstr v = do
  b <- field "body" v
  body <-
    single b >>= \case
      ("AssertEq", x) -> BAssert <$> (parseCell =<< field "a" x) <*> (parseRes =<< field "b" x)
      ("Jump", x) -> BJump <$> (parseDoI =<< field "target" x) <*> (bool =<< field "relative" x)
      ("Jnz", x) -> BJnz <$> (parseDoI =<< field "jump_offset" x) <*> (parseCell =<< field "condition" x)
      ("Call", x) -> BCall <$> (parseDoI =<< field "target" x) <*> (bool =<< field "relative" x)
      ("Ret", _) -> pure BRet
      ("AddAp", x) -> BAddAp <$> parseRes x
      (k, _) -> Left ("instruction: " <> k)
  inc <- bool =<< field "inc_ap" v
  hs <- field "hints" v >>= \case
    Array xs -> pure (V.toList xs)
    _ -> Left "hints"
  pure (Instr body inc hs)

bodyJ :: Body -> Value
bodyJ = \case
  BAssert a r -> object ["AssertEq" .= object ["a" .= cellJ a, "b" .= resJ r]]
  BJump t rel -> object ["Jump" .= object ["target" .= doiJ t, "relative" .= rel]]
  BJnz t c -> object ["Jnz" .= object ["jump_offset" .= doiJ t, "condition" .= cellJ c]]
  BCall t rel -> object ["Call" .= object ["target" .= doiJ t, "relative" .= rel]]
  BRet -> object ["Ret" .= object []]
  BAddAp r -> object ["AddAp" .= resJ r]

-- | Reads an @o2-casm/v0@ document.
decodeDoc :: Value -> P CasmDoc
decodeDoc v = do
  fmt <- field "format" v
  unless (fmt == String "o2-casm/v0") (Left "format o2-casm/v0 expected")
  fs <- field "functions" v >>= \case
    Array xs -> traverse (\f -> Func <$> (str =<< field "name" f) <*> (int =<< field "entry" f) <*> (int =<< field "params" f) <*> (int =<< field "returns" f) <*> pure (either (const Nothing) Just (int =<< field "entry_statement" f))) (V.toList xs)
    _ -> Left "functions"
  is <- field "instructions" v >>= \case
    Array xs -> traverse parseInstr (V.toList xs)
    _ -> Left "instructions"
  pure (CasmDoc fs is)
  where
    str (String t) = Right (T.unpack t)
    str _ = Left "string"

-- | Writes an @o2-casm/v0@ document (with pcs and upstream-style text for reading).
encodeDoc :: String -> CasmDoc -> Value
encodeDoc producer (CasmDoc fs is) =
  object
    [ "format" .= ("o2-casm/v0" :: String)
    , "producer" .= producer
    , "code_size" .= sum (map instrSize is)
    , "functions" .= [object (["name" .= n, "entry" .= e, "params" .= a, "returns" .= r] <> maybe [] (\x -> ["entry_statement" .= x]) st) | Func n e a r st <- fs]
    , "instructions" .= zipWith instrJ (scanl (+) 0 (map instrSize is)) is
    ]
  where
    instrJ pc i =
      object ["pc" .= pc, "body" .= bodyJ (iBody i), "inc_ap" .= iIncAp i, "hints" .= iHints i, "text" .= instrText i]

-- | Upstream's textual form (without hints).
instrText :: Instr -> String
instrText i = body <> (if iIncAp i then ", ap++" else "")
  where
    c (Cell rg off) = "[" <> (case rg of AP -> "ap"; FP -> "fp") <> " + " <> show off <> "]"
    d = \case DCell x -> c x; DImm x -> show x
    r = \case
      RCell x -> c x
      RDD x k -> "[" <> c x <> " + " <> show k <> "]"
      RImm x -> show x
      RBin op a b -> c a <> (case op of OAdd -> " + "; OMul -> " * ") <> d b
    body = case iBody i of
      BAssert a x -> c a <> " = " <> r x
      BJump t rel -> "jmp " <> (if rel then "rel " else "abs ") <> d t
      BJnz t x -> "jmp rel " <> d t <> " if " <> c x <> " != 0"
      BCall t rel -> "call " <> (if rel then "rel " else "abs ") <> d t
      BRet -> "ret"
      BAddAp x -> "ap += " <> r x

-- | A rewritten hint operand: a cell, or (only where the hint takes a @ResOperand@ or
-- @DerefOrImmediate@) an immediate.
data HintRef = HCell !Cell | HImm !Integer

-- | Rewrites every cell reference of a hint. A @{"Deref": cell}@ may become an immediate; a bare
-- cell (a hint output or a @DoubleDeref@ base) must stay a cell.
mapHintCells :: (Cell -> P HintRef) -> Value -> P Value
mapHintCells f = go
  where
    go v@(Object o)
      | isCellObj v = parseCell v >>= f >>= \case
          HCell c -> pure (cellJ c)
          HImm _ -> Left "a hint cell that must stay a cell would become an immediate"
      | [(k, c)] <- KeyMap.toList o
      , Key.toString k == "Deref"
      , isCellObj c =
          parseCell c >>= f >>= \case
            HCell c' -> pure (object ["Deref" .= cellJ c'])
            HImm x -> pure (object ["Immediate" .= showHexI x])
      | otherwise = Object <$> traverse go o
    go (Array xs) = Array <$> traverse go xs
    go v = pure v

-- | Every cell an instruction or its hints mention (for liveness).
instrCells :: Instr -> P [Cell]
instrCells i = do
  hs <- concat <$> traverse hintCells (iHints i)
  pure (bodyCells (iBody i) <> hs)
  where
    res = \case
      RCell c -> [c]
      RDD c _ -> [c]
      RImm _ -> []
      RBin _ a b -> a : doi b
    doi = \case DCell c -> [c]; DImm _ -> []
    bodyCells = \case
      BAssert a r -> a : res r
      BJump t _ -> doi t
      BJnz t c -> c : doi t
      BCall t _ -> doi t
      BRet -> []
      BAddAp r -> res r
    hintCells v = collect v
    collect v@(Object o)
      | isCellObj v = (: []) <$> parseCell v
      | otherwise = concat <$> traverse collect (KeyMap.elems o)
    collect (Array xs) = concat <$> traverse collect (V.toList xs)
    collect _ = pure []
