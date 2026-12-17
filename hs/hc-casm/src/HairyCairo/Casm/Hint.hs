-- | Hints: prover-supplied values attached to an instruction. Kept structured (name, named inputs,
-- named output cells) so a certificate can say which cells a hint writes and which assertions
-- constrain them (@docs/spec/04-certificates.md@ §4.4, forgery class F-HINT).
--
-- Both of upstream's renderings are reproduced so that the CASM artifact matches the oracle's
-- field for field: 'renderHintDebug' is Rust's @Debug@ of @Hint::Core(CoreHintBase::Core(..))@
-- (the artifact's @hints@), and 'renderHintPython' is @PythonicHint::get_pythonic_hint@
-- (@cairo-lang-casm-2.19.6/src/hints/mod.rs@), which prefixes the instruction's @text@.
module HairyCairo.Casm.Hint
  ( Hint (..)
  , hintOutputCells
  , renderHintDebug
  , renderHintPython
  , renderHintText
  ) where

import Data.List (intercalate)
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand

-- | A core hint, e.g. @TestLessThan { lhs, rhs } into { dst }@. For every hint this compiler
-- emits, upstream's field order is the inputs followed by the outputs.
data Hint = Hint
  { hintName :: !String
  , hintInputs :: ![(String, ResOperand)]
  , hintOutputs :: ![(String, CellRef)]
  }
  deriving stock (Eq, Show)

-- | The cells a hint writes.
hintOutputCells :: Hint -> [CellRef]
hintOutputCells = map snd . hintOutputs

-- | Rust's @Debug@ rendering, e.g.
-- @Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))@.
renderHintDebug :: Hint -> String
renderHintDebug h
  | hintName h `elem` starknetHints = "Starknet(" <> body <> ")"
  | otherwise = "Core(Core(" <> body <> "))"
  where
    body = hintName h <> " { " <> intercalate ", " fields <> " }"
    fields =
      [n <> ": " <> resDebug r | (n, r) <- hintInputs h]
        <> [n <> ": " <> cellDebug c | (n, c) <- hintOutputs h]

-- | Hints of upstream's @StarknetHint@ (the rest are @CoreHint@s).
starknetHints :: [String]
starknetHints = ["SystemCall"]

cellDebug :: CellRef -> String
cellDebug (CellRef r k) =
  "CellRef { register: " <> (if r == Ap then "AP" else "FP") <> ", offset: " <> show k <> " }"

derefOrImmDebug :: DerefOrImm -> String
derefOrImmDebug = \case
  Deref c -> "Deref(" <> cellDebug c <> ")"
  Imm v -> "Immediate(BigIntAsHex { value: " <> show v <> " })"

resDebug :: ResOperand -> String
resDebug = \case
  ResDeref c -> derefOrImmDebug (Deref c)
  ResDoubleDeref c k -> "DoubleDeref(" <> cellDebug c <> ", " <> show k <> ")"
  ResImm v -> derefOrImmDebug (Imm v)
  ResBinOp op a b ->
    "BinOp(BinOpOperand { op: " <> (if op == OpAdd then "Add" else "Mul") <> ", a: " <> cellDebug a
      <> ", b: " <> derefOrImmDebug b <> " })"

-- | Upstream's Python rendering, or 'Nothing' for a hint this module does not know.
renderHintPython :: Hint -> Maybe String
renderHintPython h = case (hintName h, map snd (hintInputs h), map snd (hintOutputs h)) of
  ("AllocSegment", [], [dst]) -> Just (memory dst <> " = segments.add()")
  ("TestLessThan", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> int lhs <> " < " <> int rhs)
  ("TestLessThanOrEqual", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> int lhs <> " <= " <> int rhs)
  ("TestLessThanOrEqualAddress", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> address lhs <> " <= " <> address rhs)
  ("WideMul128", [lhs, rhs], [high, low]) ->
    Just (pair high low <> " = divmod(" <> int lhs <> " * " <> int rhs <> ", 2**128)")
  ("DivMod", [lhs, rhs], [quotient, remainder]) ->
    Just (pair quotient remainder <> " = divmod(" <> int lhs <> ", " <> int rhs <> ")")
  ("Uint256DivMod", [d0, d1, v0, v1], [q0, q1, r0, r1]) ->
    Just . block $
      [ "dividend = " <> int d0 <> " + " <> int d1 <> " * 2**128"
      , "divisor = " <> int v0 <> " + " <> int v1 <> " * 2**128"
      , "quotient, remainder = divmod(dividend, divisor)"
      , memory q0 <> " = quotient & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q1 <> " = quotient >> 128"
      , memory r0 <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory r1 <> " = remainder >> 128"
      ]
  ("Uint512DivModByUint256", [d0, d1, d2, d3, v0, v1], [q0, q1, q2, q3, r0, r1]) ->
    Just . block $
      [ "dividend = " <> int d0 <> " + " <> int d1 <> " * 2**128 + " <> int d2 <> " * 2**256 + " <> int d3 <> " * 2**384"
      , "divisor = " <> int v0 <> " + " <> int v1 <> " * 2**128"
      , "quotient, remainder = divmod(dividend, divisor)"
      , memory q0 <> " = quotient & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q1 <> " = (quotient >> 128) & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q2 <> " = (quotient >> 256) & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q3 <> " = quotient >> 384"
      , memory r0 <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory r1 <> " = remainder >> 128"
      ]
  ("SquareRoot", [v], [dst]) -> Just (block ["import math", memory dst <> " = math.isqrt(" <> int v <> ")"])
  ("Uint256SquareRoot", [lo, hi], [s0, s1, rl, rh, ge]) ->
    Just . block $
      [ "import math;"
      , "value = " <> int lo <> " + " <> int hi <> " * 2**128"
      , "root = math.isqrt(value)"
      , "remainder = value - root ** 2"
      , memory s0 <> " = root & 0xFFFFFFFFFFFFFFFF"
      , memory s1 <> " = root >> 64"
      , memory rl <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory rh <> " = remainder >> 128"
      , memory ge <> " = root * 2 - remainder >= 2**128"
      ]
  ("SystemCall", [system], []) -> Just ("syscall_handler.syscall(syscall_ptr=" <> address system <> ")")
  ("RandomEcPoint", [], [x, y]) ->
    Just . block $
      [ "from starkware.crypto.signature.signature import ALPHA, BETA, FIELD_PRIME"
      , "from starkware.python.math_utils import random_ec_point"
      , pair x y <> " = random_ec_point(FIELD_PRIME, ALPHA, BETA)"
      ]
  ("AllocConstantSize", [size], [dst]) ->
    Just . block $
      [ "if '__boxed_segment' not in globals():"
      , "    __boxed_segment = segments.add()"
      , memory dst <> " = __boxed_segment"
      , "__boxed_segment += " <> int size
      ]
  ("LinearSplit", [v, sc, mx], [x, y]) ->
    Just . block $
      [ "(value, scalar) = (" <> int v <> ", " <> int sc <> ")"
      , "x = min(value // scalar, " <> int mx <> ")"
      , "y = value - x * scalar"
      , memory x <> " = x"
      , memory y <> " = y"
      ]
  _ -> Nothing
  where
    -- Upstream's @formatdoc!@ blocks start with an empty line and end with a newline.
    block ls = concatMap ("\n" <>) ls <> "\n"
    memory c = "memory" <> renderCellRef c
    pair a b = "(" <> memory a <> ", " <> memory b <> ")"
    value = \case
      Deref c -> memory c
      Imm v -> show v
    -- Upstream's @ResOperandAsAddressFormatter@.
    address = \case
      ResDeref c -> memory c
      ResDoubleDeref c k -> "memory[" <> memory c <> " + " <> show k <> "]"
      ResImm v -> show v
      ResBinOp op a b -> memory a <> (if op == OpAdd then " + " else " * ") <> value b
    -- Upstream's @ResOperandAsIntegerFormatter@.
    int = \case
      ResDeref c -> memory c
      ResDoubleDeref c k -> "memory[" <> memory c <> " + " <> show k <> "]"
      ResImm v -> show v
      ResBinOp op a b -> "(" <> memory a <> (if op == OpAdd then " + " else " * ") <> value b <> ") % PRIME"

-- | A hint as upstream's @Instruction@ @Display@ prints it before the instruction: a hint whose
-- Python starts with a newline is wrapped without the padding spaces.
renderHintText :: Hint -> Maybe String
renderHintText h = wrap <$> renderHintPython h
  where
    wrap p@('\n' : _) = "%{" <> p <> "%}\n"
    wrap p = "%{ " <> p <> " %}\n"
