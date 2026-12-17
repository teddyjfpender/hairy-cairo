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
renderHintDebug h =
  "Core(Core(" <> hintName h <> " { " <> intercalate ", " fields <> " }))"
  where
    fields =
      [n <> ": " <> resDebug r | (n, r) <- hintInputs h]
        <> [n <> ": " <> cellDebug c | (n, c) <- hintOutputs h]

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
  ("WideMul128", [lhs, rhs], [high, low]) ->
    Just (pair high low <> " = divmod(" <> int lhs <> " * " <> int rhs <> ", 2**128)")
  ("DivMod", [lhs, rhs], [quotient, remainder]) ->
    Just (pair quotient remainder <> " = divmod(" <> int lhs <> ", " <> int rhs <> ")")
  _ -> Nothing
  where
    memory c = "memory" <> renderCellRef c
    pair a b = "(" <> memory a <> ", " <> memory b <> ")"
    value = \case
      Deref c -> memory c
      Imm v -> show v
    -- Upstream's @ResOperandAsIntegerFormatter@.
    int = \case
      ResDeref c -> memory c
      ResDoubleDeref c k -> "memory[" <> memory c <> " + " <> show k <> "]"
      ResImm v -> show v
      ResBinOp op a b -> "(" <> memory a <> (if op == OpAdd then " + " else " * ") <> value b <> ") % PRIME"
