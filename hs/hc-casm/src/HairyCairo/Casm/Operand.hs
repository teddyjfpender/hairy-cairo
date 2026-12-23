-- | Operands of assembly-level CASM instructions. Mirrors upstream
-- @cairo-lang-casm-2.22.0/src/operand.rs@ (cited, not copied).
module HairyCairo.Casm.Operand
  ( CellRef (..)
  , DerefOrImm (..)
  , Operation (..)
  , ResOperand (..)
  , ap
  , fp
  , renderCellRef
  , renderDerefOrImm
  , renderResOperand
  ) where

import Data.Int (Int16)
import HairyCairo.Casm.Instruction (Register (..))

-- | @[ap + k]@ or @[fp + k]@.
data CellRef = CellRef
  { cellRegister :: !Register
  , cellOffset :: !Int16
  }
  deriving stock (Eq, Ord, Show)

-- | @[ap + k]@.
ap :: Int16 -> CellRef
ap = CellRef Ap

-- | @[fp + k]@.
fp :: Int16 -> CellRef
fp = CellRef Fp

-- | A memory cell or an immediate. Immediates are kept as upstream keeps them: unreduced and
-- possibly negative, because the bytecode prints them that way.
data DerefOrImm
  = Deref !CellRef
  | Imm !Integer
  deriving stock (Eq, Ord, Show)

-- | The two operations the VM's @res@ computes.
data Operation = OpAdd | OpMul
  deriving stock (Eq, Ord, Show)

-- | The right-hand side of an @assert_eq@ (and the operand of @ap +=@).
data ResOperand
  = ResDeref !CellRef
  | ResDoubleDeref !CellRef !Int16
  | ResImm !Integer
  | ResBinOp !Operation !CellRef !DerefOrImm
  deriving stock (Eq, Ord, Show)

-- | Upstream's rendering, e.g. @[ap + -1]@.
renderCellRef :: CellRef -> String
renderCellRef (CellRef r k) = "[" <> reg r <> " + " <> show k <> "]"
  where
    reg Ap = "ap"
    reg Fp = "fp"

-- | Upstream's rendering of a deref or immediate.
renderDerefOrImm :: DerefOrImm -> String
renderDerefOrImm = \case
  Deref c -> renderCellRef c
  Imm v -> show v

-- | Upstream's rendering of a @res@ operand.
renderResOperand :: ResOperand -> String
renderResOperand = \case
  ResDeref c -> renderCellRef c
  ResDoubleDeref c k -> "[" <> renderCellRef c <> " + " <> show k <> "]"
  ResImm v -> show v
  ResBinOp op a b -> renderCellRef a <> (if op == OpAdd then " + " else " * ") <> renderDerefOrImm b
