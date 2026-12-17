-- | The decoded form of one CASM instruction word
-- (spec: @spec/HairyCairoSpec/Casm/Instruction.lean@).
module HairyCairo.Casm.Instruction
  ( Register (..)
  , Op1Addr (..)
  , Res (..)
  , PcUpdate (..)
  , ApUpdate (..)
  , Opcode (..)
  , OpcodeExtension (..)
  , Instruction (..)
  , instructionSize
  , retInstruction
  ) where

import Data.Int (Int16)

-- | An address register.
data Register = Ap | Fp
  deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | Source of the second operand.
data Op1Addr = Op1Imm | Op1Ap | Op1Fp | Op1Op0
  deriving stock (Eq, Show, Enum, Bounded)

-- | Result logic.
data Res = ResOp1 | ResAdd | ResMul | ResUnconstrained
  deriving stock (Eq, Show, Enum, Bounded)

-- | Program counter update.
data PcUpdate = PcRegular | PcJump | PcJumpRel | PcJnz
  deriving stock (Eq, Show, Enum, Bounded)

-- | Allocation pointer update.
data ApUpdate = ApRegular | ApAdd | ApAdd1 | ApAdd2
  deriving stock (Eq, Show, Enum, Bounded)

-- | Opcode.
data Opcode = Nop | AssertEq | Call | Ret
  deriving stock (Eq, Show, Enum, Bounded)

-- | Opcode extension.
data OpcodeExtension = Stone | Blake2s | Blake2sFinalize | Qm31
  deriving stock (Eq, Show, Enum, Bounded)

-- | One decoded instruction (@off0@ = dst, @off1@ = op0, @off2@ = op1).
data Instruction = Instruction
  { off0 :: !Int16
  , off1 :: !Int16
  , off2 :: !Int16
  , dstRegister :: !Register
  , op0Register :: !Register
  , op1Addr :: !Op1Addr
  , res :: !Res
  , pcUpdate :: !PcUpdate
  , apUpdate :: !ApUpdate
  , opcode :: !Opcode
  , opcodeExtension :: !OpcodeExtension
  }
  deriving stock (Eq, Show)

-- | Words occupied: two with an immediate.
instructionSize :: Instruction -> Int
instructionSize i = if op1Addr i == Op1Imm then 2 else 1

-- | @ret@ as upstream assembles it.
retInstruction :: Instruction
retInstruction = Instruction (-2) (-1) (-1) Fp Fp Op1Fp ResOp1 PcJump ApRegular Ret Stone
