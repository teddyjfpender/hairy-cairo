-- | Assembly-level CASM: the instruction forms the compiler emits, their size, their textual
-- rendering and their assembly into instruction words. Mirrors upstream
-- @cairo-lang-casm-2.19.6/src/instructions.rs@ and @assembler.rs@ (cited, not copied).
module HairyCairo.Casm.Assembly
  ( Body (..)
  , CasmInstr (..)
  , instr
  , opSize
  , assemble
  , instrWords
  , renderBody
  , renderInstr
  , retInstr
  ) where

import HairyCairo.Casm.Encoding (encode)
import HairyCairo.Casm.Hint (Hint)
import HairyCairo.Casm.Instruction
  ( ApUpdate (..)
  , Instruction (..)
  , Op1Addr (..)
  , OpcodeExtension (..)
  , PcUpdate (..)
  , Register (..)
  , Res (..)
  , retInstruction
  )
import qualified HairyCairo.Casm.Instruction as I
import HairyCairo.Casm.Operand

-- | The instruction forms the Sierra compiler emits.
data Body
  = AddAp !ResOperand
  | AssertEq !CellRef !ResOperand
  | Qm31Eq !CellRef !ResOperand
  | Blake !CellRef !CellRef !CellRef !Bool
  -- ^ State pointer, byte count, message pointer, final block.
  | Call !Bool !DerefOrImm
  -- ^ Relative?, target.
  | Jump !Bool !DerefOrImm
  -- ^ Relative?, target.
  | Jnz !CellRef !DerefOrImm
  -- ^ Condition, relative offset.
  | Ret
  deriving stock (Eq, Show)

-- | A body, whether it increments @ap@, and the hints that run before it.
data CasmInstr = CasmInstr
  { instrBody :: !Body
  , instrIncAp :: !Bool
  , instrHints :: ![Hint]
  }
  deriving stock (Eq, Show)

-- | An instruction without hints.
instr :: Body -> Bool -> CasmInstr
instr b inc = CasmInstr b inc []

-- | @ret@.
retInstr :: CasmInstr
retInstr = instr Ret False

resSize :: ResOperand -> Int
resSize = \case
  ResImm _ -> 2
  ResBinOp _ _ (Imm _) -> 2
  _ -> 1

dOrISize :: DerefOrImm -> Int
dOrISize = \case
  Imm _ -> 2
  Deref _ -> 1

-- | Words occupied (two with an immediate).
opSize :: CasmInstr -> Int
opSize i = case instrBody i of
  AddAp r -> resSize r
  AssertEq _ r -> resSize r
  Qm31Eq _ r -> resSize r
  Blake {} -> 1
  Call _ t -> dOrISize t
  Jump _ t -> dOrISize t
  Jnz _ t -> dOrISize t
  Ret -> 1

data ResDescription = ResDescription
  { rdOff1 :: !Int
  , rdOff2 :: !Int
  , rdImm :: !(Maybe Integer)
  , rdOp0 :: !Register
  , rdOp1 :: !Op1Addr
  , rdRes :: !Res
  }

op1Of :: Register -> Op1Addr
op1Of Ap = Op1Ap
op1Of Fp = Op1Fp

describe :: ResOperand -> ResDescription
describe = \case
  ResDeref c -> ResDescription (-1) (off c) Nothing Fp (op1Of (cellRegister c)) ResOp1
  ResDoubleDeref c k -> ResDescription (off c) (fromIntegral k) Nothing (cellRegister c) Op1Op0 ResOp1
  ResImm v -> ResDescription (-1) 1 (Just v) Fp Op1Imm ResOp1
  ResBinOp op a b ->
    let bd = describe (fromDOrI b)
     in ResDescription
          (off a)
          (rdOff2 bd)
          (rdImm bd)
          (cellRegister a)
          (case b of Imm _ -> Op1Imm; Deref c -> op1Of (cellRegister c))
          (if op == OpAdd then ResAdd else ResMul)
  where
    off = fromIntegral . cellOffset

fromDOrI :: DerefOrImm -> ResOperand
fromDOrI = \case
  Deref c -> ResDeref c
  Imm v -> ResImm v

-- | The decoded instruction word and its immediate, exactly as upstream assembles it. 'Left' for
-- combinations upstream asserts against (for example @ap++@ on a @call@).
assemble :: CasmInstr -> Either String (Instruction, Maybe Integer)
assemble (CasmInstr body inc _) = case body of
  AddAp r
    | inc -> Left "add_ap with ap++"
    | otherwise -> mk (-1) r Fp PcRegular ApAdd I.Nop
  AssertEq a r -> mk (fromIntegral (cellOffset a)) r (cellRegister a) PcRegular incUpdate I.AssertEq
  Qm31Eq a r -> do
    (w, imm) <- mk (fromIntegral (cellOffset a)) r (cellRegister a) PcRegular incUpdate I.AssertEq
    pure (w {opcodeExtension = Qm31}, imm)
  Blake state count message lastBlock
    | not inc -> Left "BLAKE2s requires ap++"
    | otherwise ->
        let extension = if lastBlock then Blake2sFinalize else Blake2s
            w = Instruction (cellOffset count) (cellOffset state) (cellOffset message)
                  (cellRegister count) (cellRegister state) (op1Of (cellRegister message))
                  ResOp1 PcRegular ApAdd1 I.Nop extension
         in Right (w, Nothing)
  Call rel t
    | inc -> Left "call with ap++"
    | otherwise ->
        let d = describe (fromDOrI t)
         in Right (word 0 1 (rdOff2 d) Ap Ap (rdOp1 d) ResOp1 (jumpKind rel) ApAdd2 I.Call, rdImm d)
  Jump rel t ->
    let d = describe (fromDOrI t)
     in Right (word (-1) (rdOff1 d) (rdOff2 d) Fp Fp (rdOp1 d) ResOp1 (jumpKind rel) incUpdate I.Nop, rdImm d)
  Jnz c t ->
    let d = describe (fromDOrI t)
     in Right
          ( word (fromIntegral (cellOffset c)) (-1) (rdOff2 d) (cellRegister c) Fp (rdOp1 d) ResUnconstrained PcJnz incUpdate I.Nop
          , rdImm d
          )
  Ret
    | inc -> Left "ret with ap++"
    | otherwise -> Right (retInstruction, Nothing)
  where
    incUpdate = if inc then ApAdd1 else ApRegular
    jumpKind rel = if rel then PcJumpRel else PcJump
    mk :: Int -> ResOperand -> Register -> PcUpdate -> ApUpdate -> I.Opcode -> Either String (Instruction, Maybe Integer)
    mk o0 r dst pc apu opc =
      let d = describe r
       in Right (word o0 (rdOff1 d) (rdOff2 d) dst (rdOp0 d) (rdOp1 d) (rdRes d) pc apu opc, rdImm d)
    word :: Int -> Int -> Int -> Register -> Register -> Op1Addr -> Res -> PcUpdate -> ApUpdate -> I.Opcode -> Instruction
    word o0 o1 o2 dst op0 op1 res' pc apu opc =
      Instruction (fromIntegral o0) (fromIntegral o1) (fromIntegral o2) dst op0 op1 res' pc apu opc Stone

-- | The words an instruction occupies in the bytecode.
instrWords :: CasmInstr -> Either String [Integer]
instrWords i = do
  (w, imm) <- assemble i
  pure (encode w : maybe [] pure imm)

-- | Upstream's rendering of the body (without hints).
renderBody :: Body -> String
renderBody = \case
  AddAp r -> "ap += " <> renderResOperand r
  AssertEq a r -> renderCellRef a <> " = " <> renderResOperand r
  Qm31Eq a r -> "{QM31} " <> renderCellRef a <> " = " <> renderResOperand r
  Blake state count message lastBlock ->
    "blake2s[state=" <> renderCellRef state <> ", message=" <> renderCellRef message
      <> ", byte_count=" <> renderCellRef count <> ", finalize="
      <> (if lastBlock then "true" else "false") <> "] => [ap + 0]"
  Call rel t -> "call " <> relText rel <> " " <> renderDerefOrImm t
  Jump rel t -> "jmp " <> relText rel <> " " <> renderDerefOrImm t
  Jnz c t -> "jmp rel " <> renderDerefOrImm t <> " if " <> renderCellRef c <> " != 0"
  Ret -> "ret"
  where
    relText rel = if rel then "rel" else "abs"

-- | Upstream's rendering of an instruction, without its hints.
renderInstr :: CasmInstr -> String
renderInstr i = renderBody (instrBody i) <> (if instrIncAp i then ", ap++" else "")
