{-# LANGUAGE OverloadedStrings #-}

-- | Export the compiler's relocated instructions in the structural format
-- consumed by the optimizer (bench/o2/runner/src/main.rs). Textual hints
-- are never parsed back into operands.
module HairyCairo.Compile.IR (o2Document) where

import Control.Monad (unless)
import Data.Aeson (Value, object, toJSON, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Map.Strict as Map
import qualified Data.Sequence as Seq
import HairyCairo.Casm.Assembly
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile (CompiledProgram (..), StatementInfo (..))
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry (buildRegistry, typeSize)
import Numeric (showHex)

cell :: CellRef -> Value
cell (CellRef reg off) =
  let name = case reg of Ap -> "AP"; Fp -> "FP"
   in object ["register" .= (name :: String), "offset" .= off]

hex :: Integer -> String
hex n = (if n < 0 then "-0x" else "0x") <> showHex (abs n) ""

operand :: DerefOrImm -> Value
operand (Deref c) = object ["Deref" .= cell c]
operand (Imm n) = object ["Immediate" .= hex n]

res :: ResOperand -> Value
res = \case
  ResDeref c -> operand (Deref c)
  ResImm n -> operand (Imm n)
  ResDoubleDeref c k -> object ["DoubleDeref" .= [cell c, toJSON k]]
  ResBinOp op c rhs ->
    let name = case op of OpAdd -> "Add"; OpMul -> "Mul"
     in object ["BinOp" .= object ["op" .= (name :: String), "a" .= cell c, "b" .= operand rhs]]

hint :: Hint -> Value
hint (Hint name inputs outputs) =
  let arg "selector" (ResImm n) = toJSON (hex n)
      arg _ r = res r
      fields = [Key.fromString k .= arg k r | (k, r) <- inputs]
            <> [Key.fromString k .= cell c | (k, c) <- outputs]
   in object [Key.fromString name .= object fields]

placed :: Int -> CasmInstr -> Either String Value
placed pc i = do
  let target rel t = object ["relative" .= rel, "target" .= operand t]
      extension = Left "o2-casm/v0 cannot represent opcode extensions"
  body <- case instrBody i of
    AddAp r -> pure (object ["AddAp" .= res r])
    AssertEq c r -> pure (object ["AssertEq" .= object ["a" .= cell c, "b" .= res r]])
    Call rel t -> pure (object ["Call" .= target rel t])
    Jump rel t -> pure (object ["Jump" .= target rel t])
    Jnz c t -> pure (object ["Jnz" .= object ["condition" .= cell c, "jump_offset" .= operand t]])
    Ret -> pure (object ["Ret" .= object []])
    Qm31Eq {} -> extension
    Blake {} -> extension
  pure (object ["pc" .= pc, "text" .= renderInstr i, "inc_ap" .= instrIncAp i,
                "body" .= body, "hints" .= map hint (instrHints i)])

-- | Emit all code and entry offsets. Refuse lossy conversions, including
-- a program with a constant segment after its last instruction.
o2Document :: Program -> CompiledProgram -> Bool -> Either String Value
o2Document p c gas = do
  let code = cpInstructions c
      pcs = scanl (+) 0 (map opSize code)
      size = last pcs
      starts = Seq.fromList (map siStart (cpStatements c))
  unless (size == length (cpBytecode c)) (Left "o2-casm/v0 cannot represent constant segments")
  ins <- sequence (zipWith placed pcs code)
  registry <- either (Left . show) Right (buildRegistry p)
  let width tys = maybe (Left "unsized argument") (Right . sum) (traverse (typeSize registry) tys)
      function f = do
        let FunctionId num = fnId f
            name = Map.findWithDefault ("F" <> show num) (fnId f) (namesFunctions (progNames p))
        start <- maybe (Left ("no entry for " <> name)) Right (Seq.lookup (fnEntry f) starts)
        params <- width (fnParamTypes f)
        returns <- width (fnRetTypes f)
        pure (object ["name" .= name, "entry" .= start, "entry_statement" .= fnEntry f,
                      "params" .= params, "returns" .= returns])
  functions <- traverse function (progFunctions p)
  pure (object ["format" .= ("o2-casm/v0" :: String), "producer" .= ("hc-hs 0.0.0" :: String),
                "gas" .= gas, "code_size" .= size, "functions" .= functions,
                "statements" .= starts, "instructions" .= ins])
