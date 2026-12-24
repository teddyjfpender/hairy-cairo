{-# LANGUAGE OverloadedStrings #-}

-- | Export the compiler's relocated instructions in the structural format
-- consumed by the optimizer (bench/o2/runner/src/main.rs). Textual hints
-- are never parsed back into operands.
module HairyCairo.Compile.IR (o2Document) where

import Control.Monad (foldM, unless)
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
import HairyCairo.Sierra.Registry
  ( Datum (..), Lowering (..), Registry, buildRegistry, constValues, lfBody, lookupLibfunc, typeSize )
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

-- Check the assembled suffix against every declared const_as_box, including
-- unused declarations. Members of a segment can be interleaved with others.
checkConstants :: Registry -> Program -> [Integer] -> Either String ()
checkConstants registry p suffix = do
  segments <- foldM add Map.empty (progLibfuncs p)
  ret <- instrWords retInstr
  let expected = concat [ret <> concat (reverse members) | members <- Map.elems segments]
  unless (suffix == expected) (Left "incorrect constant segment data")
  where
    add segments decl = case lfBody <$> lookupLibfunc registry (ldId decl) of
      Just (Algorithm "const_box" [VInt segment, VType ty]) -> do
        let seg = fromInteger segment :: Int
        unless (ldLong decl == LongId "const_as_box" [ArgType ty, ArgValue (toInteger seg)]
                && seg >= 0 && seg <= Map.size segments) (Left "invalid constant segment order")
        values <- constValues registry ty
        pure (Map.insertWith (++) seg [values] segments)
      Just (Algorithm "circuit_descriptor" _) -> Left "o2-casm/v0 cannot represent circuit segments"
      Nothing -> Left "missing libfunc declaration"
      _ -> pure segments

-- | Metered constant data includes each segment's return instruction.
-- It follows the code, outside the instruction PCs and the statement map.
o2Document :: Program -> CompiledProgram -> Bool -> Either String Value
o2Document p c gas = do
  let code = cpInstructions c
      pcs = scanl (+) 0 (map opSize code)
      size = last pcs
      (prefix, suffix) = splitAt size (cpBytecode c)
      starts = Seq.fromList (map siStart (cpStatements c))
  ins <- sequence (zipWith placed pcs code)
  unless (length prefix == size) (Left "bytecode shorter than instructions")
  unless (gas || null suffix) (Left "o2-casm/v0 cannot represent unmetered constant segments")
  registry <- either (Left . show) Right (buildRegistry p)
  checkConstants registry p suffix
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
  pure (object (["format" .= ("o2-casm/v0" :: String), "producer" .= ("hc-hs 0.0.0" :: String),
                "gas" .= gas, "code_size" .= size, "functions" .= functions,
                "statements" .= starts, "instructions" .= ins]
                <> ["constant_words" .= map show suffix | not (null suffix)]))
