-- | Extended opcodes. See invocations/blake.rs and invocations/qm31.rs
-- of cairo-lang-sierra-to-casm 2.19.6 for the target layouts.
module HairyCairo.Compile.Extension (blake, binaryQm, packQm, unpackQm) where

import Control.Monad (foldM, forM_)
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..))
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression (CellExpr (..), CellOperator (..), toDeref)
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.Invocation
import HairyCairo.Sierra.Registry (FeltOp (..), u128Bound)

type Result = Either InvocationError Compiled

blake :: Ctx -> Bool -> Result
blake ctx lastBlock = do
  cells <- singleCells 3 ctx
  case traverse toDeref cells of
    Just [st, count, message] ->
      let alloc = Hint "AllocConstantSize" [("size",ResImm 8)] [("dst", ap 0)]
          ins = CasmInstr (Blake st count message lastBlock) True [alloc]
       in build ctx [ins] [] [[[EDeref (ap (-1))]]]
    _ -> Left (InvalidArgument "BLAKE2s expects dereferenced operands")

radix :: Integer
radix = 2 ^ (36 :: Int)

temp :: CellOperator -> Var -> Var -> Casm Var
temp op x y = binOp op x y >>= assertEqStoreTo

binaryQm :: Ctx -> FeltOp -> Result
binaryQm ctx op = case refCells ctx of
  [[a],[b]] -> buildFromCasm ctx $ do
    lhs <- inputDeref a
    rhs <- inputDerefOrImm b
    let operation = case op of
          FAdd -> CAdd
          FSub -> CSub
          FMul -> CMul
          FDiv -> CDiv
    expr <- binOp operation lhs rhs
    dst <- tempvar
    qm31Eq dst expr
    pure [("Fallthrough", [[dst]], Nothing)]
  _ -> Left (InvalidArgument "expected two QM31 operands")

packQm :: Ctx -> Result
packQm ctx = do
  limbs <- singleCells 4 ctx
  buildFromCasm ctx $ do
    digits <- traverse inputDeref limbs
    base <- constVar radix
    let combine acc limb = temp CMul acc base >>= \scaled -> temp CAdd scaled limb
    case reverse digits of
      high : rest -> do
        result <- foldM combine high rest
        pure [("Fallthrough", [[result]], Nothing)]
      [] -> internal "missing QM31 digits"

-- | Each split is constrained by a reconstruction equality. The four range
-- checks and the bound on their sum rule out oversized limbs.
unpackQm :: Ctx -> Result
unpackQm ctx = case refCells ctx of
  [[rc0],[packed0]] -> buildFromCasm ctx $ do
    rc <- inputBuffer 5 rc0
    packed <- inputDeref packed0
    base <- constVar radix
    let split value = do
          digit <- tempvar
          rest <- tempvar
          addHint "DivMod" [("lhs",value), ("rhs",base)] [("quotient",rest), ("remainder",digit)]
          pure (digit,rest)
    (lo,a) <- split packed
    (x,b) <- split a
    (y,hi) <- split b
    forM_ [(b,hi,y), (a,b,x), (packed,a,lo)] $ \(whole,high,low) -> do
      shifted <- temp CMul high base
      assertBinOp whole CAdd shifted low
    let digits = [lo,x,y,hi]
    mapM_ (bufferWriteAndInc rc) digits
    left <- temp CAdd lo x
    right <- temp CAdd y hi
    total <- temp CAdd left right
    offset <- constVar (u128Bound - radix)
    temp CAdd total offset >>= bufferWriteAndInc rc
    pure [("Fallthrough", map (:[]) (rc : digits), Nothing)]
  _ -> Left (InvalidArgument "expected a range check and a QM31 value")
