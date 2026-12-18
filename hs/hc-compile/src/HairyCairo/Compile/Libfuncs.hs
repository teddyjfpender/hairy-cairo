-- | The libfunc bodies of the supported subset.
--
-- Each body follows its upstream counterpart statement for statement, because the order of
-- allocations, assertions and labels decides the bytes. The upstream files are, under
-- @cairo-lang-sierra-to-casm-2.19.6/src/invocations/@ (cited, not copied): @felt252.rs@,
-- @misc.rs@, @mem.rs@, @function_call.rs@, @const_type.rs@, @structure.rs@, @enm.rs@,
-- @int/mod.rs@, @int/unsigned.rs@, @int/unsigned128.rs@, @int/unsigned256.rs@, @int/bounded.rs@
-- (@build_div_rem@), @casts.rs@, @array.rs@, @ec.rs@ and @starknet/mod.rs@ (@build_syscalls@).
module HairyCairo.Compile.Libfuncs
  ( compileInvocation
  ) where

import Control.Monad (foldM, forM_, unless, when)
import Data.Maybe (fromMaybe)
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..), instr)
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.ApChange (Metadata (..))
import HairyCairo.Compile.Circuit (compileCircuit)
import qualified HairyCairo.Compile.Extension as Extension
import HairyCairo.Compile.Dict (dictEntryFinalize, dictEntryGet, dictNew, dictSquash)
import HairyCairo.Compile.Gas (Token (..), precostTokens, tokenOffset)
import HairyCairo.Compile.Invocation
import qualified Data.Map.Strict as Map
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

type Result = Either InvocationError Compiled

-- | Compiles one invocation (upstream @compile_invocation@).
compileInvocation :: Ctx -> Result
compileInvocation ctx = case lfKind (cxLibfunc ctx) of
  KFeltBinOp op -> feltBinOp ctx op Nothing
  KFeltBinOpConst op c -> feltBinOp ctx op (Just c)
  KFeltConst c -> constant ctx c
  KFeltIsZero -> isZero ctx
  KStoreTemp t -> storeTemp ctx t
  KRename -> identity ctx
  KDrop -> build ctx [] [] [[]]
  KDup -> duplicate ctx
  KJump -> unconditionalJump ctx
  KBranchAlign -> branchAlign ctx
  KEnableApTracking -> build ctx [] [] [[]]
  KDisableApTracking -> build ctx [] [] [[]]
  KRevokeApTracking -> build ctx [] [] [[]]
  KFunctionCall f -> functionCall ctx f True
  KConstAsImmediate c -> constAsImmediate ctx c
  KStructConstruct -> build ctx [] [] [[concat (refCells ctx)]]
  KStructDeconstruct t -> structDeconstruct ctx t
  KEnumInit idx n -> enumInit ctx idx n
  KEnumMatch t -> enumMatch ctx t
  KEnumMatchV2 boxed fields -> enumMatchV2 ctx boxed fields
  KUintConst c -> constant ctx c
  KUintToFelt -> identity ctx
  KUintWideMul -> smallWideMul ctx
  KUintOverflowingAdd U128 -> u128OverflowingAdd ctx
  KUintOverflowingAdd w -> smallOverflowingAdd ctx (uintLimit w)
  KUintOverflowingSub w -> smallDiff ctx (uintLimit w)
  KUintEq -> cellEq ctx
  KUintIsZero -> isZero ctx
  KUintDivmod w -> divRem ctx (Range 0 (uintLimit w)) (Range 1 (uintLimit w))
  KUintSqrt -> uintSqrt ctx
  KU256Sqrt -> u256Sqrt ctx
  KU256IsZero -> u256IsZero ctx
  KUintTryFromFelt limit -> feltRangeReduction ctx 0 limit
  KEcTryNew -> ecTryNew ctx
  KSyscall selector ins outs _ -> syscall ctx selector ins outs
  KArrayMultiPop size back -> arrayMultiPop ctx size back
  KU128ByteReverse -> u128ByteReverse ctx
  KEcUnwrap -> ecUnwrap ctx
  KEcStateInit -> ecStateInit ctx
  KEcStateAddMul -> ecStateAddMul ctx
  KEcStateFinalize -> ecStateFinalize ctx
  KU128GuaranteeMul -> u128GuaranteeMul ctx
  KU128MulGuaranteeVerify -> u128MulGuaranteeVerify ctx
  KUpcast -> identity ctx
  KDowncast from to _ _ | isFullFelt252Range from -> feltRangeReduction ctx (rangeLower to) (rangeUpper to)
  KDowncast _ to above below -> downcast ctx to above below
  KSnapshotTake -> duplicate ctx
  KUnwrapNonZero -> identity ctx
  KArrayNew -> arrayNew ctx
  KArrayAppend _ -> arrayAppend ctx
  KWithdrawGas -> withdrawGas ctx
  KWithdrawGasAll -> withdrawGasAll ctx
  KRedepositGas -> redepositGas ctx
  KGetBuiltinCosts -> getBuiltinCosts ctx
  KAllocLocal t -> allocLocal ctx t
  KStoreLocal _ -> storeLocal ctx
  KFinalizeLocals -> finalizeLocals ctx
  KBoundedIntOp op -> feltBinOp ctx op Nothing
  KBoundedIntTrim v -> boundedIntTrim ctx v
  KBoundedIntDivRem lhs rhs -> divRem ctx lhs rhs
  KBoundedIntConstrain b -> boundedIntConstrain ctx b
  KEnumFromBoundedInt n -> enumFromBoundedInt ctx n
  KSintOverflowing op lo hi -> sintOverflowing ctx op lo hi
  KSintDiff limit -> smallDiff ctx limit
  KBitwise -> bitwise ctx
  KPedersen -> pedersen ctx
  KHadesPermutation -> hadesPermutation ctx
  KU256Divmod -> u256Divmod ctx
  KU512DivmodU256 -> u512Divmod ctx
  KU128sFromFelt -> u128sFromFelt ctx
  KBoolNot -> boolNot ctx
  KArrayPopFront t -> arrayPop ctx t True
  KArrayPopBack t -> arrayPop ctx t False
  KArrayGet t -> arrayGet ctx t
  KArrayLen t -> arrayLen ctx t
  KArraySlice t -> arraySlice ctx t
  KUnbox -> case sigBranches (lfSig (cxLibfunc ctx)) of
    [BranchSig [OutVar t _] _] -> unbox ctx t
    _ -> Left (Internal "unbox signature")
  KConstAsBox seg ty -> constAsBox ctx seg ty
  KNull -> nullValue ctx
  KNullableFromBox -> identity ctx
  KMatchNullable -> matchNullable ctx
  KCircuit op -> compileCircuit ctx op
  KStorageBase -> storageBase ctx
  KSintTryFromFelt range -> feltRangeReduction ctx (rangeLower range) (rangeUpper range)
  KSplitU32 -> splitU32 ctx
  KVerifyU32 -> verifyU32 ctx
  KIntoBox _ -> intoBox ctx
  KLocalIntoBox -> localBox ctx
  KSpanFromTuple t -> spanFromTuple ctx t
  KTupleFromSpan t -> tupleFromSpan ctx t
  KCheatcode sel -> cheatcode ctx sel
  KU256Inv -> u256Inverse ctx
  KBoolAnd -> boolean ctx KBoolAnd
  KBoolOr -> boolean ctx KBoolOr
  KBoolXor -> boolean ctx KBoolXor
  KStructBoxed fields -> boxedFields ctx fields
  KArrayPopConsume t -> arrayPop ctx t True
  KUnspentGas -> redepositGas ctx
  KReserveGas -> smallDiff ctx u128Bound
  KUtilizeGas -> case refCells ctx of
    [[g0], [r0]] -> buildFromCasm ctx $ do
      counter <- inputDeref g0
      reserve <- inputDeref r0
      total <- binOp CAdd counter reserve
      pure [("Fallthrough", [[total]], Nothing)]
    _ -> Left (InvalidArgument "gas_reserve_utilize arguments")
  KDebugPrint -> case refCells ctx of
    [[start0, end0]] -> buildFromCasm ctx $ do
      start <- inputBuffer 0 start0
      end <- inputBuffer 0 end0
      hint "DebugPrint" [("start", start), ("end", end)] []
      addAp 0
      pure [("Fallthrough", [], Nothing)]
    _ -> Left (InvalidArgument "print expects one array")
  KTrace flag -> buildFromCasm ctx $ do
    flagVar <- constVar flag
    hint "AddTrace" [("flag", flagVar)] []
    addAp 0
    pure [("Fallthrough", [], Nothing)]
  KUnsafePanic -> buildFromCasm ctx (fail' >> pure [])
  KEnumBoxed variants -> boxedEnum ctx variants
  KRangeNew -> checkedRange ctx
  KRangePop -> nextInRange ctx
  KEcZero -> build ctx [] [] [[[EImm 0, EImm 0]]]
  KEcIsZero -> ecUnary ctx True
  KEcNeg -> ecUnary ctx False
  KEcFromX -> ecFromX ctx
  KEcAdd -> ecAdd ctx
  KBlake lastBlock -> Extension.blake ctx lastBlock
  KQmBinary op -> Extension.binaryQm ctx op
  KQmPack -> Extension.packQm ctx
  KQmUnpack -> Extension.unpackQm ctx
  KCouponBuy _ -> build ctx [] [] [[[]]]
  KCouponRefund _ -> build ctx [] [] [[]]
  KCouponCall f -> functionCall ctx f True
  KDummyCall f _ -> functionCall ctx f False
  KWideTryFromFelt bits -> unsignedTryFromFelt ctx bits
  KDictNew -> dictNew ctx
  KDictSquash -> dictSquash ctx
  KDictEntryGet -> dictEntryGet ctx
  KDictEntryFinalize -> dictEntryFinalize ctx

-- Reference-only libfuncs ----------------------------------------------------------------------

constant :: Ctx -> Integer -> Result
constant ctx c = build ctx [] [] [[[EImm c]]]

identity :: Ctx -> Result
identity ctx = build ctx [] [] [refCells ctx]

duplicate :: Ctx -> Result
duplicate ctx = case refCells ctx of
  [e] -> build ctx [] [] [[e, e]]
  _ -> Left (InvalidArgument "dup takes one argument")

constAsImmediate :: Ctx -> TypeId -> Result
constAsImmediate ctx c = case constValues (cxRegistry ctx) c of
  Right vs -> build ctx [] [] [[map EImm vs]]
  Left e -> Left (InvalidArgument e)

structDeconstruct :: Ctx -> TypeId -> Result
structDeconstruct ctx t = case (refCells ctx, sigBranches (lfSig (cxLibfunc ctx))) of
  ([cells], [BranchSig outs _]) -> do
    size <- sized ctx t
    unless (length cells == size) (Left (InvalidArgument "struct size mismatch"))
    sizes <- traverse (sized ctx . ovType) outs
    build ctx [] [] [split sizes cells]
  _ -> Left (InvalidArgument "struct_deconstruct takes one argument")
  where
    split [] _ = []
    split (n : ns) cs = take n cs : split ns (drop n cs)

enumInit :: Ctx -> Int -> Int -> Result
enumInit ctx idx n = case (refCells ctx, sigParams (lfSig (cxLibfunc ctx)), sigBranches (lfSig (cxLibfunc ctx))) of
  ([cells], [variant], [BranchSig [OutVar enumTy _] _]) -> do
    variantSize <- sized ctx variant
    unless (length cells == variantSize) (Left (InvalidArgument "enum variant size mismatch"))
    enumSize <- sized ctx enumTy
    let selector = toInteger (variantSelector n idx)
        padding = enumSize - 1 - variantSize
    build ctx [] [] [[EImm selector : replicate padding (EImm 0) <> cells]]
  _ -> Left (Internal "malformed enum_init")

enumMatch :: Ctx -> TypeId -> Result
enumMatch ctx t = case refCells ctx of
  [cells] -> do
    size <- sized ctx t
    unless (length cells == size && size > 0) (Left (InvalidArgument "enum size mismatch"))
    selector <- maybe (Left (InvalidArgument "enum selector is not a deref")) Right (toDeref (head cells))
    let inner = drop 1 cells
    sizes <- traverse (\(BranchSig outs _) -> case outs of
                          [o] -> sized ctx (ovType o)
                          _ -> Left (Internal "enum_match branches have one output")) (sigBranches (lfSig (cxLibfunc ctx)))
    let outputs = [[drop (length inner - s) inner] | s <- sizes]
    enumDispatch ctx selector [] outputs
  _ -> Left (InvalidArgument "enum_match takes one argument")

boxedEnum :: Ctx -> [TypeId] -> Result
boxedEnum ctx [] = build ctx [] [] []
boxedEnum ctx fields = do
  cell <- one1 ctx
  let invalid = InvalidArgument "boxed enum address"
      check k = unless (k >= -32768 && k <= 32767) (Left invalid)
  (base, offset) <- maybe (Left invalid) Right (toDerefWithOffset cell)
  check offset
  sizes <- traverse (sized ctx) fields
  let prefix = [instr (AssertEq (CellRef Ap 0) (ResDoubleDeref base (fromInteger offset))) True | length fields > 1]
      largest = maximum sizes
      offsets = [offset + 1 + toInteger (largest - size) | size <- sizes]
  mapM_ check offsets
  adjusted <- maybe (Left invalid) Right (cellApplyKnown (length prefix) base)
  enumDispatch ctx (CellRef Ap (-1)) prefix [[[addWithConst adjusted k]] | k <- offsets]

-- Cairo 2.22 enum_match_v2 uses a balanced selection tree for three
-- or more variants. Hints choose a path, and every leaf independently
-- asserts the selector before exposing the right-aligned payload.
enumMatchV2 :: Ctx -> Bool -> [TypeId] -> Result
enumMatchV2 ctx _ [] = buildFromCasm ctx (fail' >> pure [])
enumMatchV2 ctx boxed fields = do
  sizes <- traverse (sized ctx) fields
  let largest = maximum sizes
      padding = map (largest -) sizes
      count = length fields
      invalid = InvalidArgument "malformed enum_match_v2 argument"
      require = maybe (Left invalid) Right
      adjust n = traverse (require . exprApplyKnown n)
  (selector,prefix,payloads) <- if boxed then do
      ptr <- one1 ctx
      (base,offset) <- require (toDerefWithOffset ptr)
      when (count >= 2 && (offset < -32768 || offset > 32767)) (Left invalid)
      let readTag = instr (AssertEq (CellRef Ap 0) (ResDoubleDeref base (fromInteger offset))) True
          payload pad = [addWithConst base (offset + 1 + toInteger pad)]
      pure (CellRef Ap (-1), [readTag | count >= 2], map payload padding)
    else case refCells ctx of
      [EDeref tag : body] | length body == largest -> pure (tag, [], map (`drop` body) padding)
      _ -> Left invalid
  -- Shift references *per branch*. A non-power-of-two search has
  -- different depths and can leave a payload at different AP offsets.
  values <- sequence (zipWith adjust (enumMatchV2ApChanges boxed count) payloads)
  let outputs = map (:[]) values
  if count < 3
    then enumDispatch ctx selector prefix outputs
    else do
      targets <- traverse target (drop 1 (invBranches (cxInvocation ctx)))
      (code,links) <- search count targets selector 0 count (length prefix)
      build ctx (prefix <> code) links outputs
  where
    target (BranchInfo (ToStatement s) _) = Right s
    target _ = Left (InvalidArgument "expected a non-fallthrough enum branch")
    -- Emit larger indices first, leaving variant 0 at fallthrough. A
    -- subtree with k leaves, all jumping, has 2k leaf instructions plus
    -- k-1 splits. Each instruction occupies two words.
    search count targets tag lo hi pc
      | hi - lo == 1 =
          let checkTag = instr (AssertEq tag (ResImm (toInteger (variantSelector count lo)))) False
          in case targets of
            [] | lo == 0 -> Right ([checkTag],[])
            [s] -> Right ([checkTag,instr (Jump True (Imm 0)) False], [Reloc (pc+1) (RelStatement s)])
            _ -> Left (Internal "enum_match_v2 relocation count")
      | otherwise = do
          let mid = lo + (hi - lo) `div` 2
              (left,right) = splitAt (mid - max 1 lo) targets
              k = hi - mid
              threshold = toInteger (variantSelector count (mid - 1))
              choice = CellRef Ap 0
              comparison = Hint "TestLessThanOrEqual" [("lhs",ResImm threshold),("rhs",ResDeref tag)] [("dst",choice)]
              split = CasmInstr (Jnz choice (Imm (6 * toInteger k))) True [comparison]
          next <- maybe (Left (InvalidArgument "enum selector AP offset overflow")) Right (cellApplyKnown 1 tag)
          (upper,uRel) <- search count right next mid hi (pc + 1)
          (lower,lRel) <- search count left next lo mid (pc + 3*k)
          pure (split : upper <> lower, uRel <> lRel)

enumDispatch :: Ctx -> CellRef -> [CasmInstr] -> [[[CellExpr]]] -> Result
enumDispatch ctx selector prefix outputs = do
  targets <- traverse target (drop 1 (invBranches (cxInvocation ctx)))
  let (table, branch) = case targets of
        [_] -> (prefix, Jnz selector (Imm 0))
        _ -> (prefix <> [instr (Jump True (Deref selector)) False | not (null targets)], Jump True (Imm 0))
      jumps = replicate (length targets) (instr branch False)
      relocations = zipWith (\i s -> Reloc i (RelStatement s)) [length table ..] (reverse targets)
  build ctx (table <> jumps) relocations outputs
  where
    target = \case
      BranchInfo (ToStatement s) _ -> Right s
      _ -> Left (Internal "malformed invocation")

-- | A descending interval gives the empty range (end, end).
checkedRange :: Ctx -> Result
checkedRange ctx = do
  (rc0, x, y) <- three3 ctx
  target <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    start <- inputDeref x
    end <- inputDeref y
    rc <- inputBuffer 1 rc0
    delta <- tempBinOp CSub end start
    bound <- constVar u128Bound
    valid <- tempvar
    hint "TestLessThan" [("lhs",delta),("rhs",bound)] [("dst",valid)]
    jumpNz valid "Ascending"
    corrected <- tempBinOp CAdd delta bound
    writeRc rc corrected
    jump "Empty"
    label "Ascending"
    writeRc rc delta
    pure [("Fallthrough", [[rc],[start,end]], Nothing), ("Empty", [[rc],[end,end]], Just target)]

nextInRange :: Ctx -> Result
nextInRange ctx = case refCells ctx of
  [[lo, hi]] -> do
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      current <- inputDeref lo
      end <- inputDeref hi
      oneV <- constVar 1
      next <- binOp CAdd current oneV
      distance <- tempBinOp CSub end current
      jumpNz distance "Next"
      pure [("Fallthrough", [], Nothing), ("Next", [[next,end],[current]], Just target)]
  _ -> Left (InvalidArgument "int_range_pop_front requires an integer range")

sized :: Ctx -> TypeId -> Either InvocationError Int
sized ctx t = maybe (Left (Internal "unsized type")) Right (typeSize (cxRegistry ctx) t)

-- Memory, control flow and calls ---------------------------------------------------------------

storeTemp :: Ctx -> TypeId -> Result
storeTemp ctx t = case refCells ctx of
  [cells] -> do
    size <- sized ctx t
    instrs <- storeInstructions (replicate size (CellRef Ap 0)) cells
    build ctx instrs [] [[[EDeref (CellRef Ap (fromIntegral i)) | i <- [negate size .. -1]]]]
  _ -> Left (InvalidArgument "store_temp takes one argument")

-- | Upstream @get_store_instructions@: one assertion per cell; a destination on the stack gets
-- @ap++@, and later sources are rebased past it.
storeInstructions :: [CellRef] -> [CellExpr] -> Either InvocationError [CasmInstr]
storeInstructions dsts cells
  | length dsts /= length cells = Left (Internal "store size mismatch")
  | otherwise = go 0 (zip dsts cells)
  where
    go _ [] = Right []
    go k ((dst, cell) : rest) = do
      e <- maybe (Left (Internal "ap overflow in a store")) Right (exprApplyKnown k cell)
      body <- case e of
        EDeref c -> Right (AssertEq dst (ResDeref c))
        EDoubleDeref c o -> Right (AssertEq dst (ResDoubleDeref c o))
        EImm v -> Right (AssertEq dst (ResImm v))
        EBinOp CAdd a b -> Right (AssertEq dst (ResBinOp OpAdd a b))
        EBinOp CMul a b -> Right (AssertEq dst (ResBinOp OpMul a b))
        EBinOp CSub a b -> Right (AssertEq a (ResBinOp OpAdd dst b))
        EBinOp CDiv a b -> Right (AssertEq a (ResBinOp OpMul dst b))
      let onStack = cellRegister dst == Ap
      (instr body onStack :) <$> go (if onStack then k + 1 else k) rest

-- | Upstream @build_store_local@.
storeLocal :: Ctx -> Result
storeLocal ctx = case refCells ctx of
  [dstCells, src] -> do
    dsts <- traverse (maybe (Left (InvalidArgument "store_local destination is not a deref")) Right . toDeref) dstCells
    instrs <- storeInstructions dsts src
    build ctx instrs [] [[dstCells]]
  _ -> Left (InvalidArgument "store_local takes two arguments")

-- | Upstream @handle_alloc_local@ and @build_alloc_local@.
allocLocal :: Ctx -> TypeId -> Result
allocLocal ctx t = do
  size <- sized ctx t
  let env = cxEnv ctx
  (slot, frame) <- case (envFrame env, envApTracking env) of
    (BeforeAllocation, ApEnabled ch BaseFunctionStart) -> Right (ch, Allocating size ch)
    (Allocating allocated start, ApEnabled ch BaseFunctionStart)
      | ch == start -> Right (start + allocated, Allocating (allocated + size) start)
    _ -> Left (InvalidArgument "alloc_local is not allowed at this point")
  build ctx {cxEnv = env {envFrame = frame}} [] [] [[[EDeref (CellRef Fp (fromIntegral (slot + i))) | i <- [0 .. size - 1]]]]

-- | Upstream @handle_finalize_locals@ and @build_finalize_locals@.
finalizeLocals :: Ctx -> Result
finalizeLocals ctx = do
  let env = cxEnv ctx
  n <- case (envFrame env, envApTracking env) of
    (BeforeAllocation, ApEnabled _ BaseFunctionStart) -> Right 0
    (Allocating allocated start, ApEnabled ch BaseFunctionStart) | ch == start -> Right allocated
    _ -> Left (InvalidArgument "finalize_locals is not allowed at this point")
  build ctx {cxEnv = env {envFrame = Finalized n}} [instr (AddAp (ResImm (toInteger n))) False] [] [[]]

unconditionalJump :: Ctx -> Result
unconditionalJump ctx = case invBranches (cxInvocation ctx) of
  [BranchInfo (ToStatement s) _] -> buildFromCasm ctx $ do
    jump "Target"
    pure [("Target", [], Just s)]
  _ -> Left (Internal "malformed invocation")

branchAlign :: Ctx -> Result
branchAlign ctx =
  let fix = Map.findWithDefault 0 (cxIdx ctx) (mdVariableValues (cxMetadata ctx))
   in build ctx [instr (AddAp (ResImm (toInteger fix))) False | fix > 0] [] [[]]

functionCall :: Ctx -> Function -> Bool -> Result
functionCall ctx f checkStack = do
  when (checkStack && not (checkReferencesOnStack (cxRefs ctx))) (Left (InvalidArgument "function arguments are not on the stack"))
  results <- case sigBranches (lfSig (cxLibfunc ctx)) of
    [b] -> pure (map ovType (brVars b))
    _ -> Left (Internal "invalid call signature")
  sizes <- traverse (sized ctx) results
  let go _ [] = []
      go offset (s : rest) = [EDeref (CellRef Ap (fromIntegral i)) | i <- [offset - s + 1 .. offset]] : go (offset - s) rest
      refs = reverse (go (-1 :: Int) (reverse sizes))
  build ctx [instr (Call True (Imm 0)) False] [Reloc 0 (RelStatement (fnEntry f))] [refs]

-- Builder-based libfuncs -----------------------------------------------------------------------

singles :: Int -> Ctx -> Either InvocationError [CellExpr]
singles = singleCells

one1 :: Ctx -> Either InvocationError CellExpr
one1 ctx = singles 1 ctx >>= \case
  [a] -> Right a
  _ -> Left (Internal "argument count")

two2 :: Ctx -> Either InvocationError (CellExpr, CellExpr)
two2 ctx = singles 2 ctx >>= \case
  [a, b] -> Right (a, b)
  _ -> Left (Internal "argument count")

three3 :: Ctx -> Either InvocationError (CellExpr, CellExpr, CellExpr)
three3 ctx = singles 3 ctx >>= \case
  [a, b, c] -> Right (a, b, c)
  _ -> Left (Internal "argument count")

hint :: String -> [(String, Var)] -> [(String, Var)] -> Casm ()
hint = addHint

-- | @assert value = *(buffer++);@
writeRc :: Var -> Var -> Casm ()
writeRc = bufferWriteAndInc

-- | Upstream @tempvar x = a op b;@: a new temporary, then the assertion.
tempBinOp :: CellOperator -> Var -> Var -> Casm Var
tempBinOp op a b = do
  v <- tempvar
  assertBinOp v op a b
  pure v

feltBinOp :: Ctx -> FeltOp -> Maybe Integer -> Result
feltBinOp ctx op constArg = do
  cells <- singles (maybe 2 (const 1) constArg) ctx
  buildFromCasm ctx $ do
    (a, b) <- case (cells, constArg) of
      ([a0, b0], Nothing) -> (,) <$> inputDeref a0 <*> inputDerefOrImm b0
      ([a0], Just c) -> (,) <$> inputDeref a0 <*> constVar c
      _ -> internal "wrong argument count"
    res <- case op of
      FAdd -> binOp CAdd a b
      FSub -> binOp CSub a b
      FMul -> binOp CMul a b
      FDiv -> do
        r <- tempvar
        assertBinOp r CDiv a b
        pure r
    pure [("Fallthrough", [[res]], Nothing)]

isZero :: Ctx -> Result
isZero ctx = do
  v0 <- one1 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    value <- inputDeref v0
    jumpNz value "Target"
    pure [("Fallthrough", [], Nothing), ("Target", [[value]], Just t)]

cellEq :: Ctx -> Result
cellEq ctx = do
  (a0, b0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    a <- inputDeref a0
    b <- inputDerefOrImm b0
    diff <- tempvar
    assertBinOp diff CSub a b
    jumpNz diff "NotEqual"
    jump "Equal"
    label "NotEqual"
    pure [("Fallthrough", [], Nothing), ("Equal", [], Just t)]

smallWideMul :: Ctx -> Result
smallWideMul ctx = do
  (a0, b0) <- two2 ctx
  buildFromCasm ctx $ do
    a <- inputDeref a0
    b <- inputDerefOrImm b0
    res <- binOp CMul a b
    pure [("Fallthrough", [[res]], Nothing)]

smallOverflowingAdd :: Ctx -> Integer -> Result
smallOverflowingAdd ctx limit = do
  (rc0, a0, b0) <- three3 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 0 rc0
    a <- inputDeref a0
    b <- inputDeref b0
    noOverflow <- tempvar
    deferred <- binOp CAdd a b
    limitFixer <- constVar (u128Max - limit + 1)
    limitV <- constVar limit
    hint "TestLessThan" [("lhs", deferred), ("rhs", limitV)] [("dst", noOverflow)]
    jumpNz noOverflow "NoOverflow"
    tempSum <- tempvar
    assertEq tempSum deferred
    fixed <- tempvar
    assertBinOp fixed CSub tempSum limitV
    writeRc rc fixed
    jump "Target"
    label "NoOverflow"
    tempFixed <- tempvar
    aPlusB <- tempvar
    assertEq aPlusB deferred
    assertBinOp tempFixed CAdd aPlusB limitFixer
    writeRc rc tempFixed
    pure [("Fallthrough", [[rc], [aPlusB]], Nothing), ("Target", [[rc], [fixed]], Just t)]

u128OverflowingAdd :: Ctx -> Result
u128OverflowingAdd ctx = do
  (rc0, a0, b0) <- three3 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 0 rc0
    a <- inputDeref a0
    b <- inputDeref b0
    noOverflow <- tempvar
    aPlusB <- tempvar
    assertBinOp aPlusB CAdd a b
    limitV <- constVar u128Bound
    hint "TestLessThan" [("lhs", aPlusB), ("rhs", limitV)] [("dst", noOverflow)]
    jumpNz noOverflow "NoOverflow"
    wrapping <- tempvar
    assertBinOp wrapping CSub aPlusB limitV
    writeRc rc wrapping
    jump "Target"
    label "NoOverflow"
    writeRc rc aPlusB
    pure [("Fallthrough", [[rc], [aPlusB]], Nothing), ("Target", [[rc], [wrapping]], Just t)]

-- | Upstream @SmallDiffHelper@ with @build_small_diff@.
smallDiff :: Ctx -> Integer -> Result
smallDiff ctx limit = do
  (rc0, a0, b0) <- three3 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 0 rc0
    a <- inputDeref a0
    b <- inputDeref b0
    aGeB <- tempvar
    aMinusB <- tempvar
    assertBinOp aMinusB CSub a b
    u128Limit <- constVar u128Bound
    limitV <- constVar limit
    hint "TestLessThan" [("lhs", aMinusB), ("rhs", limitV)] [("dst", aGeB)]
    jumpNz aGeB "NoOverflow"
    fixed <- tempvar
    assertBinOp fixed CAdd aMinusB u128Limit
    writeRc rc fixed
    wrapping <- binOp CAdd aMinusB limitV
    jump "Overflow"
    label "NoOverflow"
    writeRc rc aMinusB
    let overflowRes = if limit == u128Bound then fixed else wrapping
    pure $ case lfKind (cxLibfunc ctx) of
      KReserveGas -> [("Fallthrough", [[rc], [aMinusB], [b]], Nothing), ("Overflow", [[rc], [a]], Just t)]
      _ -> [("Fallthrough", [[rc], [aMinusB]], Nothing), ("Overflow", [[rc], [overflowRes]], Just t)]

divRem :: Ctx -> Range -> Range -> Result
divRem ctx lhs rhs = do
  (rc0, a0, b0) <- three3 ctx
  alg <- maybe (Left (Internal "no div_rem algorithm")) Right (divRemAlgorithm lhs rhs)
  let slack = case alg of
        KnownSmallRhs -> 2
        _ -> 3
  buildFromCasm ctx $ do
    rc <- inputBuffer slack rc0
    a <- inputDeref a0
    b <- inputDeref b0
    rPlus1 <- tempvar
    bMinusRMinus1 <- tempvar
    (qIsSmall, bOrQ) <- case alg of
      KnownSmallRhs -> pure (Nothing, Nothing)
      KnownSmallQuotient _ -> (\v -> (Nothing, Just v)) <$> tempvar
      KnownSmallLhs _ -> do
        s <- tempvar
        v <- tempvar
        pure (Just s, Just v)
    bq <- tempvar
    q <- tempvar
    r <- tempvar
    hint "DivMod" [("lhs", a), ("rhs", b)] [("quotient", q), ("remainder", r)]
    let qAfter = case alg of
          KnownSmallRhs -> True
          _ -> False
    unless qAfter (writeRc rc q)
    writeRc rc r
    one <- constVar 1
    assertBinOp rPlus1 CAdd r one
    assertBinOp bMinusRMinus1 CSub b rPlus1
    writeRc rc bMinusRMinus1
    when qAfter (writeRc rc q)
    case (alg, qIsSmall, bOrQ) of
      (KnownSmallRhs, _, _) -> pure ()
      (KnownSmallQuotient qUpper, _, Just v) -> do
        c <- constVar (u128Bound - qUpper)
        assertBinOp v CAdd q c
        writeRc rc v
      (KnownSmallLhs root, Just small, Just v) -> do
        limiter <- constVar root
        hint "TestLessThan" [("lhs", q), ("rhs", limiter)] [("dst", small)]
        c <- constVar (u128Bound - root)
        jumpNz small "QIsSmall"
        assertBinOp v CAdd b c
        jump "VerifyBQ"
        label "QIsSmall"
        assertBinOp v CAdd q c
        label "VerifyBQ"
        writeRc rc v
      _ -> internal "div_rem variables"
    assertBinOp bq CMul b q
    assertBinOp a CAdd bq r
    pure [("Fallthrough", [[rc], [q], [r]], Nothing)]

-- | Upstream @build_sqrt@ (@int/unsigned.rs@).
uintSqrt :: Ctx -> Result
uintSqrt ctx = do
  (rc0, v0) <- two2 ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 3 rc0
    value <- inputDeref v0
    fixedRoot <- tempvar
    rootSquared <- tempvar
    valueMinusRootSquared <- tempvar
    rootTimesTwo <- tempvar
    diff <- tempvar
    root <- tempvar
    hint "SquareRoot" [("value", value)] [("dst", root)]
    fixer <- constVar (u128Max - (2 ^ (125 :: Int) - 1))
    assertBinOp fixedRoot CAdd root fixer
    writeRc rc root
    writeRc rc fixedRoot
    assertBinOp rootSquared CMul root root
    assertBinOp valueMinusRootSquared CSub value rootSquared
    writeRc rc valueMinusRootSquared
    assertBinOp rootTimesTwo CAdd root root
    assertBinOp diff CSub rootTimesTwo valueMinusRootSquared
    writeRc rc diff
    pure [("Fallthrough", [[rc], [root]], Nothing)]

-- | Upstream @build_u256_sqrt@ (@int/unsigned256.rs@).
u256Sqrt :: Ctx -> Result
u256Sqrt ctx = case refCells ctx of
  [[rc0], [low0, high0]] -> buildFromCasm ctx $ do
    rc <- inputBuffer 6 rc0
    valueLow <- inputDeref low0
    valueHigh <- inputDeref high0
    u64Limit <- constVar (2 ^ (64 :: Int))
    u128Limit <- constVar u128Bound
    u128MinusU65 <- constVar (u128Bound - 2 ^ (65 :: Int))
    u128Half <- constVar (2 ^ (127 :: Int))
    sqrt0 <- tempvar
    sqrt1 <- tempvar
    remainderLow <- tempvar
    remainderHigh <- tempvar
    geU128 <- tempvar
    hint
      "Uint256SquareRoot"
      [("value_low", valueLow), ("value_high", valueHigh)]
      [ ("sqrt0", sqrt0), ("sqrt1", sqrt1), ("remainder_low", remainderLow)
      , ("remainder_high", remainderHigh), ("sqrt_mul_2_minus_remainder_ge_u128", geU128)
      ]
    writeRc rc sqrt0
    writeRc rc sqrt1
    sqrtSum <- tempBinOp CAdd sqrt0 sqrt1
    a <- tempBinOp CAdd sqrtSum u128MinusU65
    writeRc rc a
    writeRc rc remainderLow
    assertBinOp remainderHigh CMul remainderHigh remainderHigh
    element0 <- tempBinOp CMul sqrt0 sqrt0
    accum0 <- tempBinOp CAdd remainderLow element0
    accum1 <- tempBinOp CSub accum0 valueLow
    accum2 <- tempBinOp CDiv accum1 u64Limit
    temp <- tempBinOp CAdd accum2 u128Half
    writeRc rc temp
    element1 <- tempBinOp CMul sqrt0 sqrt1
    accum3 <- tempBinOp CAdd accum2 element1
    accum4 <- tempBinOp CAdd accum3 element1
    accum5 <- tempBinOp CDiv accum4 u64Limit
    writeRc rc accum5
    accum6 <- tempBinOp CAdd accum5 remainderHigh
    element2 <- tempBinOp CMul sqrt1 sqrt1
    assertBinOp valueHigh CAdd accum6 element2
    shiftedSqrt1 <- tempBinOp CMul sqrt1 u64Limit
    root <- tempBinOp CAdd sqrt0 shiftedSqrt1
    shiftedRemainderHigh <- tempBinOp CMul remainderHigh u128Limit
    remainder <- tempBinOp CAdd remainderLow shiftedRemainderHigh
    sqrtMul2 <- tempBinOp CAdd root root
    sqrtMul2MinusRemainder <- tempBinOp CSub sqrtMul2 remainder
    fixed <- tempvar
    jumpNz geU128 "SqrtMul2MinusRemainderGeU128"
    writeRc rc sqrtMul2MinusRemainder
    jump "Done"
    label "SqrtMul2MinusRemainderGeU128"
    assertBinOp fixed CSub sqrtMul2MinusRemainder u128Limit
    writeRc rc fixed
    label "Done"
    pure [("Fallthrough", [[rc], [root]], Nothing)]
  _ -> Left (InvalidArgument "u256_sqrt takes a range check and a u256")

-- | Upstream @build_syscalls@ (@invocations/starknet/mod.rs@).
syscall :: Ctx -> String -> [Int] -> [Int] -> Result
syscall ctx selector inSizes outSizes = case refCells ctx of
  [g0] : [s0] : ins
    | map length ins == inSizes -> do
        t <- nonFallthroughTarget ctx
        let totalInput = sum inSizes + 2
            successSize = sum outSizes
            failureSize = 2
            maxOutput = max successSize failureSize
        buildFromCasm ctx $ do
          gas <- inputDeref g0
          system <- inputBuffer (totalInput + maxOutput + 2) s0
          original <- duplicateVar system
          selectorImm <- constVar (foldl (\acc ch -> acc * 256 + toInteger (fromEnum ch)) 0 selector)
          sel <- assertEqStoreTo selectorImm
          writeRc system sel
          writeRc system gas
          forM_ (concat ins) $ \cell -> inputDeref cell >>= writeRc system
          hint "SystemCall" [("system", original)] []
          updatedGas <- getRefAndInc system
          failureFlag <- getRefAndInc system >>= assertEqStoreTo
          let step (acc, sFinal, fFinal) i = do
                sFinal' <- if i == successSize then Just <$> duplicateVar system else pure sFinal
                fFinal' <- if i == failureSize then Just <$> duplicateVar system else pure fFinal
                r <- getRefAndInc system
                pure (acc <> [r], sFinal', fFinal')
          (responses, sFinal, fFinal) <- foldM step ([], Nothing, Nothing) [0 .. maxOutput - 1]
          let successFinal = fromMaybe system sFinal
              failureFinal = fromMaybe system fFinal
              chunks [] _ = []
              chunks (n : ns) rs = take n rs : chunks ns (drop n rs)
          jumpNz failureFlag "Failure"
          pure
            [ ("Fallthrough", [[updatedGas], [successFinal]] <> chunks outSizes responses, Nothing)
            , ("Failure", [[updatedGas], [failureFinal], take 2 responses], Just t)
            ]
  _ -> Left (InvalidArgument "a system call takes gas, system and its inputs")

-- | Upstream @build_u128_byte_reverse@ (@int/unsigned128.rs@).
u128ByteReverse :: Ctx -> Result
u128ByteReverse ctx = do
  (bw0, input0) <- two2 ctx
  buildFromCasm ctx $ do
    input <- inputDeref input0
    bw <- inputBuffer 20 bw0
    let masks =
          [ 0x00ff00ff00ff00ff00ff00ff00ff00ff
          , 0x00ffff0000ffff0000ffff0000ffff00
          , 0x00ffffffff00000000ffffffff000000
          , 0x00ffffffffffffffff00000000000000
          ]
        step (temp, shift) maskImm = do
          writeRc bw temp
          maskC <- constVar maskImm
          shiftC <- constVar (shift - 1)
          mask <- assertEqStoreTo maskC
          writeRc bw mask
          andV <- getRefAndInc bw >>= assertEqStoreTo
          _ <- getRefAndInc bw
          _ <- getRefAndInc bw
          shifted <- tempBinOp CMul andV shiftC
          x <- tempBinOp CAdd temp shifted
          pure (x, shift * shift)
    (final, _) <- foldM step (input, 2 ^ (16 :: Int)) masks
    inverse <- constVar (negate 0x800000000000011000000000000000000)
    result <- binOp CMul final inverse
    pure [("Fallthrough", [[bw], [result]], Nothing)]

-- Elliptic curve (upstream @invocations/ec.rs@) ------------------------------------------------

-- | Upstream @EcPointType::BETA@.
ecBeta :: Integer
ecBeta = 0x6f21413efbe40de150e596d72f7a8c5609ad26c15c915c1f4cdfcb99cee9e89

-- | Upstream @compute_ec_equation@: @lhs = y^2@, @rhs = x^3 + x + beta@.
ecEquation :: Var -> Var -> (Var, Var, Var) -> Var -> Var -> Casm ()
ecEquation x y aux lhs rhs = do
  assertBinOp lhs CMul y y
  ecRhs x aux rhs

ecRhs :: Var -> (Var, Var, Var) -> Var -> Casm ()
ecRhs x (x2, x3, alphaXPlusBeta) rhs = do
  beta <- constVar ecBeta
  assertBinOp x2 CMul x x
  assertBinOp x3 CMul x2 x
  assertBinOp alphaXPlusBeta CAdd x beta
  assertBinOp rhs CAdd x3 alphaXPlusBeta

-- | Upstream @add_ec_points_inner@.
ecAddInner :: (Var, Var) -> Var -> Var -> Var -> Casm (Var, Var)
ecAddInner (x0, y0) x1 numerator denominator = do
  slope <- tempBinOp CDiv numerator denominator
  slope2 <- tempBinOp CMul slope slope
  sumX <- tempBinOp CAdd x0 x1
  xDiff <- tempvar
  slopeTimesXChange <- tempvar
  resultX <- tempvar
  resultY <- tempvar
  assertBinOp resultX CSub slope2 sumX
  assertBinOp xDiff CSub x0 resultX
  assertBinOp slopeTimesXChange CMul slope xDiff
  assertBinOp resultY CSub slopeTimesXChange y0
  pure (resultX, resultY)

ecUnary :: Ctx -> Bool -> Result
ecUnary ctx testZero = case refCells ctx of
  [[x0, y0]] -> do
    target <- if testZero then Just <$> nonFallthroughTarget ctx else pure Nothing
    buildFromCasm ctx $ do
      x <- inputDeref x0
      y <- inputDeref y0
      if testZero
        then do
          jumpNz y "Finite"
          pure [("Fallthrough", [], Nothing), ("Finite", [[x,y]], target)]
        else do
          minusOne <- constVar (-1)
          negY <- binOp CMul y minusOne
          pure [("Fallthrough", [[x,negY]], Nothing)]
  _ -> Left (InvalidArgument "expected point coordinates")

ecFromX :: Ctx -> Result
ecFromX ctx = do
  (rc0, x0) <- two2 ctx
  target <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 2 rc0
    x <- inputDeref x0
    rhs <- tempvar
    powers <- (,,) <$> tempvar <*> tempvar <*> tempvar
    ecRhs x powers rhs
    y <- tempvar
    hint "FieldSqrt" [("val",rhs)] [("sqrt",y)]
    square <- tempBinOp CMul y y
    diff <- tempBinOp CSub square rhs
    jumpNz diff "NonResidue"
    jump "CanonicalRoot"
    label "NonResidue"
    three <- constVar 3
    assertBinOp square CMul rhs three
    jump "NoPoint"
    label "CanonicalRoot"
    aux <- (,,,) <$> tempvar <*> tempvar <*> tempvar <*> tempvar
    validateUnderLimit1 (quot (primeP + 1) 2) y rc aux
    pure [("Fallthrough", [[rc],[x,y]], Nothing), ("NoPoint", [[rc]], Just target)]

ecAdd :: Ctx -> Result
ecAdd ctx = case refCells ctx of
  [[sx0, sy0, ptr0], [px0, py0]] -> buildFromCasm ctx $ do
    px <- inputDeref px0
    py <- inputDeref py0
    sx <- inputDeref sx0
    sy <- inputDeref sy0
    ptr <- inputDeref ptr0
    dx <- tempBinOp CSub px sx
    jumpNz dx "Different"
    fail'
    label "Different"
    dy <- tempBinOp CSub py sy
    (rx, ry) <- ecAddInner (px, py) sx dy dx
    pure [("Fallthrough", [[rx,ry,ptr]], Nothing)]
  _ -> Left (InvalidArgument "ec_state_add expects a state and a point")

ecTryNew :: Ctx -> Result
ecTryNew ctx = do
  (x0, y0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    x <- inputDeref x0
    y <- inputDeref y0
    y2 <- tempvar
    expectedY2 <- tempvar
    aux0 <- tempvar
    aux1 <- tempvar
    aux2 <- tempvar
    ecEquation x y (aux0, aux1, aux2) y2 expectedY2
    diff <- tempBinOp CSub y2 expectedY2
    jumpNz diff "NotOnCurve"
    pure [("Fallthrough", [[x, y]], Nothing), ("NotOnCurve", [], Just t)]

ecUnwrap :: Ctx -> Result
ecUnwrap ctx = case refCells ctx of
  [[x0, y0]] -> buildFromCasm ctx $ do
    x <- inputDeref x0
    y <- inputDeref y0
    pure [("Fallthrough", [[x], [y]], Nothing)]
  _ -> Left (InvalidArgument "ec_point_unwrap takes a point")

ecStateInit :: Ctx -> Result
ecStateInit ctx = buildFromCasm ctx $ do
  y2 <- tempvar
  aux0 <- tempvar
  aux1 <- tempvar
  aux2 <- tempvar
  randomX <- tempvar
  randomY <- tempvar
  randomPtr <- tempvar
  hint "RandomEcPoint" [] [("x", randomX), ("y", randomY)]
  size <- constVar 2
  hint "AllocConstantSize" [("size", size)] [("dst", randomPtr)]
  doubleDeref randomPtr 0 >>= assertEq randomX
  doubleDeref randomPtr 1 >>= assertEq randomY
  ecEquation randomX randomY (aux0, aux1, aux2) y2 y2
  pure [("Fallthrough", [[randomX, randomY, randomPtr]], Nothing)]

ecStateAddMul :: Ctx -> Result
ecStateAddMul ctx = case refCells ctx of
  [[ec0], [sx0, sy0, ptr0], [m0], [px0, py0]] -> buildFromCasm ctx $ do
    ec <- inputBuffer 6 ec0
    sx <- inputDeref sx0
    sy <- inputDeref sy0
    randomPtr <- inputDeref ptr0
    px <- inputDeref px0
    py <- inputDeref py0
    m <- inputDeref m0
    writeRc ec sx
    writeRc ec sy
    writeRc ec px
    writeRc ec py
    writeRc ec m
    resultX <- getRefAndInc ec
    resultY <- getRefAndInc ec
    pure [("Fallthrough", [[ec], [resultX, resultY, randomPtr]], Nothing)]
  _ -> Left (InvalidArgument "ec_state_add_mul takes a builtin, a state, a scalar and a point")

ecStateFinalize :: Ctx -> Result
ecStateFinalize ctx = case refCells ctx of
  [[x0, y0, ptr0]] -> do
    t <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      x <- inputDeref x0
      y <- inputDeref y0
      randomPtr <- inputDeref ptr0
      randomX <- doubleDeref randomPtr 0 >>= assertEqStoreTo
      randomY <- doubleDeref randomPtr 1 >>= assertEqStoreTo
      denominator <- tempBinOp CSub x randomX
      jumpNz denominator "NotSameX"
      assertEq y randomY
      jump "SumIsInfinity"
      label "NotSameX"
      numerator <- tempBinOp CAdd y randomY
      (resultX, resultY) <- ecAddInner (x, y) randomX numerator denominator
      pure [("Fallthrough", [[resultX, resultY]], Nothing), ("SumIsInfinity", [], Just t)]
  _ -> Left (InvalidArgument "ec_state_try_finalize_nz takes a state")

u128GuaranteeMul :: Ctx -> Result
u128GuaranteeMul ctx = do
  (a0, b0) <- two2 ctx
  buildFromCasm ctx $ do
    a <- inputDeref a0
    b <- inputDeref b0
    high <- tempvar
    low <- tempvar
    hint "WideMul128" [("lhs", a), ("rhs", b)] [("high", high), ("low", low)]
    addAp 2
    pure [("Fallthrough", [[high], [low], [a, b, high, low]], Nothing)]

u128MulGuaranteeVerify :: Ctx -> Result
u128MulGuaranteeVerify ctx = case refCells ctx of
  [[rc0], [a0, b0, high0, low0]] -> buildFromCasm ctx $ do
    rc <- inputBuffer 8 rc0
    a <- inputDeref a0
    b <- inputDeref b0
    resHigh <- inputDeref high0
    resLow <- inputDeref low0
    a0' <- tempvar
    a1 <- tempvar
    u64Limit <- constVar (2 ^ (64 :: Int))
    hint "DivMod" [("lhs", a), ("rhs", u64Limit)] [("quotient", a1), ("remainder", a0')]
    u64UpperFixer <- constVar (u128Max - (2 ^ (64 :: Int) - 1))
    fixedA0 <- tempvar
    assertBinOp fixedA0 CAdd a0' u64UpperFixer
    writeRc rc fixedA0
    writeRc rc a0'
    writeRc rc a1
    a1Times <- tempvar
    assertBinOp a1Times CMul a1 u64Limit
    assertBinOp a CAdd a1Times a0'
    a0b <- tempvar
    assertBinOp a0b CMul a0' b
    a1b <- tempvar
    assertBinOp a1b CMul a1 b
    partialUpper <- tempvar
    bottom <- tempvar
    hint "DivMod" [("lhs", a1b), ("rhs", u64Limit)] [("quotient", partialUpper), ("remainder", bottom)]
    fixedBottom <- tempvar
    assertBinOp fixedBottom CAdd bottom u64UpperFixer
    writeRc rc fixedBottom
    writeRc rc bottom
    writeRc rc partialUpper
    upperTimes <- tempvar
    assertBinOp upperTimes CMul partialUpper u64Limit
    assertBinOp a1b CAdd upperTimes bottom
    shiftedBottom <- tempvar
    assertBinOp shiftedBottom CMul bottom u64Limit
    carry <- tempvar
    fixedCarry <- tempvar
    shiftedCarry <- tempvar
    lower <- tempvar
    assertBinOp lower CAdd a0b shiftedBottom
    u128Limit <- constVar u128Bound
    hint "DivMod" [("lhs", lower), ("rhs", u128Limit)] [("quotient", carry), ("remainder", resLow)]
    carryFixer <- constVar (u128Max - (2 ^ (65 :: Int) - 1))
    assertBinOp fixedCarry CAdd carry carryFixer
    writeRc rc fixedCarry
    writeRc rc carry
    writeRc rc resLow
    assertBinOp shiftedCarry CMul carry u128Limit
    assertBinOp lower CAdd shiftedCarry resLow
    assertBinOp resHigh CAdd partialUpper carry
    pure [("Fallthrough", [[rc]], Nothing)]
  _ -> Left (InvalidArgument "u128_mul_guarantee_verify arguments")

downcast :: Ctx -> Range -> Bool -> Bool -> Result
downcast ctx to above below = do
  (rc0, v0) <- two2 ctx
  if not above && not below
    then build ctx [] [] [[[rc0], [v0]], [[rc0]]]
    else do
      t <- nonFallthroughTarget ctx
      buildFromCasm ctx $ do
        rc <- inputBuffer 1 rc0
        value <- inputDeref v0
        case (above, below) of
          (True, False) -> directional True rc value (rangeUpper to)
          (False, True) -> directional False rc value (rangeLower to)
          _ -> both rc value
        pure [("Fallthrough", [[rc], [value]], Nothing), ("Failure", [[rc]], Just t)]
  where
    directional isAbove rc value bound = do
      minusBound <- constVar (negate bound)
      diff <- binOp CAdd value minusBound
      isValid <- tempvar
      rcBound <- constVar u128Bound
      (outOfRange, inRange) <-
        if isAbove
          then do
            hint "TestLessThanOrEqual" [("lhs", rcBound), ("rhs", diff)] [("dst", isValid)]
            pure (validateGe, validateLt)
          else do
            hint "TestLessThan" [("lhs", diff), ("rhs", rcBound)] [("dst", isValid)]
            pure (validateLt, validateGe)
      jumpNz isValid "Success"
      outOfRange rc value bound
      jump "Failure"
      label "Success"
      inRange rc value bound
    both rc value = do
      minusMin <- constVar (negate (rangeLower to))
      canonical <- binOp CAdd value minusMin
      isValid <- tempvar
      size <- constVar (rangeSize to)
      hint "TestLessThan" [("lhs", canonical), ("rhs", size)] [("dst", isValid)]
      jumpNz isValid "Success"
      rcBound <- constVar u128Bound
      isOverflowAbove <- tempvar
      hint "TestLessThan" [("lhs", canonical), ("rhs", rcBound)] [("dst", isOverflowAbove)]
      jumpNz isOverflowAbove "OverflowAbove"
      padded (validateLt rc value (rangeLower to))
      jump "Failure"
      label "OverflowAbove"
      padded (validateGe rc value (rangeUpper to))
      jump "Failure"
      label "Success"
      validateGe rc value (rangeLower to)
      validateLt rc value (rangeUpper to)
    padded :: Casm () -> Casm ()
    padded body = do
      prev <- currApChange
      body
      now <- currApChange
      when (prev == now) (() <$ tempvar)

validateLt :: Var -> Var -> Integer -> Casm ()
validateLt rc value bound = do
  shift <- constVar (u128Bound - bound)
  shifted <- maybeTempvarBinOp CAdd value shift
  writeRc rc shifted

validateGe :: Var -> Var -> Integer -> Casm ()
validateGe rc value bound = do
  b <- constVar bound
  shifted <- maybeTempvarBinOp CSub value b
  writeRc rc shifted

arrayNew :: Ctx -> Result
arrayNew ctx = do
  unless (null (cxRefs ctx)) (Left (InvalidArgument "array_new takes no arguments"))
  buildFromCasm ctx $ do
    start <- tempvar
    hint "AllocSegment" [] [("dst", start)]
    addAp 1
    pure [("Fallthrough", [[start, start]], Nothing)]

arrayAppend :: Ctx -> Result
arrayAppend ctx = case refCells ctx of
  [[s0, e0], elemCells] -> buildFromCasm ctx $ do
    start <- inputBuffer 0 s0
    end <- inputBuffer (length elemCells) e0
    forM_ elemCells $ \c -> do
      v <- inputDeref c
      writeRc end v
    pure [("Fallthrough", [[start, end]], Nothing)]
  _ -> Left (InvalidArgument "array_append arguments")

u128Max :: Integer
u128Max = u128Bound - 1


-- Gas ---------------------------------------------------------------------------------------

-- | Upstream @get_pointer_after_program_code@ with offset 1 (the builtin cost table pointer
-- after the program), as pre-instructions, and the variable holding the pointer.
costTablePointer :: ([CasmInstr], [Reloc], Casm Var)
costTablePointer =
  ( [ instr (Call True (Imm 0)) False
    , instr (AssertEq (CellRef Ap 0) (ResBinOp OpAdd (CellRef Ap (-1)) (Imm 1))) True
    ]
  , [Reloc 0 RelEndOfProgram, Reloc 1 RelEndOfProgram]
  , increaseApChange 3 >> addVar (EDoubleDeref (CellRef Ap 2) 0)
  )

usesBuiltinTokens :: Ctx -> Bool
usesBuiltinTokens ctx = any ((> 0) . tokenUsage ctx) precostTokens

-- | Upstream @add_get_total_requested_count_code@: returns the variable holding the total.
totalRequested :: Ctx -> Var -> Casm Var
totalRequested ctx builtinCost = do
  start <- constVar (toInteger (tokenUsage ctx TConst))
  go start precostTokens
  where
    go total [] = pure total
    go total (t : rest) = case tokenUsage ctx t of
      0 -> go total rest
      count -> do
        single <- doubleDeref builtinCost (fromIntegral (tokenOffset t)) >>= assertEqStoreTo
        multi <-
          if count /= 1
            then do
              c <- constVar (toInteger count)
              m <- tempvar
              assertBinOp m CMul single c
              pure m
            else pure single
        updated <- tempvar
        assertBinOp updated CAdd multi total
        go updated rest

withdrawGas :: Ctx -> Result
withdrawGas ctx = do
  (rc0, gas0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  if usesBuiltinTokens ctx
    then do
      let (pre, preRelocs, fetch) = costTablePointer
      buildFromCasmPre ctx pre preRelocs $ do
        rc <- inputBuffer 1 rc0
        gas <- inputDeref gas0
        ptr <- fetch
        costs <- tempvar
        assertEq costs ptr
        withdrawGivenTable ctx t rc gas costs
    else buildFromCasm ctx $ do
      rc <- inputBuffer 1 rc0
      gas <- inputDeref gas0
      let requested = toInteger (tokenUsage ctx TConst)
      hasEnough <- tempvar
      requestedImm <- constVar requested
      hint "TestLessThanOrEqual" [("lhs", requestedImm), ("rhs", gas)] [("dst", hasEnough)]
      jumpNz hasEnough "HasEnoughGas"
      fixV <- constVar (u128Bound - requested)
      diff <- tempvar
      assertBinOp diff CAdd gas fixV
      writeRc rc diff
      jump "Failure"
      label "HasEnoughGas"
      updated <- tempvar
      assertBinOp updated CSub gas requestedImm
      writeRc rc updated
      pure [("Fallthrough", [[rc], [updated]], Nothing), ("Failure", [[rc], [gas]], Just t)]

withdrawGasAll :: Ctx -> Result
withdrawGasAll ctx = do
  (rc0, gas0, costs0) <- three3 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 1 rc0
    gas <- inputDeref gas0
    costs <- inputDeref costs0
    withdrawGivenTable ctx t rc gas costs

-- | Upstream @build_withdraw_gas_given_cost_table@.
withdrawGivenTable :: Ctx -> Int -> Var -> Var -> Var -> Casm [Exit]
withdrawGivenTable ctx t rc gas costs = do
  total <- totalRequested ctx costs
  hasEnough <- tempvar
  hint "TestLessThanOrEqual" [("lhs", total), ("rhs", gas)] [("dst", hasEnough)]
  jumpNz hasEnough "HasEnoughGas"
  diff <- tempvar
  assertBinOp diff CSub gas total
  limit <- constVar u128Bound
  fixed <- tempvar
  assertBinOp fixed CAdd diff limit
  writeRc rc fixed
  jump "Failure"
  label "HasEnoughGas"
  updated <- tempvar
  assertBinOp updated CSub gas total
  writeRc rc updated
  pure [("Fallthrough", [[rc], [updated]], Nothing), ("Failure", [[rc], [gas]], Just t)]

-- | Upstream @build_calculate_unspent_gas@ for @redeposit_gas@.
redepositGas :: Ctx -> Result
redepositGas ctx = do
  let query = lfKind (cxLibfunc ctx) == KUnspentGas
  gas0 <- one1 ctx
  if not (usesBuiltinTokens ctx)
    then do
      c <- maybe (Left (InvalidArgument "redeposit_gas counter is not a deref")) Right (toDeref gas0)
      let total = addWithConst c (toInteger (tokenUsage ctx TConst))
      build ctx [] [] [if query then [[gas0], [total]] else [[total]]]
    else do
      let (pre, preRelocs, fetch) = costTablePointer
      buildFromCasmPre ctx pre preRelocs $ do
        gas <- inputDeref gas0
        ptr <- fetch
        costs <- tempvar
        assertEq costs ptr
        total <- totalRequested ctx costs
        updated <- binOp CAdd gas total
        pure [("Fallthrough", if query then [[gas], [updated]] else [[updated]], Nothing)]

getBuiltinCosts :: Ctx -> Result
getBuiltinCosts ctx = do
  let (pre, preRelocs, fetch) = costTablePointer
  buildFromCasmPre ctx pre preRelocs $ do
    ptr <- fetch
    pure [("Fallthrough", [[ptr]], Nothing)]

-- Bounded integers ----------------------------------------------------------------------------

boundedIntTrim :: Ctx -> Integer -> Result
boundedIntTrim ctx trimmed = do
  v0 <- one1 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    value <- inputDeref v0
    c <- constVar trimmed
    diff <- maybeTempvarBinOp CSub value c
    jumpNz diff "Target"
    pure [("Fallthrough", [], Nothing), ("Target", [[value]], Just t)]

boundedIntConstrain :: Ctx -> Integer -> Result
boundedIntConstrain ctx boundary = do
  (rc0, v0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 1 rc0
    value <- inputDeref v0
    underFixer <- constVar (u128Bound - boundary)
    rcBound <- constVar u128Bound
    minusBoundary <- constVar (negate boundary)
    isUnder <- tempvar
    canonical <- binOp CAdd value minusBoundary
    hint "TestLessThanOrEqual" [("lhs", rcBound), ("rhs", canonical)] [("dst", isUnder)]
    jumpNz isUnder "Under"
    shifted <- maybeTempvar canonical
    writeRc rc shifted
    jump "Over"
    label "Under"
    shifted' <- maybeTempvarBinOp CAdd value underFixer
    writeRc rc shifted'
    pure [("Fallthrough", [[rc], [value]], Nothing), ("Over", [[rc], [value]], Just t)]

enumFromBoundedInt :: Ctx -> Int -> Result
enumFromBoundedInt ctx n
  | n <= 2 = identity ctx
  | otherwise = do
      v0 <- one1 ctx
      buildFromCasm ctx $ do
        value <- inputDeref v0
        let m = (toInteger (2 * n - 1) * ((primeP + 1) `div` 2)) `mod` primeP
        mV <- constVar m
        negTwo <- constVar (-2)
        vm <- tempvar
        assertBinOp vm CSub value mV
        selector <- binOp CMul vm negTwo
        pure [("Fallthrough", [[selector]], Nothing)]

-- Builtins and small libfuncs -------------------------------------------------------------------

-- | Upstream @build_bitwise@.
bitwise :: Ctx -> Result
bitwise ctx = do
  (bw0, x0, y0) <- three3 ctx
  buildFromCasm ctx $ do
    x <- inputDeref x0
    y <- inputDeref y0
    bw <- inputBuffer 4 bw0
    writeRc bw x
    writeRc bw y
    andV <- getRefAndInc bw
    xorV <- getRefAndInc bw
    orV <- getRefAndInc bw
    pure [("Fallthrough", [[bw], [andV], [xorV], [orV]], Nothing)]

-- | Upstream @build_pedersen_hash@.
pedersen :: Ctx -> Result
pedersen ctx = do
  (p0, x0, y0) <- three3 ctx
  buildFromCasm ctx $ do
    x <- inputDeref x0
    y <- inputDeref y0
    p <- inputBuffer 2 p0
    writeRc p x
    writeRc p y
    r <- getRefAndInc p
    pure [("Fallthrough", [[p], [r]], Nothing)]

-- | Upstream @build_poseidon_permutation@.
hadesPermutation :: Ctx -> Result
hadesPermutation ctx = do
  cells <- singles 4 ctx
  case cells of
    [p0, a0, b0, c0] -> buildFromCasm ctx $ do
      s0 <- inputDeref a0
      s1 <- inputDeref b0
      s2 <- inputDeref c0
      p <- inputBuffer 5 p0
      writeRc p s0
      writeRc p s1
      writeRc p s2
      r0 <- getRefAndInc p
      r1 <- getRefAndInc p
      r2 <- getRefAndInc p
      pure [("Fallthrough", [[p], [r0], [r1], [r2]], Nothing)]
    _ -> Left (Internal "argument count")

-- Only the intermediates need temporary cells. The consumer can
-- materialise the result directly in its own destination.
boolean :: Ctx -> Kind -> Result
boolean ctx op = case refCells ctx of
  [[x0], [y0]] -> buildFromCasm ctx $ do
    x <- inputDeref x0
    y <- inputDeref y0
    result <- case op of
      KBoolOr -> do
        total <- tempBinOp CAdd x y
        productXY <- tempBinOp CMul x y
        binOp CSub total productXY
      KBoolXor -> do
        difference <- tempBinOp CSub x y
        binOp CMul difference difference
      _ -> binOp CMul x y
    pure [("Fallthrough", [[result]], Nothing)]
  _ -> Left (InvalidArgument "binary boolean operands")

boxedFields :: Ctx -> [TypeId] -> Result
boxedFields ctx fields = do
  value <- one1 ctx
  let invalid = InvalidArgument "boxed struct pointer"
  (base, offset) <- maybe (Left invalid) Right (toDerefWithOffset value)
  sizes <- traverse (sized ctx) fields
  let starts = scanl (+) offset (map toInteger sizes)
  unless (all (\k -> k >= -32768 && k <= 32767) starts) (Left invalid)
  build ctx [] [] [[ [addWithConst base k] | k <- take (length fields) starts ]]

-- | Upstream @build_bool_not@.
boolNot :: Ctx -> Result
boolNot ctx = do
  a0 <- one1 ctx
  buildFromCasm ctx $ do
    a <- inputDeref a0
    oneImm <- constVar 1
    oneV <- tempvar
    assertEq oneV oneImm
    res <- binOp CSub oneV a
    pure [("Fallthrough", [[res]], Nothing)]

-- | Upstream @build_unbox@.
unbox :: Ctx -> TypeId -> Result
unbox ctx t = do
  size <- sized ctx t
  c0 <- one1 ctx
  ptr <- maybe (Left (InvalidArgument "unbox operand is not a deref")) Right (toDeref c0)
  build ctx [] [] [[[EDoubleDeref ptr (fromIntegral i) | i <- [0 .. size - 1]]]]

-- | Upstream @build_nullable_null@.
nullValue :: Ctx -> Result
nullValue ctx = do
  unless (null (cxRefs ctx)) (Left (InvalidArgument "null takes no arguments"))
  build ctx [] [] [[[EImm 0]]]

-- | Upstream @build_nullable_match_nullable@: an is-zero test on the pointer.
matchNullable :: Ctx -> Result
matchNullable ctx = do
  c0 <- one1 ctx
  _ <- maybe (Left (InvalidArgument "match_nullable operand is not a deref")) Right (toDeref c0)
  isZero ctx

-- | Upstream @build_as_box@.
constAsBox :: Ctx -> Int -> TypeId -> Result
constAsBox ctx seg ty =
  build
    ctx
    [ instr (Call True (Imm 0)) False
    , instr (AssertEq (CellRef Ap 0) (ResBinOp OpAdd (CellRef Ap (-1)) (Imm 1))) True
    ]
    [Reloc 0 (RelSegment seg), Reloc 1 (RelConst seg ty)]
    [[[EDeref (CellRef Ap (-1))]]]

-- | Upstream @validate_under_limit::<1>@.
validateUnderLimit1 :: Integer -> Var -> Var -> (Var, Var, Var, Var) -> Casm ()
validateUnderLimit1 limit value rc (x, y, xPart, yFixed) = do
  let aImm = limit `div` u128Max
      bImm = limit `mod` u128Max
  a <- constVar aImm
  bFix <- constVar (u128Max - bImm + 1)
  maxX <- constVar u128Max
  hint "LinearSplit" [("value", value), ("scalar", a), ("max_x", maxX)] [("x", x), ("y", y)]
  assertBinOp xPart CMul x a
  assertBinOp value CAdd xPart y
  writeRc rc x
  writeRc rc y
  assertBinOp yFixed CAdd y bFix
  writeRc rc yFixed

-- | Upstream @validate_under_limit::<2>@: jumps to the exit @Done@ unless @x = 2**128 - 1@, which
-- the range checks make impossible.
validateUnderLimit2 :: Integer -> Var -> Var -> (Var, Var, Var, Var, Var) -> Casm ()
validateUnderLimit2 limit value rc (x, y, xPart, yFixed, diff) = do
  let aImm = limit `div` (u128Max - 1)
      bImm = limit `mod` (u128Max - 1)
  a <- constVar aImm
  bFix <- constVar (u128Max - bImm + 1)
  maxX1 <- constVar u128Max
  maxX2 <- constVar (u128Max - 1)
  hint "LinearSplit" [("value", value), ("scalar", a), ("max_x", maxX2)] [("x", x), ("y", y)]
  assertBinOp xPart CMul x a
  assertBinOp value CAdd xPart y
  writeRc rc y
  assertBinOp yFixed CAdd y bFix
  writeRc rc yFixed
  writeRc rc x
  assertBinOp diff CSub x maxX1
  jumpNz diff "Done"
  fail'

-- | Upstream @build_felt252_range_reduction@ onto @[lower, upper)@, with @verify_optimal_range@.
feltRangeReduction :: Ctx -> Integer -> Integer -> Result
feltRangeReduction ctx lower upper = do
  (rc0, v0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 0 rc0
    value <- inputDeref v0
    sizeV <- constVar (upper - lower)
    minusLower <- constVar (negate lower)
    rangeUpper <- constVar upper
    canonical <- binOp CAdd value minusLower
    inRange <- tempvar
    hint "TestLessThan" [("lhs", canonical), ("rhs", sizeV)] [("dst", inRange)]
    jumpNz inRange "InRange"
    validated <- maybeTempvarBinOp CSub value rangeUpper
    aux <- (,,,,) <$> tempvar <*> tempvar <*> tempvar <*> tempvar <*> tempvar
    validateUnderLimit2 (primeP - (upper - lower)) validated rc aux
    label "InRange"
    rcVal <- maybeTempvarBinOp CAdd value minusLower
    writeRc rc rcVal
    when (upper - lower < u128Bound) $ do
      fixer <- constVar (u128Bound - upper)
      rcVal' <- maybeTempvarBinOp CAdd value fixer
      writeRc rc rcVal'
    pure [("Fallthrough", [[rc], [value]], Nothing), ("Done", [[rc]], Just t)]

-- | Upstream @build_u256_is_zero@.
u256IsZero :: Ctx -> Result
u256IsZero ctx = case refCells ctx of
  [[x0, y0]] -> do
    t <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      x <- inputDeref x0
      y <- inputDeref y0
      jumpNz x "Target"
      jumpNz y "Target"
      pure [("Fallthrough", [], Nothing), ("Target", [[x, y]], Just t)]
  _ -> Left (Internal "u256_is_zero: expected one u256")

-- | Reduction into the storage base interval. The two mutually exclusive
-- range proofs share their temporary cells, with the result last on stack.
storageBase :: Ctx -> Result
storageBase ctx = do
  (rc0, addr0) <- two2 ctx
  let bound = 2 ^ (251 :: Int) - 256
  buildFromCasm ctx $ do
    rc <- inputBuffer 2 rc0
    addr <- inputDeref addr0
    aux@(x, y, xy, fixed) <- (,,,) <$> tempvar <*> tempvar <*> tempvar <*> tempvar
    diff <- tempvar
    small <- tempvar
    result <- tempvar
    limit <- constVar bound
    hint "TestLessThan" [("lhs", addr), ("rhs", limit)] [("dst", small)]
    jumpNz small "Keep"
    assertBinOp result CSub addr limit
    validateUnderLimit1 (primeP - bound) result rc aux
    jump "Done"
    label "Keep"
    assertEq result addr
    validateUnderLimit2 bound result rc (x, y, xy, fixed, diff)
    label "Done"
    pure [("Fallthrough", [[rc], [result]], Nothing)]

-- | Upstream @build_unsigned_try_from_felt252@.
unsignedTryFromFelt :: Ctx -> Int -> Result
unsignedTryFromFelt ctx bits = do
  (rc0, v0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  let bound = 2 ^ bits
  buildFromCasm ctx $ do
    rc <- inputBuffer 2 rc0
    value <- inputDeref v0
    aux <- (,,,) <$> tempvar <*> tempvar <*> tempvar <*> tempvar
    limit <- constVar bound
    isValid <- tempvar
    hint "TestLessThan" [("lhs", value), ("rhs", limit)] [("dst", isValid)]
    jumpNz isValid "IsValidValue"
    shifted <- tempvar
    assertBinOp shifted CSub value limit
    validateUnderLimit1 (primeP - bound) shifted rc aux
    jump "Failure"
    label "IsValidValue"
    validateUnderLimit1 bound value rc aux
    pure [("Fallthrough", [[rc], [value]], Nothing), ("Failure", [[rc]], Just t)]

-- | Upstream @build_u128_from_felt252@.
u128sFromFelt :: Ctx -> Result
u128sFromFelt ctx = do
  (rc0, v0) <- two2 ctx
  t <- nonFallthroughTarget ctx
  let maxX = 10633823966279327296825105735305134080
      maxY = 0
  buildFromCasm ctx $ do
    rc <- inputBuffer 3 rc0
    value <- inputDeref v0
    isU128 <- tempvar
    limit <- constVar u128Bound
    hint "TestLessThan" [("lhs", value), ("rhs", limit)] [("dst", isU128)]
    jumpNz isU128 "NoOverflow"
    x2128 <- tempvar
    xMinusMaxX <- tempvar
    rced <- tempvar
    x <- tempvar
    y <- tempvar
    hint "DivMod" [("lhs", value), ("rhs", limit)] [("quotient", x), ("remainder", y)]
    writeRc rc x
    writeRc rc y
    assertBinOp x2128 CMul x limit
    assertBinOp value CAdd x2128 y
    minusMaxX <- constVar (negate maxX)
    assertBinOp xMinusMaxX CAdd x minusMaxX
    jumpNz xMinusMaxX "XNotMaxX"
    leFix <- constVar (u128Bound - maxY - 1)
    assertBinOp rced CAdd y leFix
    jump "WriteRcedValue"
    label "XNotMaxX"
    ltFix <- constVar (u128Bound - maxX)
    assertBinOp rced CAdd x ltFix
    label "WriteRcedValue"
    writeRc rc rced
    jumpNz x "FailureHandle"
    fail'
    label "NoOverflow"
    writeRc rc value
    pure [("Fallthrough", [[rc], [value]], Nothing), ("FailureHandle", [[rc], [x], [y]], Just t)]

-- | Upstream @build_u256_divmod@.
u256Divmod :: Ctx -> Result
u256Divmod ctx = case refCells ctx of
  [[rc0], [n0, n1], [d0', d1']] -> buildFromCasm ctx $ do
    rc <- inputBuffer 5 rc0
    dividend0 <- inputDeref n0
    dividend1 <- inputDeref n1
    divisor0 <- inputDeref d0'
    divisor1 <- inputDeref d1'
    zero <- constVar 0
    oneV <- constVar 1
    u128MinusU64 <- constVar (u128Max - (2 ^ (64 :: Int) - 1))
    limit <- constVar u128Bound
    q0 <- tempvar
    q1 <- tempvar
    r0 <- tempvar
    r1 <- tempvar
    hint
      "Uint256DivMod"
      [("dividend0", dividend0), ("dividend1", dividend1), ("divisor0", divisor0), ("divisor1", divisor1)]
      [("quotient0", q0), ("quotient1", q1), ("remainder0", r0), ("remainder1", r1)]
    writeRc rc q0
    writeRc rc q1
    writeRc rc r0
    writeRc rc r1
    diff1 <- tempvar
    assertBinOp diff1 CSub divisor1 r1
    diff0 <- tempvar
    diff0Min1 <- tempvar
    jumpNz diff1 "HighDiff"
    assertBinOp diff0 CSub divisor0 r0
    assertBinOp diff0Min1 CSub diff0 oneV
    writeRc rc diff0Min1
    jump "After"
    label "HighDiff"
    addAp 1
    writeRc rc diff1
    label "After"
    lowV <- tempvar
    highV <- tempvar
    hint "WideMul128" [("lhs", q0), ("rhs", divisor0)] [("high", highV), ("low", lowV)]
    part0 <- tempvar
    assertBinOp part0 CAdd lowV r0
    part1 <- tempvar
    assertBinOp part1 CSub part0 dividend0
    leftover <- tempvar
    assertBinOp leftover CDiv part1 limit
    assertBinOp leftover CMul leftover leftover
    small <- tempvar
    large <- tempvar
    jumpNz q1 "DIVISOR1_EQ_ZERO"
    q0Lt <- tempvar
    hint "TestLessThan" [("lhs", q0), ("rhs", divisor1)] [("dst", q0Lt)]
    jumpNz q0Lt "QUOTIENT0_LESS_THAN_DIVISOR1"
    assertEq small divisor1
    assertEq large q0
    jump "MERGE"
    label "QUOTIENT0_LESS_THAN_DIVISOR1"
    assertEq small q0
    assertEq large divisor1
    jump "MERGE"
    label "DIVISOR1_EQ_ZERO"
    assertEq divisor1 zero
    q1Lt <- tempvar
    hint "TestLessThan" [("lhs", q1), ("rhs", divisor0)] [("dst", q1Lt)]
    jumpNz q1Lt "QUOTIENT1_LESS_THAN_DIVISOR0"
    assertEq small divisor0
    assertEq large q1
    jump "MERGE"
    label "QUOTIENT1_LESS_THAN_DIVISOR0"
    assertEq small q1
    assertEq large divisor0
    label "MERGE"
    smallFixed <- tempvar
    assertBinOp smallFixed CAdd small u128MinusU64
    writeRc rc smallFixed
    qd1 <- tempvar
    assertBinOp qd1 CMul small large
    part0' <- tempvar
    assertBinOp part0' CAdd leftover highV
    part1' <- tempvar
    assertBinOp part1' CAdd part0' r1
    assertBinOp dividend1 CAdd part1' qd1
    pure [("Fallthrough", [[rc], [q0, q1], [r0, r1], [q0, divisor0, highV, lowV]], Nothing)]
  _ -> Left (InvalidArgument "u256_safe_divmod arguments")

-- Signed integers -----------------------------------------------------------------------------

-- | Upstream @build_sint_overflowing_operation@.
sintOverflowing :: Ctx -> FeltOp -> Integer -> Integer -> Result
sintOverflowing ctx op minV maxV = do
  (rc0, l0, r0) <- three3 ctx
  (below, above) <- case invBranches (cxInvocation ctx) of
    [BranchInfo Fallthrough _, BranchInfo (ToStatement b) _, BranchInfo (ToStatement a) _] -> Right (b, a)
    _ -> Left (Internal "malformed invocation")
  buildFromCasm ctx $ do
    rc <- inputBuffer 1 rc0
    lhs <- inputDeref l0
    rhs <- inputDeref r0
    value <- tempvar
    assertBinOp value (if op == FAdd then CAdd else CSub) lhs rhs
    fixer <- constVar (negate minV)
    let width = maxV - minV + 1
    sizeV <- constVar width
    canonical <- binOp CAdd value fixer
    inRange <- tempvar
    hint "TestLessThan" [("lhs", canonical), ("rhs", sizeV)] [("dst", inRange)]
    jumpNz inRange "IsInRange"
    isAbove <- tempvar
    aboveBound <- constVar u128Bound
    hint "TestLessThan" [("lhs", value), ("rhs", aboveBound)] [("dst", isAbove)]
    jumpNz isAbove "IsAbove"
    minFixer <- constVar (u128Bound - minV)
    rcBelow <- tempvar
    assertBinOp rcBelow CAdd value minFixer
    writeRc rc rcBelow
    fixedBelow <- binOp CAdd value sizeV
    jump "Below"
    label "IsAbove"
    maxPlusOne <- constVar (maxV + 1)
    rcAbove <- tempvar
    assertBinOp rcAbove CSub value maxPlusOne
    writeRc rc rcAbove
    fixedAbove <- binOp CSub value sizeV
    jump "Above"
    label "IsInRange"
    rcVal <- tempvar
    assertEq rcVal canonical
    writeRc rc rcVal
    unless (minV == negate (2 ^ (127 :: Int)) && maxV == 2 ^ (127 :: Int) - 1) $ do
      limitFixer <- constVar (u128Max - maxV)
      rcVal' <- tempvar
      assertBinOp rcVal' CAdd value limitFixer
      writeRc rc rcVal'
    pure
      [ ("Fallthrough", [[rc], [value]], Nothing)
      , ("Below", [[rc], [fixedBelow]], Just below)
      , ("Above", [[rc], [fixedAbove]], Just above)
      ]

-- Arrays (continued) --------------------------------------------------------------------------

-- | Upstream @build_pop_front@ (@front@) and @build_pop_back@.
arrayPop :: Ctx -> TypeId -> Bool -> Result
arrayPop ctx t front = case refCells ctx of
  [[s0, e0]] -> do
    size <- sized ctx t
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      start <- inputDeref s0
      end <- inputDeref e0
      nonEmpty <- tempvar
      assertBinOp nonEmpty CSub end start
      jumpNz nonEmpty "NonEmpty"
      jump "Failure"
      label "NonEmpty"
      sizeV <- constVar (toInteger size)
      if front
        then do
          newStart <- binOp CAdd start sizeV
          let empty = case lfKind (cxLibfunc ctx) of
                KArrayPopConsume _ -> []
                _ -> [[start, end]]
          pure [("Fallthrough", [[newStart, end], [start]], Nothing), ("Failure", empty, Just target)]
        else do
          newEnd <- binOp CSub end sizeV
          pure [("Fallthrough", [[start, newEnd], [newEnd]], Nothing), ("Failure", [[start, end]], Just target)]
  _ -> Left (InvalidArgument "array pop arguments")

-- | Upstream @build_multi_pop_front@ with @extend_multi_pop_failure_checks@.
arrayMultiPop :: Ctx -> Int -> Bool -> Result
arrayMultiPop ctx popped back = case refCells ctx of
  [[rc0], [s0, e0]] -> do
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      rc <- inputBuffer 1 rc0
      start <- inputDeref s0
      end <- inputDeref e0
      poppedMinus1 <- constVar (toInteger popped - 1)
      poppedC <- constVar (toInteger popped)
      startPopped <- binOp CAdd start poppedC
      hasEnough <- tempvar
      hint "TestLessThanOrEqualAddress" [("lhs", startPopped), ("rhs", end)] [("dst", hasEnough)]
      jumpNz hasEnough "HasEnoughElements"
      minusSize <- tempBinOp CSub start end
      rcValue <- tempBinOp CAdd minusSize poppedMinus1
      writeRc rc rcValue
      jump "Failure"
      label "HasEnoughElements"
      poppedSize <- constVar (toInteger popped)
      rcV <- tempvar
      (left, right, item) <- if back
        then do
          ptr <- tempBinOp CSub end poppedSize
          pure (start, ptr, ptr)
        else do
          next <- tempBinOp CAdd start poppedSize
          pure (next, end, start)
      assertBinOp rcV CSub right left
      writeRc rc rcV
      pure
        [ ("Fallthrough", [[rc], [left, right], [item]], Nothing)
        , ("Failure", [[rc], [start, end]], Just target)
        ]
  _ -> Left (InvalidArgument "array_snapshot_multi_pop_front takes a range check and an array")

-- | Upstream @build_array_get@.
arrayGet :: Ctx -> TypeId -> Result
arrayGet ctx t = case refCells ctx of
  [[rc0], [s0, e0], [i0]] -> do
    size <- sized ctx t
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      index <- inputDerefOrImm i0
      start <- inputDeref s0
      end <- inputDeref e0
      rc <- inputBuffer 1 rc0
      sizeV <- constVar (toInteger size)
      len <- tempvar
      assertBinOp len CSub end start
      offset <- maybeTempvarBinOp CMul index sizeV
      inRange <- tempvar
      hint "TestLessThan" [("lhs", offset), ("rhs", len)] [("dst", inRange)]
      jumpNz inRange "InRange"
      diff <- tempvar
      assertBinOp diff CSub offset len
      writeRc rc diff
      jump "FailureHandle"
      label "InRange"
      oneV <- constVar 1
      plus1 <- tempvar
      assertBinOp plus1 CAdd offset oneV
      diff' <- tempvar
      assertBinOp diff' CSub len plus1
      writeRc rc diff'
      cell <- binOp CAdd start offset
      pure [("Fallthrough", [[rc], [cell]], Nothing), ("FailureHandle", [[rc]], Just target)]
  _ -> Left (InvalidArgument "array_get arguments")

-- | Upstream @build_array_slice@.
arraySlice :: Ctx -> TypeId -> Result
arraySlice ctx t = case refCells ctx of
  [[rc0], [s0, e0], [st0], [ln0]] -> do
    size <- sized ctx t
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      sliceStart <- inputDeref st0
      sliceLen <- inputDerefOrImm ln0
      start <- inputDeref s0
      end <- inputDeref e0
      rc <- inputBuffer 1 rc0
      sizeV <- constVar (toInteger size)
      len <- tempvar
      assertBinOp len CSub end start
      sliceEnd <- tempvar
      assertBinOp sliceEnd CAdd sliceStart sliceLen
      endCells <- maybeTempvarBinOp CMul sliceEnd sizeV
      inRange <- tempvar
      hint "TestLessThanOrEqual" [("lhs", endCells), ("rhs", len)] [("dst", inRange)]
      jumpNz inRange "InRange"
      oneV <- constVar 1
      lenPlus1 <- tempvar
      assertBinOp lenPlus1 CAdd len oneV
      diff <- tempvar
      assertBinOp diff CSub endCells lenPlus1
      writeRc rc diff
      jump "FailureHandle"
      label "InRange"
      diff' <- tempvar
      assertBinOp diff' CSub len endCells
      writeRc rc diff'
      startCells <- maybeTempvarBinOp CMul sliceStart sizeV
      startCell <- binOp CAdd start startCells
      endCell <- binOp CAdd start endCells
      pure [("Fallthrough", [[rc], [startCell, endCell]], Nothing), ("FailureHandle", [[rc]], Just target)]
  _ -> Left (InvalidArgument "array_slice arguments")

-- | Upstream @build_array_len@.
arrayLen :: Ctx -> TypeId -> Result
arrayLen ctx t = case refCells ctx of
  [[s0, e0]] -> do
    size <- sized ctx t
    buildFromCasm ctx $ do
      start <- inputDeref s0
      end <- inputDeref e0
      len <-
        if size == 1
          then binOp CSub end start
          else do
            total <- tempvar
            assertBinOp total CSub end start
            sizeV <- constVar (toInteger size)
            binOp CDiv total sizeV
      pure [("Fallthrough", [[len]], Nothing)]
  _ -> Left (InvalidArgument "array_len arguments")

-- | Upstream @build_u512_safe_divmod_by_u256@.
u512Divmod :: Ctx -> Result
u512Divmod ctx = case refCells ctx of
  [[rc0], [n0, n1, n2, n3], [d0', d1']] -> buildFromCasm ctx $ do
    rc <- inputBuffer 9 rc0
    dividend0 <- inputDeref n0
    dividend1 <- inputDeref n1
    dividend2 <- inputDeref n2
    dividend3 <- inputDeref n3
    divisor0 <- inputDeref d0'
    divisor1 <- inputDeref d1'
    zero <- constVar 0
    oneV <- constVar 1
    minus4 <- constVar (u128Max - 3)
    u128MinusU64 <- constVar (u128Max - (2 ^ (64 :: Int) - 1))
    limit <- constVar u128Bound
    q0 <- tempvar
    q1 <- tempvar
    q2 <- tempvar
    q3 <- tempvar
    r0 <- tempvar
    r1 <- tempvar
    hint
      "Uint512DivModByUint256"
      [ ("dividend0", dividend0), ("dividend1", dividend1), ("dividend2", dividend2), ("dividend3", dividend3)
      , ("divisor0", divisor0), ("divisor1", divisor1)
      ]
      [("quotient0", q0), ("quotient1", q1), ("quotient2", q2), ("quotient3", q3), ("remainder0", r0), ("remainder1", r1)]
    mapM_ (writeRc rc) [q0, q1, q2, q3, r0, r1]
    diff1 <- tempvar
    assertBinOp diff1 CSub divisor1 r1
    addAp 12
    diff0 <- tempvar
    diff0Min1 <- tempvar
    jumpNz diff1 "HighDiff"
    assertBinOp diff0 CSub divisor0 r0
    assertBinOp diff0Min1 CSub diff0 oneV
    writeRc rc diff0Min1
    jump "After"
    label "HighDiff"
    writeRc rc diff1
    label "After"
    let wideMul a b = do
          lowV <- tempvar
          highV <- tempvar
          hint "WideMul128" [("lhs", a), ("rhs", b)] [("high", highV), ("low", lowV)]
          pure (lowV, highV)
    (q0d0l, q0d0h) <- wideMul q0 divisor0
    (q1d0l, q1d0h) <- wideMul q1 divisor0
    (q0d1l, q0d1h) <- wideMul q0 divisor1
    (q1d1l, q1d1h) <- wideMul q1 divisor1
    (q2d0l, q2d0h) <- wideMul q2 divisor0
    let tv op a b = do
          t <- tempvar
          assertBinOp t op a b
          pure t
    p0 <- tv CAdd q0d0l r0
    p1 <- tv CSub p0 dividend0
    left0 <- tv CDiv p1 limit
    assertBinOp left0 CMul left0 left0
    p0' <- tv CAdd left0 q0d0h
    p1' <- tv CAdd p0' q1d0l
    p2' <- tv CAdd p1' q0d1l
    p3' <- tv CAdd p2' r1
    p4' <- tv CSub p3' dividend1
    left1 <- tv CDiv p4' limit
    writeRc rc left1
    a1 <- tv CAdd left1 minus4
    writeRc rc a1
    p0'' <- tv CAdd left1 q1d0h
    p1'' <- tv CAdd p0'' q0d1h
    p2'' <- tv CAdd p1'' q1d1l
    p3'' <- tv CAdd p2'' q2d0l
    p4'' <- tv CSub p3'' dividend2
    left2 <- tv CDiv p4'' limit
    writeRc rc left2
    a2 <- tv CAdd left2 minus4
    writeRc rc a2
    small <- tempvar
    large <- tempvar
    jumpNz q3 "DIVISOR1_EQ_ZERO"
    q2Lt <- tempvar
    hint "TestLessThan" [("lhs", q2), ("rhs", divisor1)] [("dst", q2Lt)]
    jumpNz q2Lt "QUOTIENT2_LESS_THAN_DIVISOR1"
    assertEq small divisor1
    assertEq large q2
    jump "MERGE"
    label "QUOTIENT2_LESS_THAN_DIVISOR1"
    assertEq small q2
    assertEq large divisor1
    jump "MERGE"
    label "DIVISOR1_EQ_ZERO"
    assertEq divisor1 zero
    q3Lt <- tempvar
    hint "TestLessThan" [("lhs", q3), ("rhs", divisor0)] [("dst", q3Lt)]
    jumpNz q3Lt "QUOTIENT3_LESS_THAN_DIVISOR0"
    assertEq small divisor0
    assertEq large q3
    jump "MERGE"
    label "QUOTIENT3_LESS_THAN_DIVISOR0"
    assertEq small q3
    assertEq large divisor0
    label "MERGE"
    smallFixed <- tv CAdd small u128MinusU64
    writeRc rc smallFixed
    qd3 <- tv CMul small large
    e0 <- tv CAdd left2 q2d0h
    e1 <- tv CAdd e0 q1d1h
    assertBinOp dividend3 CAdd e1 qd3
    pure
      [ ( "Fallthrough"
        , [ [rc]
          , [q0, q1, q2, q3]
          , [r0, r1]
          , [q0, divisor0, q0d0h, q0d0l]
          , [q0, divisor1, q0d1h, q0d1l]
          , [q1, divisor0, q1d0h, q1d0l]
          , [q1, divisor1, q1d1h, q1d1l]
          , [q2, divisor0, q2d0h, q2d0l]
          ]
        , Nothing
        )
      ]
  _ -> Left (InvalidArgument "u512_safe_divmod_by_u256 arguments")

-- The limbs are linear guarantees. Reconstruction alone does not prove a
-- unique split without the two range checks performed by each consumer.
splitU32 :: Ctx -> Result
splitU32 ctx = do
  x0 <- one1 ctx
  buildFromCasm ctx $ do
    x <- inputDeref x0
    radix <- constVar (2 ^ (32 :: Int))
    products <- sequence (replicate 3 tempvar)
    q <- tempvar
    r <- tempvar
    a <- tempvar
    b <- tempvar
    c <- tempvar
    d <- tempvar
    let pieces = [(x, q, a), (q, r, b), (r, d, c)]
    forM_ pieces $ \(v, hi, lo) ->
      hint "DivMod" [("lhs", v), ("rhs", radix)] [("quotient", hi), ("remainder", lo)]
    addAp 3
    forM_ (zip products pieces) $ \(p, (v, hi, lo)) -> do
      assertBinOp p CMul hi radix
      assertBinOp v CAdd p lo
    pure [("Fallthrough", [[a], [b], [c], [d]], Nothing)]

verifyU32 :: Ctx -> Result
verifyU32 ctx = do
  (rc0, x0) <- two2 ctx
  buildFromCasm ctx $ do
    rc <- inputBuffer 2 rc0
    x <- inputDeref x0
    writeRc rc x
    delta <- constVar (u128Bound - 2 ^ (32 :: Int))
    maybeTempvarBinOp CAdd x delta >>= writeRc rc
    pure [("Fallthrough", [[rc]], Nothing)]

-- Allocate one segment slice per nonempty box. A zero-sized value still
-- needs a non-null pointer so that it can be wrapped in Nullable.
intoBox :: Ctx -> Result
intoBox ctx = case refCells ctx of
  [cells] | length cells <= 32768 -> buildFromCasm ctx $ do
    ptr <- tempvar
    if null cells then constVar 1 >>= assertEq ptr else do
      n <- constVar (toInteger (length cells))
      hint "AllocConstantSize" [("size", n)] [("dst", ptr)]
      forM_ (zip [0 ..] cells) $ \(i, c) -> do
        src <- inputDeref c
        doubleDeref ptr i >>= assertEq src
    pure [("Fallthrough", [[ptr]], Nothing)]
  _ -> Left (InvalidArgument "expected a single boxable argument")

localBox :: Ctx -> Result
localBox ctx = case refCells ctx of
  [cells] -> do
    let offsets = [toInteger k | EDeref (CellRef Fp k) <- cells]
        base = case offsets of [] -> 0; (k : _) -> k
    unless (offsets == take (length cells) [base ..]) $
      Left (InvalidArgument "local_into_box requires consecutive FP cells")
    build ctx [instr (Call True (Imm 0)) False] [Reloc 0 RelEndOfProgram]
      [[[addWithConst (CellRef Ap (-2)) base]]]
  _ -> Left (InvalidArgument "local_into_box requires one value")

spanFromTuple :: Ctx -> TypeId -> Result
spanFromTuple ctx t = do
  ptr <- one1 ctx
  width <- sized ctx t
  buildFromCasm ctx $ do
    start <- inputDeref ptr
    end <- constVar (toInteger width) >>= binOp CAdd start
    pure [("Fallthrough", [[start, end]], Nothing)]

tupleFromSpan :: Ctx -> TypeId -> Result
tupleFromSpan ctx t = case refCells ctx of
  [[a, b]] -> do
    target <- nonFallthroughTarget ctx
    width <- sized ctx t
    buildFromCasm ctx $ do
      start <- inputDeref a
      end <- inputDeref b
      expected <- constVar (toInteger width)
      actual <- binOp CSub end start >>= assertEqStoreTo
      diff <- binOp CSub actual expected >>= assertEqStoreTo
      jumpNz diff "WrongSize"
      pure [("Fallthrough", [[start]], Nothing), ("WrongSize", [], Just target)]
  _ -> Left (InvalidArgument "tuple_from_span requires a span")

cheatcode :: Ctx -> Integer -> Result
cheatcode ctx selector = case refCells ctx of
  [[a, b]] -> buildFromCasm ctx $ do
    sel <- constVar selector
    start <- inputDeref a
    end <- inputDeref b
    x <- tempvar
    y <- tempvar
    hint "Cheatcode" [("selector", sel), ("input_start", start), ("input_end", end)]
      [("output_start", x), ("output_end", y)]
    addAp 2
    pure [("Fallthrough", [[x, y]], Nothing)]
  _ -> Left (InvalidArgument "cheatcode requires a span")

-- | The inverse branch enforces r*b = n*k + 1, r < n. The other branch
-- supplies a common factor or proves the special case n = 1. Both return
-- linear multiplication guarantees to the caller for separate verification.
u256Inverse :: Ctx -> Result
u256Inverse ctx = case refCells ctx of
  [[rc0], [xl, xh], [ml, mh]] -> do
    target <- nonFallthroughTarget ctx
    buildFromCasm ctx $ do
      rc <- inputBuffer 6 rc0
      b0 <- inputDeref xl
      b1 <- inputDeref xh
      n0 <- inputDeref ml
      n1 <- inputDeref mh
      zero <- constVar 0
      oneV <- constVar 1
      radix <- constVar u128Bound
      g0 <- tempvar
      g1 <- tempvar
      r0 <- tempvar
      r1 <- tempvar
      k0 <- tempvar
      k1 <- tempvar
      hint "U256InvModN" [("b0", b0), ("b1", b1), ("n0", n0), ("n1", n1)]
        [ ("g0_or_no_inv", g0), ("g1_option", g1), ("s_or_r0", r0)
        , ("s_or_r1", r1), ("t_or_k0", k0), ("t_or_k1", k1)
        ]
      jumpNz g0 "Factor"
      mapM_ (writeRc rc) [r0, r1, k0, k1]
      hiDiff <- tempBinOp CSub n1 r1
      addAp 18
      loDiff <- tempvar
      strict <- tempvar
      jumpNz hiDiff "DifferentHigh"
      assertBinOp loDiff CSub n0 r0
      assertBinOp strict CSub loDiff oneV
      writeRc rc strict
      jump "Products"
      label "DifferentHigh"
      writeRc rc hiDiff
      label "Products"
      let mul x y low = do
            lo <- low
            hi <- tempvar
            hint "WideMul128" [("lhs", x), ("rhs", y)] [("high", hi), ("low", lo)]
            pure (lo, hi, [x, y, hi, lo])
          middle carry (a, b, c) (d, e, f) = do
            val <- tempBinOp CAdd a carry
            pos <- foldM (tempBinOp CAdd) val [b, c]
            diff <- foldM (tempBinOp CSub) pos [d, e, f]
            next <- tempBinOp CDiv diff radix
            lo <- constVar (-32768)
            hi <- constVar (u128Bound - 32768)
            tempBinOp CSub next lo >>= writeRc rc
            tempBinOp CAdd next hi >>= writeRc rc
            pure next
      (a0, a1, a) <- mul r0 b0 tempvar
      (bLo, bHi, b) <- mul r0 b1 tempvar
      (c0, c1, c) <- mul r1 b0 tempvar
      (d0, d1, d) <- mul r1 b1 tempvar
      (e0, e1, e) <- mul n0 k0 tempvar
      (f0, f1, f) <- mul n0 k1 tempvar
      (h0, h1, h) <- mul n1 k0 tempvar
      (i0, i1, i) <- mul n1 k1 tempvar
      first <- tempBinOp CAdd e0 oneV
      diff0 <- tempBinOp CSub first a0
      carry0 <- tempBinOp CDiv diff0 radix
      assertBinOp carry0 CMul carry0 carry0
      carry1 <- middle carry0 (e1, f0, h0) (a1, bLo, c0)
      carry2 <- middle carry1 (f1, h1, i0) (c1, bHi, d0)
      assertBinOp d1 CAdd i1 carry2
      jump "Done"
      label "Factor"
      mapM_ (writeRc rc) [g0, g1, r0, r1, k0, k1]
      nonunit <- tempvar
      jumpNz g1 "Cofactors"
      assertBinOp nonunit CSub g0 oneV
      jumpNz nonunit "Cofactors"
      assertEq n1 zero
      assertEq n0 oneV
      label "Cofactors"
      (_, gs, left) <- mul g0 r0 (pure b0)
      (_, gt, right) <- mul g0 k0 (pure n0)
      sx <- tempvar
      tx <- tempvar
      small <- tempvar
      threshold <- constVar (2 ^ (64 :: Int))
      let bound which factor s t = do
            flag <- tempvar
            hint "TestLessThan" [("lhs", factor), ("rhs", threshold)] [("dst", flag)]
            jumpNz flag which
            assertBinOp small CAdd s t
            jump "Merge"
            label which
            assertEq small factor
      jumpNz g1 "Large"
      assertBinOp sx CMul r1 g0
      assertBinOp tx CMul k1 g0
      bound "SmallLow" g0 r1 k1
      jump "Merge"
      label "Large"
      assertBinOp sx CMul r0 g1
      assertBinOp tx CMul k0 g1
      assertEq r1 zero
      assertEq k1 zero
      bound "SmallHigh" g1 r0 k0
      label "Merge"
      delta <- constVar (u128Bound - 2 ^ (65 :: Int))
      tempBinOp CAdd small delta >>= writeRc rc
      assertBinOp b1 CAdd sx gs
      assertBinOp n1 CAdd tx gt
      jump "Failure"
      label "Done"
      pure
        [ ("Fallthrough", [[rc], [r0, r1], a, b, c, d, e, f, h, i], Nothing)
        , ("Failure", [[rc], left, right], Just target)
        ]
  _ -> Left (InvalidArgument "expected RC, u256 and NonZero<u256>")
