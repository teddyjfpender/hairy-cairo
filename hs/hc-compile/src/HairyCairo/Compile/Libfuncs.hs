-- | The libfunc bodies of the supported subset.
--
-- Each body follows its upstream counterpart statement for statement, because the order of
-- allocations, assertions and labels decides the bytes. The upstream files are, under
-- @cairo-lang-sierra-to-casm-2.19.6/src/invocations/@ (cited, not copied): @felt252.rs@,
-- @misc.rs@, @mem.rs@, @function_call.rs@, @const_type.rs@, @structure.rs@, @enm.rs@,
-- @int/mod.rs@, @int/unsigned.rs@, @int/unsigned128.rs@, @int/bounded.rs@ (@build_div_rem@),
-- @casts.rs@ and @array.rs@.
module HairyCairo.Compile.Libfuncs
  ( compileInvocation
  ) where

import Control.Monad (forM_, unless, when)
import HairyCairo.Casm.Assembly (Body (..), instr)
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.ApChange (Metadata (..))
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
  KFunctionCall f -> functionCall ctx f
  KConstAsImmediate c -> constAsImmediate ctx c
  KStructConstruct -> build ctx [] [] [[concat (refCells ctx)]]
  KStructDeconstruct t -> structDeconstruct ctx t
  KEnumInit idx n -> enumInit ctx idx n
  KEnumMatch t -> enumMatch ctx t
  KUintConst c -> constant ctx c
  KUintToFelt -> identity ctx
  KUintWideMul -> smallWideMul ctx
  KUintOverflowingAdd U128 -> u128OverflowingAdd ctx
  KUintOverflowingAdd w -> smallOverflowingAdd ctx (uintLimit w)
  KUintOverflowingSub w -> smallDiff ctx (uintLimit w)
  KUintEq -> cellEq ctx
  KUintIsZero -> isZero ctx
  KUintDivmod w -> divRem ctx (Range 0 (uintLimit w)) (Range 1 (uintLimit w))
  KU128GuaranteeMul -> u128GuaranteeMul ctx
  KU128MulGuaranteeVerify -> u128MulGuaranteeVerify ctx
  KUpcast -> identity ctx
  KDowncast _ to above below -> downcast ctx to above below
  KSnapshotTake -> duplicate ctx
  KUnwrapNonZero -> identity ctx
  KArrayNew -> arrayNew ctx
  KArrayAppend -> arrayAppend ctx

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
    targets <- traverse target (drop 1 (invBranches (cxInvocation ctx)))
    if length (invBranches (cxInvocation ctx)) <= 2
      then case targets of
        [] -> build ctx [] [] outputs
        [t1] -> build ctx [instr (Jnz selector (Imm 0)) False] [Reloc 0 t1] outputs
        _ -> Left (Internal "unreachable")
      else
        build
          ctx
          (instr (Jump True (Deref selector)) False : map (const (instr (Jump True (Imm 0)) False)) targets)
          [Reloc (i + 1) s | (i, s) <- zip [0 ..] (reverse targets)]
          outputs
  _ -> Left (InvalidArgument "enum_match takes one argument")
  where
    target = \case
      BranchInfo (ToStatement s) _ -> Right s
      _ -> Left (Internal "malformed invocation")

sized :: Ctx -> TypeId -> Either InvocationError Int
sized ctx t = maybe (Left (Internal "unsized type")) Right (typeSize (cxRegistry ctx) t)

-- Memory, control flow and calls ---------------------------------------------------------------

storeTemp :: Ctx -> TypeId -> Result
storeTemp ctx t = case refCells ctx of
  [cells] -> do
    size <- sized ctx t
    instrs <- sequence (zipWith store [0 ..] cells)
    build ctx instrs [] [[[EDeref (CellRef Ap (fromIntegral i)) | i <- [negate size .. -1]]]]
  _ -> Left (InvalidArgument "store_temp takes one argument")
  where
    dst = CellRef Ap 0
    store k cell = do
      e <- maybe (Left (Internal "ap overflow in store_temp")) Right (exprApplyKnown k cell)
      body <- case e of
        EDeref c -> Right (AssertEq dst (ResDeref c))
        EDoubleDeref c o -> Right (AssertEq dst (ResDoubleDeref c o))
        EImm v -> Right (AssertEq dst (ResImm v))
        EBinOp CAdd a b -> Right (AssertEq dst (ResBinOp OpAdd a b))
        EBinOp CMul a b -> Right (AssertEq dst (ResBinOp OpMul a b))
        EBinOp CSub a b -> Right (AssertEq a (ResBinOp OpAdd dst b))
        EBinOp CDiv a b -> Right (AssertEq a (ResBinOp OpMul dst b))
      pure (instr body True)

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

functionCall :: Ctx -> Function -> Result
functionCall ctx f = do
  unless (checkReferencesOnStack (cxRefs ctx)) (Left (InvalidArgument "function arguments are not on the stack"))
  sizes <- traverse (sized ctx) (fnRetTypes f)
  let go _ [] = []
      go offset (s : rest) = [EDeref (CellRef Ap (fromIntegral i)) | i <- [offset - s + 1 .. offset]] : go (offset - s) rest
      refs = reverse (go (-1 :: Int) (reverse sizes))
  build ctx [instr (Call True (Imm 0)) False] [Reloc 0 (fnEntry f)] [refs]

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
    pure [("Fallthrough", [[rc], [aMinusB]], Nothing), ("Overflow", [[rc], [overflowRes]], Just t)]

-- | Upstream @BoundedIntDivRemAlgorithm@.
data DivRemAlgorithm = KnownSmallRhs | KnownSmallQuotient !Integer | KnownSmallLhs !Integer

-- | Upstream @BoundedIntDivRemAlgorithm::try_new@.
divRemAlgorithm :: Range -> Range -> Maybe DivRemAlgorithm
divRemAlgorithm lhs rhs = do
  let qMax = (rangeUpper lhs - 1) `div` max (rangeLower rhs) 1
  require (qMax < u128Bound)
  require (rangeUpper rhs <= u128Bound + 1)
  if rangeUpper rhs * u128Bound < primeP
    then Just KnownSmallRhs
    else do
      let qUpper = qMax + 1
      if qUpper * u128Bound < primeP
        then Just (KnownSmallQuotient qUpper)
        else do
          let s = isqrt (rangeUpper lhs)
              root = if s * s /= rangeUpper lhs then s + 1 else s
          require (root * u128Bound < primeP && root < u128Bound)
          Just (KnownSmallLhs root)
  where
    require c = if c then Just () else Nothing

isqrt :: Integer -> Integer
isqrt n
  | n < 2 = n
  | otherwise = go n
  where
    go x = let y = (x + n `div` x) `div` 2 in if y >= x then x else go y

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

