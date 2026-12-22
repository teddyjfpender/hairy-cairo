-- | Lowers a described libfunc: outputs that reuse the arguments' cells, a code template run
-- through the CASM builder, or one of the algorithms below. The templates themselves are in
-- @libfuncs/operations.sierra-ops@.
module HairyCairo.Compile.Libfuncs
  ( compileInvocation
  ) where

import Control.Monad (unless, void, when)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..), instr)
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.ApChange (Metadata (..))
import HairyCairo.Compile.Dict (dictSquash)
import HairyCairo.Compile.Gas (Token (..), precostTokens, tokenOffset)
import HairyCairo.Compile.Invocation
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

type Result = Either InvocationError Compiled

-- | Compiles one invocation (upstream @compile_invocation@).
compileInvocation :: Ctx -> Result
compileInvocation ctx = case lfBody (cxLibfunc ctx) of
  Reuse outputs -> reuse ctx outputs
  Steps inputs code exits -> template ctx inputs code exits
  Algorithm name args -> case (name, args) of
    ("store_temp", [VInt n]) -> storeTemp ctx (fromInteger n)
    ("store_local", _) -> storeLocal ctx
    ("alloc_local", [VInt n]) -> allocLocal ctx (fromInteger n)
    ("finalize_locals", _) -> finalizeLocals ctx
    ("branch_align", _) -> branchAlign ctx
    ("call", [VFun f, VInt checked]) -> functionCall ctx f (checked /= 0)
    ("enum_match", [sizes]) -> ints sizes >>= enumMatch ctx
    ("boxed_enum", [sizes]) -> ints sizes >>= boxedEnum ctx
    ("enum_search", [VInt boxed, sizes, depths]) -> do
      ns <- ints sizes
      ints depths >>= enumSearch ctx (boxed /= 0) ns
    ("boxed_struct", [sizes]) -> ints sizes >>= boxedFields ctx
    ("unbox", [VInt n]) -> unbox ctx (fromInteger n)
    ("local_box", _) -> localBox ctx
    ("const_box", [VInt segment, VType t]) -> constAsBox ctx (fromInteger segment) t
    ("withdraw_gas", [VInt table]) -> if table /= 0 then withdrawGasAll ctx else withdrawGas ctx
    ("redeposit_gas", [VInt query]) -> redepositGas ctx (query /= 0)
    ("builtin_costs", _) -> getBuiltinCosts ctx
    ("dict_squash", _) -> dictSquash ctx
    ("blake", [VInt finalize]) -> blake ctx (finalize /= 0)
    ("circuit_descriptor", [VType t, VInt adds, VInt muls, _]) -> circuitDescriptor ctx t adds muls
    _ -> Left (Internal ("unknown algorithm " <> name))
  where
    ints = \case
      VList vs -> traverse (\case VInt n -> Right (fromInteger n); _ -> Left (Internal "expected sizes")) vs
      _ -> Left (Internal "expected sizes")

-- Described libfuncs ----------------------------------------------------------------------------

reuse :: Ctx -> [[[Datum]]] -> Result
reuse ctx outputs = do
  let args = refCells ctx
      size t = typeSize (cxRegistry ctx) t
      fits t cells = maybe True (== length cells) (size t)
      params = sigParams (lfSig (cxLibfunc ctx))
  unless (length args == length params && and (zipWith fits params args))
    (Left (InvalidArgument "arguments do not match the signature"))
  let cell = \case
        VCell i j | c : _ <- drop j (concat (take 1 (drop i args))) -> Right c
        VImm n -> Right (EImm n)
        _ -> Left (Internal "unknown output cell")
  traverse (traverse (traverse cell)) outputs >>= build ctx [] []

-- | Runs a template through the builder. Slots are the template's variables.
template :: Ctx -> [[(Input, Int)]] -> [Step] -> [(String, [[Int]])] -> Result
template ctx inputs code exits = do
  let args = refCells ctx
      branches = invBranches (cxInvocation ctx)
      fallthrough = sigFallthrough (lfSig (cxLibfunc ctx))
  unless (map length args == map length inputs) (Left (InvalidArgument "arguments do not match the signature"))
  unless (length branches == length exits) (Left (Internal "malformed invocation"))
  targets <- traverse (\(i, b) -> case biTarget b of
                         Fallthrough | Just i == fallthrough -> Right Nothing
                         ToStatement s | Just i /= fallthrough -> Right (Just s)
                         _ -> Left (Internal "malformed invocation")) (zip [0 ..] branches)
  buildFromCasm ctx $ do
    vars <- traverse (\((mode, s), c) -> (s,) <$> input mode c) (zip (concat inputs) (concat args))
    env <- steps (IntMap.fromList vars) code
    let exit ((label', outs), target) = (,,) label' <$> traverse (traverse (variable env)) outs <*> pure target
    traverse exit (zip exits targets)
  where
    input = \case
      InDeref -> inputDeref
      InDerefOrImm -> inputDerefOrImm
      InBuffer slack -> inputBuffer slack
      InRaw -> addVar

variable :: IntMap Var -> Int -> Casm Var
variable env s = maybe (internal "undefined template variable") pure (IntMap.lookup s env)

steps :: IntMap Var -> [Step] -> Casm (IntMap Var)
steps env [] = pure env
steps env (s : rest) = step >>= (`steps` rest)
  where
    var = variable env
    def x make = (\v -> IntMap.insert x v env) <$> make
    run act = env <$ act
    step = case s of
      STemp x -> def x tempvar
      SConst x n -> def x (constVar n)
      SCopy x a -> def x (var a >>= duplicateVar)
      SLet x o a b -> def x (sum' o a b)
      SAt x p k -> def x (var p >>= (`doubleDeref` fromIntegral k))
      SMaybeTemp x a -> def x (var a >>= maybeTempvar)
      SEqual a b -> run $ do { x <- var a; y <- var b; assertEq x y }
      SAssert x o a b -> run $ do { r <- var x; op <- operator o; l <- var a; var b >>= assertBinOp r op l }
      SQmEqual a b -> run $ do { x <- var a; y <- var b; qm31Eq x y }
      SPut b x -> run $ do { buffer <- var b; var x >>= bufferWriteAndInc buffer }
      SGet b x -> def x (var b >>= getRefAndInc)
      SJumpNz a l -> run (var a >>= (`jumpNz` l))
      SJump l -> run (jump l)
      SLabel l -> run (label l)
      SFail -> run fail'
      SUnreachable -> run markUnreachable
      SAddAp n -> run (addAp n)
      SHint name ins outs -> run $ do
        xs <- traverse (traverse var) ins
        traverse (traverse var) outs >>= addHint name xs
      SPad body -> do
        before <- currApChange
        env' <- steps env body
        after <- currApChange
        when (before == after) (void tempvar)
        pure env'
    sum' o a b = do { op <- operator o; x <- var a; var b >>= binOp op x }
    operator = \case
      '+' -> pure CAdd
      '-' -> pure CSub
      '*' -> pure CMul
      '/' -> pure CDiv
      _ -> internal "unknown operator"

one1 :: Ctx -> Either InvocationError CellExpr
one1 ctx = singleCells 1 ctx >>= \case
  [a] -> Right a
  _ -> Left (Internal "argument count")

-- Enums and boxes ---------------------------------------------------------------------------------

enumMatch :: Ctx -> [Int] -> Result
enumMatch ctx sizes = case refCells ctx of
  [cells@(first : inner)] | length cells == 1 + maximum (0 : sizes) -> do
    selector <- maybe (Left (InvalidArgument "enum selector is not a deref")) Right (toDeref first)
    enumDispatch ctx selector [] [[drop (length inner - s) inner] | s <- sizes]
  _ -> Left (InvalidArgument "enum size mismatch")

boxedEnum :: Ctx -> [Int] -> Result
boxedEnum ctx [] = build ctx [] [] []
boxedEnum ctx sizes = do
  cell <- one1 ctx
  let invalid = InvalidArgument "boxed enum address"
      check k = unless (k >= -32768 && k <= 32767) (Left invalid)
  (base, offset) <- maybe (Left invalid) Right (toDerefWithOffset cell)
  check offset
  let prefix = [instr (AssertEq (CellRef Ap 0) (ResDoubleDeref base (fromInteger offset))) True | length sizes > 1]
      largest = maximum sizes
      offsets = [offset + 1 + toInteger (largest - size) | size <- sizes]
  mapM_ check offsets
  adjusted <- maybe (Left invalid) Right (cellApplyKnown (length prefix) base)
  enumDispatch ctx (CellRef Ap (-1)) prefix [[[addWithConst adjusted k]] | k <- offsets]

-- Cairo 2.22 enum_match_v2 uses a balanced selection tree for three
-- or more variants. Hints choose a path, and every leaf independently
-- asserts the selector before exposing the right-aligned payload.
enumSearch :: Ctx -> Bool -> [Int] -> [Int] -> Result
enumSearch ctx _ [] _ = buildFromCasm ctx (fail' >> pure [])
enumSearch ctx boxed sizes depths = do
  let largest = maximum sizes
      padding = map (largest -) sizes
      count = length sizes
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
  values <- sequence (zipWith adjust depths payloads)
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

boxedFields :: Ctx -> [Int] -> Result
boxedFields ctx sizes = do
  value <- one1 ctx
  let invalid = InvalidArgument "boxed struct pointer"
  (base, offset) <- maybe (Left invalid) Right (toDerefWithOffset value)
  let starts = scanl (+) offset (map toInteger sizes)
  unless (all (\k -> k >= -32768 && k <= 32767) starts) (Left invalid)
  build ctx [] [] [[[addWithConst base k] | k <- take (length sizes) starts]]

-- | Upstream @build_unbox@.
unbox :: Ctx -> Int -> Result
unbox ctx size = do
  c0 <- one1 ctx
  ptr <- maybe (Left (InvalidArgument "unbox operand is not a deref")) Right (toDeref c0)
  build ctx [] [] [[[EDoubleDeref ptr (fromIntegral i) | i <- [0 .. size - 1]]]]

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

-- | Upstream @build_blake2s@.
blake :: Ctx -> Bool -> Result
blake ctx lastBlock = do
  cells <- singleCells 3 ctx
  case traverse toDeref cells of
    Just [st, count, message] ->
      let alloc = Hint "AllocConstantSize" [("size", ResImm 8)] [("dst", CellRef Ap 0)]
       in build ctx [CasmInstr (Blake st count message lastBlock) True [alloc]] [] [[[EDeref (CellRef Ap (-1))]]]
    _ -> Left (InvalidArgument "BLAKE2s expects dereferenced operands")

-- | Pointers to a circuit's two offset tables, with the number of gates in each.
circuitDescriptor :: Ctx -> TypeId -> Integer -> Integer -> Result
circuitDescriptor ctx t adds muls = build ctx code [Reloc i (RelCircuit t) | i <- [0, 1]] [[[EDeref (CellRef Ap i) | i <- [-4 .. -1]]]]
  where
    push val = instr (AssertEq (CellRef Ap 0) val) True
    ptr offset n = push (ResBinOp OpAdd (CellRef Ap offset) (Imm n))
    code =
      [ instr (Call True (Imm 0)) False, ptr (-1) 1, push (ResImm adds)
      , ptr (-2) (3 * adds), push (ResImm muls)
      ]

-- Memory, control flow and calls ------------------------------------------------------------------

storeTemp :: Ctx -> Int -> Result
storeTemp ctx size = case refCells ctx of
  [cells] -> do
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
allocLocal :: Ctx -> Int -> Result
allocLocal ctx size = do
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

branchAlign :: Ctx -> Result
branchAlign ctx =
  let fix = Map.findWithDefault 0 (cxIdx ctx) (mdVariableValues (cxMetadata ctx))
   in build ctx [instr (AddAp (ResImm (toInteger fix))) False | fix > 0] [] [[]]

functionCall :: Ctx -> FunctionId -> Bool -> Result
functionCall ctx fid checkStack = do
  f <- maybe (Left (Internal "unknown function")) Right (Map.lookup fid (regFunctions (cxRegistry ctx)))
  when (checkStack && not (checkReferencesOnStack (cxRefs ctx))) (Left (InvalidArgument "function arguments are not on the stack"))
  results <- case sigBranches (lfSig (cxLibfunc ctx)) of
    [b] -> pure (map ovType (brVars b))
    _ -> Left (Internal "invalid call signature")
  sizes <- traverse (sized ctx) results
  let go _ [] = []
      go offset (s : rest) = [EDeref (CellRef Ap (fromIntegral i)) | i <- [offset - s + 1 .. offset]] : go (offset - s) rest
      refs = reverse (go (-1 :: Int) (reverse sizes))
  build ctx [instr (Call True (Imm 0)) False] [Reloc 0 (RelStatement (fnEntry f))] [refs]

sized :: Ctx -> TypeId -> Either InvocationError Int
sized ctx t = maybe (Left (Internal "unsized type")) Right (typeSize (cxRegistry ctx) t)

-- Gas ---------------------------------------------------------------------------------------------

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
  (rc0, gas0) <- singleCells 2 ctx >>= \case
    [a, b] -> Right (a, b)
    _ -> Left (Internal "argument count")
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
      addHint "TestLessThanOrEqual" [("lhs", requestedImm), ("rhs", gas)] [("dst", hasEnough)]
      jumpNz hasEnough "HasEnoughGas"
      fixV <- constVar (u128Bound - requested)
      diff <- tempvar
      assertBinOp diff CAdd gas fixV
      bufferWriteAndInc rc diff
      jump "Failure"
      label "HasEnoughGas"
      updated <- tempvar
      assertBinOp updated CSub gas requestedImm
      bufferWriteAndInc rc updated
      pure [("Fallthrough", [[rc], [updated]], Nothing), ("Failure", [[rc], [gas]], Just t)]

withdrawGasAll :: Ctx -> Result
withdrawGasAll ctx = do
  (rc0, gas0, costs0) <- singleCells 3 ctx >>= \case
    [a, b, c] -> Right (a, b, c)
    _ -> Left (Internal "argument count")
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
  addHint "TestLessThanOrEqual" [("lhs", total), ("rhs", gas)] [("dst", hasEnough)]
  jumpNz hasEnough "HasEnoughGas"
  diff <- tempvar
  assertBinOp diff CSub gas total
  limit <- constVar u128Bound
  fixed <- tempvar
  assertBinOp fixed CAdd diff limit
  bufferWriteAndInc rc fixed
  jump "Failure"
  label "HasEnoughGas"
  updated <- tempvar
  assertBinOp updated CSub gas total
  bufferWriteAndInc rc updated
  pure [("Fallthrough", [[rc], [updated]], Nothing), ("Failure", [[rc], [gas]], Just t)]

-- | Upstream @build_calculate_unspent_gas@ for @redeposit_gas@.
redepositGas :: Ctx -> Bool -> Result
redepositGas ctx query = do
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
