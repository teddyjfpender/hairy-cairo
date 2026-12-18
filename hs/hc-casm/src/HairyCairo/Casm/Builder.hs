-- | A builder for straight-line and branching CASM with symbolic variables, labels, automatic
-- @ap++@ and per-branch final states. Behaviourally identical to upstream @CasmBuilder@
-- (@cairo-lang-casm-2.19.6/src/builder.rs@, cited, not copied): every libfunc body is written
-- against this interface, so byte equality with upstream depends on matching it exactly,
-- including when an instruction gets @ap++@ and how branch states are intersected.
--
-- Upstream panics become 'BuildError's: they are compiler bugs, never user errors.
module HairyCairo.Casm.Builder
  ( Var
  , BuildState (..)
  , BuildResult (..)
  , Branch (..)
  , BuildError (..)
  , Casm
  , runCasm
  , buildCasm
  , addVar
  , allocVar
  , tempvar
  , localvar
  , constVar
  , duplicateVar
  , addHint
  , assertEq
  , qm31Eq
  , assertBinOp
  , assertEqStoreTo
  , bufferWriteAndInc
  , maybeTempvar
  , maybeTempvarBinOp
  , getRefAndInc
  , addAp
  , increaseApChange
  , binOp
  , doubleDeref
  , jump
  , jumpNz
  , label
  , fail'
  , markUnreachable
  , call
  , ret
  , rescope
  , resetSteps
  , currApChange
  , getAdjusted
  , stateAdjusted
  , internal
  ) where

import Control.Monad (foldM, unless, when)
import Control.Monad.State.Strict (StateT, get, gets, lift, modify', put, runStateT)
import Data.Foldable (toList)
import Data.Int (Int16)
import Data.List (elemIndex)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Sequence (Seq, (|>))
import qualified Data.Sequence as Seq
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..), opSize)
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand

-- | A symbolic variable.
newtype Var = Var Int
  deriving stock (Eq, Ord, Show)

-- | The state of one control-flow path.
data BuildState = BuildState
  { bsVars :: !(Map Var CellExpr)
  , bsAllocated :: !Int
  , bsApChange :: !Int
  , bsSteps :: !Int
  }
  deriving stock (Eq, Show)

emptyState :: BuildState
emptyState = BuildState Map.empty 0 0 0

data LabelInfo = LabelInfo
  { liState :: !BuildState
  , liOffset :: !(Maybe Int)
  }

-- | A jump or call to a label: the label, the instruction index and its code offset.
data Reloc = Reloc !String !Int !Int

data Builder = Builder
  { bLabels :: !(Map String LabelInfo)
  , bMain :: !BuildState
  , bInstrs :: !(Seq CasmInstr)
  , bRelocs :: ![Reloc]
  -- ^ Reversed.
  , bHints :: ![Hint]
  -- ^ Reversed.
  , bVarCount :: !Int
  , bReachable :: !Bool
  , bNextOffset :: !Int
  }

-- | An internal invariant failed (upstream would panic).
newtype BuildError = BuildError String
  deriving stock (Eq, Show)

-- | The builder monad.
type Casm = StateT Builder (Either BuildError)

-- | One exit of a built body: its final state and the instructions to relocate to its target.
data Branch = Branch
  { branchState :: !BuildState
  , branchRelocations :: ![Int]
  }
  deriving stock (Eq, Show)

-- | The instructions and one 'Branch' per requested exit.
data BuildResult = BuildResult
  { brInstructions :: ![CasmInstr]
  , brBranches :: ![Branch]
  }
  deriving stock (Eq, Show)

-- | Fails with an internal error.
internal :: String -> Casm a
internal = lift . Left . BuildError

-- | Runs a body and builds it with the given exit names (upstream @CasmBuilder::build@).
runCasm :: Casm () -> [String] -> Either BuildError BuildResult
runCasm body names = snd <$> buildCasm body (const names)

-- | Runs a body that returns its own exits, then builds it with the exit names it names.
buildCasm :: Casm a -> (a -> [String]) -> Either BuildError (a, BuildResult)
buildCasm body names = do
  (a, b) <- runStateT body start
  r <- buildBranches (names a) b
  pure (a, r)
  where
    start = Builder Map.empty emptyState Seq.empty [] [] 0 True 0

-- | Upstream @CasmBuilder::build@.
buildBranches :: [String] -> Builder -> Either BuildError BuildResult
buildBranches names b = do
  unless (null (bHints b)) (Left (BuildError "build called with pending hints"))
  (instrs, branchRelocs) <- foldl relocate (Right (bInstrs b, Map.empty)) (reverse (bRelocs b))
  let unplaced = Map.filter (\li -> liOffset li == Nothing) (bLabels b)
      labels =
        if bReachable b then Map.insert "Fallthrough" (LabelInfo (bMain b) Nothing) unplaced else unplaced
  branches <- traverse (branch labels branchRelocs) (zip [0 :: Int ..] names)
  unless (Map.keysSet labels == Map.keysSet (Map.fromList [(n, ()) | n <- names]))
    (Left (BuildError "did not use all branches"))
  pure (BuildResult (toList instrs) branches)
  where
    relocate acc (Reloc lbl idx off) = do
      (is, brs) <- acc
      li <- maybe (Left (BuildError ("unknown label " <> lbl))) Right (Map.lookup lbl (bLabels b))
      case liOffset li of
        Just target -> pure (Seq.adjust' (setTarget (toInteger (target - off))) idx is, brs)
        Nothing -> case elemIndex lbl names of
          Just bi -> pure (is, Map.insertWith (flip (<>)) bi [idx] brs)
          Nothing -> Left (BuildError ("label " <> lbl <> " is neither placed nor an exit"))
    branch labels brs (i, name) = case Map.lookup name labels of
      Nothing -> Left (BuildError ("requested a non existing final label " <> name))
      Just li -> do
        let st = liState li
        unless (bsApChange st >= bsAllocated st)
          (Left (BuildError "not enough instructions to update ap"))
        pure (Branch st (Map.findWithDefault [] i brs))

setTarget :: Integer -> CasmInstr -> CasmInstr
setTarget v i = i {instrBody = go (instrBody i)}
  where
    go = \case
      Jnz c (Imm _) -> Jnz c (Imm v)
      Jump rel (Imm _) -> Jump rel (Imm v)
      Call rel (Imm _) -> Call rel (Imm v)
      other -> other

modifyMain :: (BuildState -> BuildState) -> Casm ()
modifyMain f = modify' (\b -> b {bMain = f (bMain b)})

-- | Introduces a variable with the given value.
addVar :: CellExpr -> Casm Var
addVar e = do
  b <- get
  let v = Var (bVarCount b)
  put b {bVarCount = bVarCount b + 1, bMain = (bMain b) {bsVars = Map.insert v e (bsVars (bMain b))}}
  pure v

-- | Allocates the next stack cell (@ap@ based) or local (@fp@ based).
allocVar :: Bool -> Casm Var
allocVar local = do
  n <- gets (bsAllocated . bMain)
  v <- addVar (EDeref (CellRef (if local then Fp else Ap) (fromIntegral n)))
  modifyMain (\s -> s {bsAllocated = bsAllocated s + 1})
  pure v

-- | @tempvar x;@
tempvar :: Casm Var
tempvar = allocVar False

-- | @localvar x;@
localvar :: Casm Var
localvar = allocVar True

-- | @const x = v;@
constVar :: Integer -> Casm Var
constVar = addVar . EImm

-- | @let y = x;@
duplicateVar :: Var -> Casm Var
duplicateVar v = unadjusted v >>= addVar

unadjusted :: Var -> Casm CellExpr
unadjusted v = do
  vars <- gets (bsVars . bMain)
  maybe (internal ("unknown variable " <> show v)) pure (Map.lookup v vars)

-- | The value of a variable relative to the current @ap@.
getAdjusted :: Var -> Casm CellExpr
getAdjusted v = do
  e <- unadjusted v
  n <- gets (bsApChange . bMain)
  maybe (internal "ap adjustment overflow") pure (exprApplyKnown n e)

-- | A variable's value relative to @ap@ at the end of a built branch.
stateAdjusted :: BuildState -> Var -> Either BuildError CellExpr
stateAdjusted st v = case Map.lookup v (bsVars st) >>= exprApplyKnown (bsApChange st) of
  Just e -> Right e
  Nothing -> Left (BuildError ("variable " <> show v <> " is not available at this exit"))

-- | Current @ap@ change of the main path.
currApChange :: Casm Int
currApChange = gets (bsApChange . bMain)

adjustCell :: CellRef -> Casm CellRef
adjustCell c = do
  n <- gets (bsApChange . bMain)
  maybe (internal "ap adjustment overflow") pure (cellApplyKnown n c)

adjustRes :: ResOperand -> Casm ResOperand
adjustRes r = do
  n <- gets (bsApChange . bMain)
  maybe (internal "ap adjustment overflow") pure (resApplyKnown n r)

asAdjustedCellRef :: Var -> Casm CellRef
asAdjustedCellRef v =
  unadjusted v >>= \case
    EDeref c -> adjustCell c
    e -> internal ("expected a deref, got " <> renderCellExpr e)

-- | Attaches a hint to the next instruction.
addHint :: String -> [(String, Var)] -> [(String, Var)] -> Casm ()
addHint name ins outs = do
  ins' <- traverse (\(n, v) -> (n,) <$> (unadjusted v >>= toRes >>= adjustRes)) ins
  outs' <- traverse (\(n, v) -> (n,) <$> asAdjustedCellRef v) outs
  modify' (\b -> b {bHints = Hint name ins' outs' : bHints b})
  where
    toRes = \case
      EDeref c -> pure (ResDeref c)
      EDoubleDeref c k -> pure (ResDoubleDeref c k)
      EImm v -> pure (ResImm v)
      EBinOp CAdd a b -> pure (ResBinOp OpAdd a b)
      EBinOp CMul a b -> pure (ResBinOp OpMul a b)
      EBinOp _ _ _ -> internal "hints to non ResOperand references are not supported"

-- | @assert dst = res;@ (upstream @assert_vars_eq@).
assertEq :: Var -> Var -> Casm ()
assertEq = equality AssertEq

-- | The QM31 extension shares operand placement with field equality.
qm31Eq :: Var -> Var -> Casm ()
qm31Eq = equality Qm31Eq

equality :: (CellRef -> ResOperand -> Body) -> Var -> Var -> Casm ()
equality make dst res = do
  a <- unadjusted dst >>= \case
    EDeref c -> pure c
    e -> internal ("assert destination is not a deref: " <> renderCellExpr e)
  (a', b) <- unadjusted res >>= \case
    EDeref c -> pure (a, ResDeref c)
    EDoubleDeref c k -> pure (a, ResDoubleDeref c k)
    EImm v -> pure (a, ResImm v)
    EBinOp CAdd x y -> pure (a, ResBinOp OpAdd x y)
    EBinOp CMul x y -> pure (a, ResBinOp OpMul x y)
    EBinOp CSub x y -> pure (x, ResBinOp OpAdd a y)
    EBinOp CDiv x y -> pure (x, ResBinOp OpMul a y)
  a'' <- adjustCell a'
  b' <- adjustRes b
  push (make a'' b') True

-- | @assert dst = lhs op rhs;@
assertBinOp :: Var -> CellOperator -> Var -> Var -> Casm ()
assertBinOp dst op lhs rhs = binOp op lhs rhs >>= assertEq dst

-- | @tempvar x = res;@ as an allocation followed by an assertion.
assertEqStoreTo :: Var -> Casm Var
assertEqStoreTo res = do
  t <- tempvar
  assertEq t res
  pure t

-- | @assert value = *(buffer++);@
bufferWriteAndInc :: Var -> Var -> Casm ()
bufferWriteAndInc buffer value = do
  (cell, off) <- bufferGetAndInc buffer
  loc <- addVar (EDoubleDeref cell off)
  assertEq value loc

bufferGetAndInc :: Var -> Casm (CellRef, Int16)
bufferGetAndInc buffer = do
  (base, off) <- cellRefPlusConst buffer 0
  setVar buffer (EBinOp CAdd base (Imm (toInteger off + 1)))
  pure (base, off)

setVar :: Var -> CellExpr -> Casm ()
setVar v e = modifyMain (\s -> s {bsVars = Map.insert v e (bsVars s)})

-- | @let x = *(buffer++);@
getRefAndInc :: Var -> Casm Var
getRefAndInc buffer = do
  (cell, off) <- cellRefPlusConst buffer 0
  setVar buffer (EBinOp CAdd cell (Imm (toInteger off + 1)))
  addVar (EDoubleDeref cell off)

-- | @maybe_tempvar x = v;@: reuses @v@'s cell when it is a deref (or a trivial +0 / *1).
maybeTempvar :: Var -> Casm Var
maybeTempvar v =
  unadjusted v >>= \case
    EDeref c -> addVar (EDeref c)
    EBinOp op a (Imm 0) | op `elem` [CAdd, CSub] -> addVar (EDeref a)
    EBinOp op a (Imm 1) | op `elem` [CMul, CDiv] -> addVar (EDeref a)
    _ -> do
      t <- allocVar False
      assertEq t v
      pure t

-- | @maybe_tempvar x = lhs op rhs;@
maybeTempvarBinOp :: CellOperator -> Var -> Var -> Casm Var
maybeTempvarBinOp op lhs rhs = binOp op lhs rhs >>= maybeTempvar

-- | @ap += n;@
addAp :: Int -> Casm ()
addAp n = do
  push (AddAp (ResImm (toInteger n))) False
  modifyMain (\s -> s {bsApChange = bsApChange s + n})

-- | Upstream @increase_ap_change@: accounts for @ap@ moved by instructions emitted outside the
-- builder (before it), without emitting anything.
increaseApChange :: Int -> Casm ()
increaseApChange n = modifyMain (\s -> s {bsApChange = bsApChange s + n, bsAllocated = bsAllocated s + n})

-- | @let x = lhs op rhs;@ (a deferred expression).
binOp :: CellOperator -> Var -> Var -> Casm Var
binOp op lhs rhs = do
  l <- unadjusted lhs
  (a, b) <- case l of
    EDeref c -> (c,) <$> (unadjusted rhs >>= derefOrImm)
    EBinOp CAdd a (Imm k) | op == CAdd ->
      unadjusted rhs >>= \case
        EImm r -> pure (a, Imm (k + r))
        _ -> internal "bin_op: add_with_const needs an immediate"
    _ -> internal "bin_op is supported only between a deref and a deref_or_imm"
  addVar (EBinOp op a b)
  where
    derefOrImm = \case
      EDeref c -> pure (Deref c)
      EImm v -> pure (Imm v)
      _ -> internal "wrong usage of bin_op operand"

-- | @let x = buffer[offset];@
doubleDeref :: Var -> Int16 -> Casm Var
doubleDeref v off = do
  (c, k) <- cellRefPlusConst v off
  addVar (EDoubleDeref c k)

cellRefPlusConst :: Var -> Int16 -> Casm (CellRef, Int16)
cellRefPlusConst v extra =
  unadjusted v >>= \case
    EDeref c -> pure (c, extra)
    EBinOp CAdd a (Imm k)
      | k + toInteger extra >= toInteger (minBound :: Int16)
      , k + toInteger extra <= toInteger (maxBound :: Int16)
      , k >= toInteger (minBound :: Int16)
      , k <= toInteger (maxBound :: Int16) ->
          pure (a, fromInteger (k + toInteger extra))
    _ -> internal "not a valid pointer"

nextInstruction :: Body -> Bool -> Casm CasmInstr
nextInstruction body incSupported = do
  b <- get
  unless (bReachable b) (internal "cannot add instructions at unreachable code")
  let s = bMain b
      inc = incSupported && bsAllocated s > bsApChange s
      s' = s {bsApChange = bsApChange s + (if inc then 1 else 0), bsSteps = bsSteps s + 1}
      i = CasmInstr body inc (reverse (bHints b))
  put b {bMain = s', bNextOffset = bNextOffset b + opSize i, bHints = []}
  pure i

push :: Body -> Bool -> Casm ()
push body incSupported = do
  i <- nextInstruction body incSupported
  modify' (\b -> b {bInstrs = bInstrs b |> i})

pushLabeled :: String -> Body -> Bool -> Casm ()
pushLabeled lbl body incSupported = do
  b <- get
  put b {bRelocs = Reloc lbl (Seq.length (bInstrs b)) (bNextOffset b) : bRelocs b}
  push body incSupported

intersect :: Bool -> BuildState -> BuildState -> Casm BuildState
intersect readOnly self other = do
  when (bsApChange self /= bsApChange other) (internal "merged branches not aligned on ap change")
  when (bsAllocated self /= bsAllocated other) (internal "merged branches not aligned on allocations")
  steps <-
    if readOnly
      then do
        unless (bsSteps self >= bsSteps other) (internal "finalized branch cannot be updated")
        pure (bsSteps self)
      else pure (max (bsSteps self) (bsSteps other))
  let keep v e = case Map.lookup v (bsVars other) of
        Nothing -> pure Nothing
        Just e'
          | e' == e -> pure (Just e)
          | otherwise -> internal "var mismatch between branches"
  vars <- Map.traverseMaybeWithKey keep (bsVars self)
  pure self {bsVars = vars, bsSteps = steps}

setOrTestLabel :: String -> BuildState -> Casm ()
setOrTestLabel lbl st = do
  labels <- gets bLabels
  li' <- case Map.lookup lbl labels of
    Just li -> (\s -> li {liState = s}) <$> intersect (liOffset li /= Nothing) (liState li) st
    Nothing -> pure (LabelInfo st Nothing)
  modify' (\b -> b {bLabels = Map.insert lbl li' (bLabels b)})

-- | @jump L;@
jump :: String -> Casm ()
jump lbl = do
  pushLabeled lbl (Jump True (Imm 0)) True
  st <- gets bMain
  modify' (\b -> b {bMain = emptyState})
  setOrTestLabel lbl st
  modify' (\b -> b {bReachable = False})

-- | @jump L if cond != 0;@
jumpNz :: Var -> String -> Casm ()
jumpNz cond lbl = do
  c <- asAdjustedCellRef cond
  pushLabeled lbl (Jnz c (Imm 0)) True
  gets bMain >>= setOrTestLabel lbl

-- | @L:@
label :: String -> Casm ()
label name = do
  b <- get
  li <- case Map.lookup name (bLabels b) of
    Just li
      | bReachable b -> (\s -> li {liState = s}) <$> intersect False (liState li) (bMain b)
      | otherwise -> pure li
    Nothing
      | bReachable b -> pure (LabelInfo (bMain b) Nothing)
      | otherwise -> internal ("no known value for state on reaching " <> name)
  b' <- get
  let li' = li {liOffset = Just (bNextOffset b')}
  put b' {bLabels = Map.insert name li' (bLabels b'), bMain = liState li', bReachable = True}

-- | @fail;@: an unsatisfiable @[fp - 1] = [fp - 1] + 1@.
fail' :: Casm ()
fail' = do
  let c = CellRef Fp (-1)
  push (AssertEq c (ResBinOp OpAdd c (Imm 1))) False
  markUnreachable

-- | Upstream @State::validate_finality@: every allocation has had its @ap++@.
validateFinality :: Casm ()
validateFinality = do
  s <- gets bMain
  unless (bsApChange s >= bsAllocated s) (internal "not enough instructions to update ap")

-- | @call L;@ (upstream @CasmBuilder::call@): every @ap@-based variable is passed to the called
-- function's state, rebased to @fp@ past the two cells the call pushes, and dropped from the
-- caller's; @fp@-based variables stay with the caller; immediates go to both; a binary
-- expression mixing the two registers is dropped from both. The caller continues with a fresh
-- frame accounting (@ap@ change and allocations reset).
call :: String -> Casm ()
call lbl = do
  validateFinality
  s <- gets bMain
  let apChange = bsApChange s
      classify = \case
        EDeref c -> byReg c
        EDoubleDeref c _ -> byReg c
        EImm _ -> (True, True)
        EBinOp _ a (Deref c)
          | cellReg a == cellReg c -> byReg c
          | otherwise -> (False, False)
        EBinOp _ _ (Imm _) -> (True, True)
      byReg c = if cellReg c == Ap then (True, False) else (False, True)
      toFp = \case
        EDeref c -> EDeref (onFp c)
        EDoubleDeref c k -> EDoubleDeref (onFp c) k
        EImm v -> EImm v
        EBinOp op a b -> EBinOp op (onFp a) (case b of Deref c -> Deref (onFp c); i -> i)
      onFp (CellRef _ k) = CellRef Fp k
      split (fn, mn) (v, e) = do
        let (toFunction, toMain) = classify e
        fn' <-
          if toFunction
            then case exprApplyKnown (apChange + 2) e of
              Just e' -> pure (Map.insert v (toFp e') fn)
              Nothing -> internal "ap adjustment overflow"
            else pure fn
        pure (fn', if toMain then Map.insert v e mn else mn)
  (functionVars, mainVars) <- foldM split (Map.empty, Map.empty) (Map.toList (bsVars s))
  pushLabeled lbl (Call True (Imm 0)) False
  modifyMain (\st -> st {bsVars = mainVars, bsAllocated = 0, bsApChange = 0})
  setOrTestLabel lbl emptyState {bsVars = functionVars}
  where
    cellReg (CellRef r _) = r

-- | @ret;@
ret :: Casm ()
ret = do
  validateFinality
  push Ret False
  markUnreachable

-- | @rescope { new = value, ... };@ (upstream @CasmBuilder::rescope@): only the listed variables
-- survive, each holding the adjusted value of its source, and the frame accounting restarts.
rescope :: [(Var, Var)] -> Casm ()
rescope pairs = do
  validateFinality
  values <- traverse (\(new, value) -> (new,) <$> getAdjusted value) pairs
  modifyMain (\st -> st {bsVars = Map.fromList values, bsApChange = 0, bsAllocated = 0})

-- | Upstream @reset_steps@ (the @#{ steps = 0; }@ of @casm_build_extend!@): the step count only
-- matters to the read-only label intersection, which it must match.
resetSteps :: Casm ()
resetSteps = modifyMain (\st -> st {bsSteps = 0})

-- | Marks the current point unreachable.
markUnreachable :: Casm ()
markUnreachable = modify' (\b -> b {bReachable = False})
