-- | The reference Sierra to CASM compiler for the M1 libfunc subset.
--
-- The output is byte-identical to upstream @cairo-lang-sierra-to-casm@ 2.22.0 on every program
-- the subset accepts: the statement loop, reference annotations, branch propagation and
-- relocation reproduce @compiler.rs@, @annotations.rs@ and @relocations.rs@ (cited, not copied).
-- A program outside the subset is rejected before any code is produced, naming the first
-- unsupported libfunc.
--
-- Differences from upstream, none of which changes the bytes of an accepted program:
--
-- * Upstream panics (internal invariant failures) are reported as errors.
module HairyCairo.Compile
  ( CompileError (..)
  , StatementInfo (..)
  , Pre (..)
  , BranchOut (..)
  , CompiledProgram (..)
  , compileProgram
  , compileProgramWithGas
  , compileProgramWithEntryCosts
  , compileDescribed
  , compileSierraJson
  , renderCompileError
  ) where

import Control.Monad (foldM, forM_, unless, when)
import qualified Data.ByteString as BS
import Data.Foldable (toList)
import Data.List (find)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Set as Set
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..), instrWords, opSize, retInstr)
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Operand (DerefOrImm (..), ResOperand (..), fp)
import HairyCairo.Compile.ApChange
import HairyCairo.Compile.Gas (GasWallet, branchWallets, entryWallet)
import HairyCairo.Compile.Invocation
import HairyCairo.Compile.Libfuncs (compileInvocation)
import HairyCairo.Sierra.Json (decodeProgram)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry
import HairyCairo.Sierra.Syntax (Descriptions)

-- | Why compilation stopped.
data CompileError
  = JsonError !String
  | RegistryFailure !RegistryError
  | MetadataError !String
  | StatementError !Int !String
  | AssemblyError !String
  deriving stock (Eq, Show)

-- | Where a statement's code lies (upstream @SierraStatementDebugInfo@).
data StatementInfo = StatementInfo
  { siStart :: !Int
  , siEnd :: !Int
  , siInstruction :: !Int
  -- ^ Index of its first instruction.
  , siLibfunc :: !(Maybe (String, String))
  -- ^ The invoked libfunc's generic id and debug name, or 'Nothing' for @return@.
  , siPre :: !Pre
  , siBranches :: ![BranchOut]
  , siRelocs :: ![Reloc]
  -- ^ Instruction indices relative to 'siInstruction'.
  }
  deriving stock (Eq, Show)

-- | Public annotation before a statement. Wallet and frame checks stay
-- inside the compiler and do not change the certificate format.
data Pre = Pre
  { preRefs :: ![(VarId, RefValue)]
  , preApTracking :: !ApTracking
  , preStackSize :: !Int
  }
  deriving stock (Eq, Show)

-- | One branch of an invocation, as compiled.
data BranchOut = BranchOut
  { boTarget :: !Int
  -- ^ Target statement.
  , boApChange :: !ApChange
  , boRefs :: ![(VarId, [CellExpr])]
  -- ^ Each result variable and its cells, relative to @ap@ at the target.
  }
  deriving stock (Eq, Show)

-- | A compiled program.
data CompiledProgram = CompiledProgram
  { cpInstructions :: ![CasmInstr]
  -- ^ Relocated.
  , cpStatements :: ![StatementInfo]
  , cpBytecode :: ![Integer]
  -- ^ As upstream prints it: immediates signed.
  , cpMetadata :: !Metadata
  , cpUsesSierraExtensions :: !Bool
  -- ^ Later Sierra extensions are outside the pinned certificate format.
  }
  deriving stock (Eq, Show)

-- | A one-line description.
renderCompileError :: CompileError -> String
renderCompileError = \case
  JsonError e -> "invalid Sierra JSON: " <> e
  RegistryFailure (Unsupported g name) -> "unsupported libfunc " <> g <> " (first declared as " <> name <> ")"
  RegistryFailure (UnsupportedType name) -> "unsupported type " <> name
  RegistryFailure (SpecializationError name why) -> "cannot specialise " <> name <> ": " <> why
  RegistryFailure (MissingDeclaration what) -> "missing type declaration for " <> what
  MetadataError e -> "ap change metadata: " <> e
  StatementError i e -> "statement #" <> show i <> ": " <> e
  AssemblyError e -> "assembly: " <> e

-- | Decodes and compiles @program.sierra.json@ bytes.
compileSierraJson :: BS.ByteString -> Either CompileError CompiledProgram
compileSierraJson bytes = either (Left . JsonError) compileProgram (decodeProgram bytes)

-- | Per-statement annotations (upstream @StatementAnnotations@).
data Annotation = Annotation
  { anRefs :: !(Map VarId RefValue)
  , anFunction :: !FunctionId
  , anConvergence :: !Bool
  , anEnv :: !Environment
  , anWallet :: !(Maybe GasWallet)
  }

-- | The state of the statement loop.
data Loop = Loop
  { lpAnnotations :: !(Map Int Annotation)
  , lpInstructions :: ![CasmInstr]
  -- ^ Reversed.
  , lpCount :: !Int
  , lpOffset :: !Int
  , lpRelocs :: ![Reloc]
  -- ^ Program-wide instruction indices; reversed.
  , lpInfos :: ![StatementInfo]
  -- ^ Reversed.
  }

-- | Upstream @compile@.
compileProgram :: Program -> Either CompileError CompiledProgram
compileProgram = compileProgramWithGas True

-- | Pass False for Sierra built with automatic withdrawals disabled.
compileProgramWithGas :: Bool -> Program -> Either CompileError CompiledProgram
compileProgramWithGas gas = compileUsing gas (if gas then computeMetadata else apMetadata)

-- | Compile metered Sierra with fixed Const costs at function entry
-- statements. This does not validate a Starknet class. Ordinary Sierra
-- certificates do not establish these additional constraints.
compileProgramWithEntryCosts :: Map Int Int -> Program -> Either CompileError CompiledProgram
compileProgramWithEntryCosts entries = compileUsing True (computeMetadataWithEntryCosts entries)

-- | Compile metered Sierra whose operations come from other descriptions. No certificate covers
-- the result. This serves the operation workbench.
compileDescribed :: Descriptions -> Program -> Either CompileError CompiledProgram
compileDescribed ds = compileIn (buildRegistryWith ds) True computeMetadata

compileUsing :: Bool -> (Program -> Registry -> Either String Metadata) -> Program -> Either CompileError CompiledProgram
compileUsing = compileIn buildRegistry

compileIn :: (Program -> Either RegistryError Registry) -> Bool -> (Program -> Registry -> Either String Metadata) -> Program -> Either CompileError CompiledProgram
compileIn registry metered solve prog = do
  reg <- either (Left . RegistryFailure) Right (registry prog)
  md <- either (Left . MetadataError) Right (solve prog reg)
  let stmts = zip [0 ..] (toList (progStatements prog))
      backwards =
        Set.fromList
          [ t
          | (i, Invoke inv) <- stmts
          , BranchInfo (ToStatement t) _ <- invBranches inv
          , t < i
          ]
  entries <- foldM (entryAnnotation reg md) Map.empty (progFunctions prog)
  final <- foldM (statement reg md backwards) (Loop entries [] 0 0 [] []) stmts
  let instrs = reverse (lpInstructions final)
      infos = reverse (lpInfos final)
      starts = Map.fromList (zip [0 :: Int ..] (map siStart infos))
      pcs = scanl (+) 0 (map opSize instrs)
      relocs = Map.fromListWith (flip (<>)) [(relocInstruction r, [relocTarget r]) | r <- reverse (lpRelocs final)]
      codeEnd = case reverse infos of
        s : _ -> siEnd s
        [] -> 0
  consts <- either (Left . AssemblyError) Right (constSegments reg prog)
  relocated <- sequence (zipWith3 (relocate starts codeEnd consts relocs) [0 ..] pcs instrs)
  bytecode <- either (Left . AssemblyError) (Right . concat) (traverse instrWords relocated)
  retWord <- either (Left . AssemblyError) Right (instrWords retInstr)
  let tail' = concat [retWord <> csValues seg | (_, seg) <- csSegments consts]
  pure (CompiledProgram relocated infos (bytecode <> tail') md (usesSierraExtensions prog))
  where
    relocate starts codeEnd consts relocs idx pc i = case Map.lookup (idx :: Int) relocs of
      Nothing -> Right i
      Just targets -> foldM (\acc t -> target starts codeEnd consts t >>= \s -> shift acc (s - pc)) i targets

    -- Upstream @Relocation::apply@.
    target starts codeEnd consts = \case
      RelStatement t ->
        maybe (Left (AssemblyError ("relocation to unknown statement #" <> show t))) Right (Map.lookup t starts)
      RelCircuit ty -> case Map.lookup ty (csCircuits consts) of
        Nothing -> Left (AssemblyError "unknown circuit offset table")
        Just offset -> Right (codeEnd + offset)
      RelEndOfProgram -> Right (codeEnd + csTotalSize consts)
      RelSegment seg -> (\sg -> codeEnd + csOffset sg) <$> segment consts seg
      RelConst seg ty -> do
        sg <- segment consts seg
        off <- maybe (Left (AssemblyError "const type not found in its segment")) Right (lookup ty (csConstOffsets sg))
        pure (codeEnd + csOffset sg + off)

    segment consts seg = maybe (Left (AssemblyError "unknown const segment")) Right (lookup seg (csSegments consts))

    shift i delta = case instrBody i of
      Call True (Imm v) | not (instrIncAp i) -> Right i {instrBody = Call True (Imm (v + toInteger delta))}
      Jump True (Imm v) -> Right i {instrBody = Jump True (Imm (v + toInteger delta))}
      Jnz c (Imm v) -> Right i {instrBody = Jnz c (Imm (v + toInteger delta))}
      AssertEq a (ResBinOp op x (Imm v)) -> Right i {instrBody = AssertEq a (ResBinOp op x (Imm (v + toInteger delta)))}
      _ -> Left (AssemblyError "bad relocation")

    entryAnnotation reg md acc f = do
      refs <- paramRefs reg f
      wallet <- if metered
        then Just <$> either (Left . MetadataError) Right (entryWallet (mdGas md) (fnId f))
        else pure Nothing
      let initial = Environment (ApEnabled 0 BaseFunctionStart) 0 BeforeAllocation
      setOrAssert acc (fnEntry f) (Annotation refs (fnId f) False initial wallet)

    paramRefs reg f = go (-3) (zip [0 ..] (reverse (fnParams f))) Map.empty
      where
        go :: Int -> [(Int, (VarId, TypeId))] -> Map VarId RefValue -> Either CompileError (Map VarId RefValue)
        go _ [] acc = Right acc
        go offset ((paramIdx, (var, ty)) : rest) acc = do
          size <- maybe (Left (StatementError (fnEntry f) "parameter of unsized type")) Right (typeSize reg ty)
          let cells = [EDeref (fp (fromIntegral i)) | i <- [offset - size + 1 .. offset]]
              rv = RefValue cells ty Nothing (IntroPoint Nothing (fnEntry f) paramIdx)
          when (Map.member var acc) (Left (StatementError (fnEntry f) "duplicate parameter"))
          go (offset - size) rest (Map.insert var rv acc)

    statement reg md backwards lp (idx, st) = do
      (ann, lp0) <- takeAnnotation backwards lp idx
      case st of
        Return vars -> do
          (taken, remaining) <- takeVars idx vars (anRefs ann)
          case Map.keys remaining of
            (VarId v : _) -> Left (StatementError idx ("variable [" <> show v <> "] is dangling at a return"))
            [] -> pure ()
          let expected =
                maybe ApDisabled (`ApEnabled` BaseFunctionStart) (Map.lookup (anFunction ann) (mdFunctionApChange md))
          unless (envApTracking (anEnv ann) == expected) $
            Left
              ( StatementError
                  idx
                  ("function ap change mismatch: expected " <> show expected <> ", found " <> show (envApTracking (anEnv ann)))
              )
          case envFrame (anEnv ann) of
            Allocating _ _ -> Left (StatementError idx "locals were allocated but finalize_locals was not called")
            _ -> pure ()
          retTypes <- maybe (Left (StatementError idx "unknown function")) (Right . fnRetTypes) (findFunction (anFunction ann))
          unless (map rvType taken == retTypes) (Left (StatementError idx "return types do not match the signature"))
          mapM_ (validateSize reg idx) taken
          unless (checkReferencesOnStack taken) (Left (StatementError idx "return arguments are not on the stack"))
          pure (emit lp0 Nothing (pre ann) [] [retInstr] [])
        Invoke inv -> do
          lf <- maybe (Left (StatementError idx "undeclared libfunc")) Right (lookupLibfunc reg (invLibfunc inv))
          (taken, remaining) <- takeVars idx (invArgs inv) (anRefs ann)
          checkBasicStructure idx inv (lfSig lf)
          unless (map rvType taken == sigParams (lfSig lf)) $
            Left (StatementError idx "argument types do not match the libfunc signature")
          mapM_ (validateSize reg idx) taken
          compiled <-
            either (Left . StatementError idx . show) Right $
              compileInvocation (Ctx reg md idx inv lf taken (anEnv ann))
          unless (length (ciBranches compiled) == length (invBranches inv)) $
            Left (StatementError idx "branch count mismatch")
          let outs =
                [ BranchOut (nextStatement idx (biTarget bi)) (bcApChange bc) (zip (biResults bi) (map orCells (bcRefs bc)))
                | (bi, bc) <- zip (invBranches inv) (ciBranches compiled)
                ]
              lp1 =
                emit
                  lp0
                  (Just (lfGeneric lf, libfuncName prog (invLibfunc inv)))
                  (pre ann)
                  outs
                  (ciInstructions compiled)
                  (ciRelocations compiled)
              branching = length (ciBranches compiled) > 1
          when branching $
            forM_ (invBranches inv) $ \bi -> do
              let dst = nextStatement idx (biTarget bi)
              unless (isBranchAlign dst) (Left (StatementError idx ("expected branch_align at #" <> show dst)))
          wallets <- case anWallet ann of
            Nothing -> pure (replicate (length (ciBranches compiled)) Nothing)
            Just available -> do
              let ap = Map.findWithDefault 0 idx (mdVariableValues md)
              balances <- either (Left . StatementError idx) Right (branchWallets reg (mdGas md) idx ap lf available)
              unless (length balances == length (ciBranches compiled)) (Left (StatementError idx "gas branch count mismatch"))
              pure (map Just balances)
          foldM
            (\l (bi, bc, wallet) -> propagate l idx (nextStatement idx (biTarget bi))
              ann {anRefs = remaining, anEnv = ciEnvironment compiled, anWallet = wallet} bi bc branching)
            lp1
            (zip3 (invBranches inv) (ciBranches compiled) wallets)

    findFunction f = find ((== f) . fnId) (progFunctions prog)

    pre ann = Pre (Map.toList (anRefs ann)) (envApTracking (anEnv ann)) (envStackSize (anEnv ann))

    emit lp name preAnn outs instrs relocs =
      let size = sum (map opSize instrs)
       in lp
            { lpInstructions = reverse instrs <> lpInstructions lp
            , lpCount = lpCount lp + length instrs
            , lpOffset = lpOffset lp + size
            , lpRelocs = reverse [Reloc (lpCount lp + relocInstruction r) (relocTarget r) | r <- relocs] <> lpRelocs lp
            , lpInfos = StatementInfo (lpOffset lp) (lpOffset lp + size) (lpCount lp) name preAnn outs relocs : lpInfos lp
            }

    -- Upstream @propagate_annotations@.
    propagate lp src dst ann bi bc mustSet = do
      let err :: String -> Either CompileError a
          err = Left . StatementError src
      when (mustSet && Map.member dst (lpAnnotations lp)) $
        err ("annotation for #" <> show dst <> " already set by another branch")
      shifted <-
        traverse
          ( \rv -> do
              cells <-
                either (const (err ("cannot apply the ap change to a reference reaching #" <> show dst))) Right $
                  traverse (exprApplyApChange (bcApChange bc)) (rvCells rv)
              pure rv {rvCells = cells, rvStackIdx = if bcClearOldStack bc then Nothing else rvStackIdx rv}
          )
          (anRefs ann)
      unless (length (biResults bi) == length (bcRefs bc)) (err "result count mismatch")
      refs <-
        foldM
          ( \m (v, o) -> do
              when (Map.member v m) (err "a branch result overrides a live variable")
              let intro = either id (IntroPoint (Just src) dst) (orIntro o)
              pure (Map.insert v (RefValue (orCells o) (orType o) (orStackIdx o) intro) m)
          )
          shifted
          (zip (biResults bi) (bcRefs bc))
      let (stackSize, refs') = compactStack (bcNewStackSize bc) refs
      tracking <- case bcTracking bc of
        TrackDisable -> Right ApDisabled
        TrackEnable -> case envApTracking (anEnv ann) of
          ApDisabled -> Right (ApEnabled 0 (BaseStatement dst))
          _ -> err "ap tracking is already enabled"
        TrackNone -> Right $ case (envApTracking (anEnv ann), bcApChange bc) of
          (ApEnabled cur base, Known c) -> ApEnabled (cur + c) base
          _ -> ApDisabled
      anns <-
        setOrAssert
          (lpAnnotations lp)
          dst
          (Annotation refs' (anFunction ann) (not mustSet) (Environment tracking stackSize (envFrame (anEnv ann))) (anWallet ann))
      pure lp {lpAnnotations = anns}

    takeAnnotation backwards lp idx = case Map.lookup idx (lpAnnotations lp) of
      Nothing -> Left (StatementError idx "statement is unreachable or has no annotations")
      Just ann ->
        let anns = if Set.member idx backwards then lpAnnotations lp else Map.delete idx (lpAnnotations lp)
         in Right (ann, lp {lpAnnotations = anns})

    takeVars idx vars refs = do
      (acc, rest) <- foldM step ([], refs) vars
      pure (reverse acc, rest)
      where
        step (acc, m) v@(VarId n) = case Map.lookup v m of
          Nothing -> Left (StatementError idx ("missing reference [" <> show n <> "]"))
          Just rv -> Right (rv : acc, Map.delete v m)

    validateSize reg idx rv = case typeSize reg (rvType rv) of
      Just s | s == length (rvCells rv) -> Right ()
      _ -> Left (StatementError idx "reference size does not match its type")

    -- Upstream @check_basic_structure@.
    checkBasicStructure idx inv sig = do
      let fallthroughOk = case sigFallthrough sig of
            Just k -> case drop k (invBranches inv) of
              (b : _) -> biTarget b == Fallthrough
              [] -> False
            Nothing -> True
          ok =
            length (invArgs inv) == length (sigParams sig)
              && map (length . biResults) (invBranches inv) == map (length . brVars) (sigBranches sig)
              && fallthroughOk
      unless ok (Left (StatementError idx "invocation does not match the libfunc signature"))

    isBranchAlign dst = case statementAt prog dst of
      Just (Invoke inv) -> fmap (longGeneric . ldLong) (find ((== invLibfunc inv) . ldId) (progLibfuncs prog)) == Just "branch_align"
      _ -> False

-- | The stack compaction at the end of @propagate_annotations@: keeps only the contiguous run of
-- stack slots at the top that are still referenced.
compactStack :: Int -> Map VarId RefValue -> (Int, Map VarId RefValue)
compactStack newSize refs
  | newSize == 0 = (0, refs)
  | trailing == newSize = (newSize, refs)
  | otherwise = (trailing, Map.map (\rv -> rv {rvStackIdx = rvStackIdx rv >>= adjust}) refs)
  where
    used = Set.fromList [k | rv <- Map.elems refs, Just k <- [rvStackIdx rv]]
    trailing = length (takeWhile (`Set.member` used) [newSize - 1, newSize - 2 .. 0])
    fixBy = newSize - trailing
    adjust k = if k >= fixBy then Just (k - fixBy) else Nothing

-- | Upstream @set_or_assert@ (environment and reference consistency at merges).
setOrAssert :: Map Int Annotation -> Int -> Annotation -> Either CompileError (Map Int Annotation)
setOrAssert anns idx new = case Map.lookup idx anns of
  Nothing -> Right (Map.insert idx new anns)
  Just old -> do
    let err :: String -> Either CompileError ()
        err = Left . StatementError idx
        tracked = case envApTracking (anEnv new) of
          ApEnabled _ _ -> True
          ApDisabled -> False
    unless (anFunction old == anFunction new) (err "inconsistent function id")
    unless (envApTracking (anEnv old) == envApTracking (anEnv new)) (err "inconsistent ap tracking at a merge")
    unless (envFrame (anEnv old) == envFrame (anEnv new)) (err "inconsistent frame state at a merge")
    unless (anWallet old == anWallet new) (err "inconsistent gas wallet at a merge")
    unless (Map.size (anRefs old) == Map.size (anRefs new)) (err "variable count mismatch at a merge")
    forM_ (Map.toList (anRefs new)) $ \(v@(VarId n), actual) -> case Map.lookup v (anRefs old) of
      Nothing -> err ("missing variable [" <> show n <> "] at a merge")
      Just expected -> do
        unless (rvType actual == rvType expected) (err ("type mismatch for [" <> show n <> "] at a merge"))
        unless (rvCells actual == rvCells expected) (err ("expression mismatch for [" <> show n <> "] at a merge"))
        unless (rvStackIdx actual == rvStackIdx expected) (err ("stack index mismatch for [" <> show n <> "] at a merge"))
        let consistent =
              isJust (rvStackIdx actual)
                || all exprCanApplyUnknown (rvCells actual)
                || (tracked && rvIntro actual == rvIntro expected)
        unless consistent (err ("inconsistent reference [" <> show n <> "] at a merge"))
    unless (anConvergence old) (err "invalid convergence")
    Right anns

-- | Upstream @ConstSegment@.
data ConstSegment = ConstSegment
  { csValues :: ![Integer]
  , csConstOffsets :: ![(TypeId, Int)]
  -- ^ Latest first (a repeated type points at its last copy, as upstream's map insert does).
  , csOffset :: !Int
  -- ^ From the end of the code.
  }

-- | Ordinary constants followed by circuit offset tables.
data ConstsInfo = ConstsInfo
  { csSegments :: ![(Int, ConstSegment)]
  , csCircuits :: !(Map TypeId Int)
  , csTotalSize :: !Int
  }

-- | Upstream @ConstsInfo::new@: every @const_as_box@ declaration, in declaration order, appends
-- its constant to its segment; segments must be numbered in order of first use.
constSegments :: Registry -> Program -> Either String ConstsInfo
constSegments reg prog = do
  let declarations = [lf | d <- progLibfuncs prog, Just lf <- [lookupLibfunc reg (ldId d)]]
      circuits = [(t, table) | lf <- declarations, Algorithm "circuit_descriptor" [VType t, _, _, VList table'] <- [lfBody lf], let table = [n | VInt n <- table']]
  filled <- foldM add [] declarations
  let ordinary = reverse filled
      tables = zip [length ordinary ..] [ConstSegment table [] 0 | (_, table) <- circuits]
      ordered = ordinary <> tables
  unless (map fst ordered == [0 .. length ordered - 1]) (Left "const segments out of order")
  let offsets = scanl (+) 0 [1 + length (csValues sg) | (_, sg) <- ordered]
      placed = [(i, sg {csOffset = o}) | ((i, sg), o) <- zip ordered offsets]
      starts = Map.fromList (zip (map fst circuits) (drop (length ordinary) offsets))
  pure (ConstsInfo placed starts (last offsets))
  where
    add acc lf = case lfBody lf of
      Algorithm "const_box" [VInt n, VType ty] -> do
        let seg = fromInteger n
        values <- constValues reg ty
        pure $ case lookup seg acc of
          Just sg ->
            [ (i, if i == seg then sg {csValues = csValues sg <> values, csConstOffsets = (ty, length (csValues sg)) : csConstOffsets sg} else x)
            | (i, x) <- acc
            ]
          Nothing -> (seg, ConstSegment values [(ty, 0)] 0) : acc
      _ -> pure acc
