-- | What compiling one invocation produces, and the two ways a libfunc body produces it:
-- directly ('build') or through the CASM builder ('buildFromCasm').
--
-- Reproduces @cairo-lang-sierra-to-casm-2.19.6/src/invocations/mod.rs@ (@BranchChanges::new@,
-- @build@, @build_from_casm_builder@, @add_input_variables!@) and the reference types of
-- @references.rs@ and @environment/@ (cited, not copied).
module HairyCairo.Compile.Invocation
  ( -- * References and environment
    IntroPoint (..)
  , RefValue (..)
  , ApTrackingBase (..)
  , ApTracking (..)
  , FrameState (..)
  , Environment (..)
    -- * Compiled invocations
  , TrackingChange (..)
  , OutRef (..)
  , BranchChanges (..)
  , RelocTarget (..)
  , Reloc (..)
  , Compiled (..)
  , Ctx (..)
  , Exit
  , InvocationError (..)
  , build
  , buildFromCasm
  , buildFromCasmPre
  , tokenUsage
  , nonFallthroughTarget
    -- * Inputs
  , refCells
  , singleCells
  , inputDeref
  , inputDerefOrImm
  , inputBuffer
  , checkReferencesOnStack
  ) where

import Control.Monad (unless, zipWithM)
import qualified Data.Map.Strict as Map
import HairyCairo.Casm.Assembly (CasmInstr)
import HairyCairo.Casm.Builder
import HairyCairo.Casm.Expression
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand
import HairyCairo.Compile.ApChange
import HairyCairo.Compile.Gas (Token, gasValue)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

-- | Where a reference was introduced (upstream @IntroductionPoint@).
data IntroPoint = IntroPoint
  { ipSource :: !(Maybe Int)
  , ipDestination :: !Int
  , ipOutput :: !Int
  }
  deriving stock (Eq, Show)

-- | A variable's cells, type and stack position (upstream @ReferenceValue@).
data RefValue = RefValue
  { rvCells :: ![CellExpr]
  , rvType :: !TypeId
  , rvStackIdx :: !(Maybe Int)
  , rvIntro :: !IntroPoint
  }
  deriving stock (Eq, Show)

-- | What tracked @ap@ changes are measured from.
data ApTrackingBase = BaseStatement !Int | BaseFunctionStart
  deriving stock (Eq, Show)

-- | Upstream @ApTracking@.
data ApTracking = ApDisabled | ApEnabled !Int !ApTrackingBase
  deriving stock (Eq, Show)

-- | Upstream @FrameState@ (@environment/frame_state.rs@).
data FrameState
  = BeforeAllocation
  | Allocating !Int !Int
  -- ^ Allocated cells, and the tracked @ap@ change at which locals start.
  | Finalized !Int
  deriving stock (Eq, Show)

-- | Upstream @Environment@, without the gas wallet (which upstream only uses to double-check the
-- gas metadata; see the package README).
data Environment = Environment
  { envApTracking :: !ApTracking
  , envStackSize :: !Int
  , envFrame :: !FrameState
  }
  deriving stock (Eq, Show)

-- | Upstream @ApTrackingChange@.
data TrackingChange = TrackEnable | TrackDisable | TrackNone
  deriving stock (Eq, Show)

-- | An output reference, before it is given a variable id.
data OutRef = OutRef
  { orCells :: ![CellExpr]
  , orType :: !TypeId
  , orStackIdx :: !(Maybe Int)
  , orIntro :: !(Either IntroPoint Int)
  -- ^ An existing introduction point, or a new output index.
  }
  deriving stock (Eq, Show)

-- | Upstream @BranchChanges@ (without gas costs).
data BranchChanges = BranchChanges
  { bcRefs :: ![OutRef]
  , bcApChange :: !ApChange
  , bcTracking :: !TrackingChange
  , bcClearOldStack :: !Bool
  , bcNewStackSize :: !Int
  }
  deriving stock (Eq, Show)

-- | Upstream @Relocation@: where an instruction's immediate must point.
data RelocTarget
  = RelStatement !Int
  -- ^ A statement's start.
  | RelSegment !Int
  -- ^ A constant segment's start (its @ret@ word).
  | RelConst !Int !TypeId
  -- ^ A constant in a constant segment.
  | RelCircuit !TypeId
  -- ^ Circuit descriptor segment start.
  | RelEndOfProgram
  -- ^ Past the code and every constant segment.
  deriving stock (Eq, Show)

-- | Relocate an instruction (by index within the invocation).
data Reloc = Reloc
  { relocInstruction :: !Int
  , relocTarget :: !RelocTarget
  }
  deriving stock (Eq, Show)

-- | Upstream @CompiledInvocation@.
data Compiled = Compiled
  { ciInstructions :: ![CasmInstr]
  , ciRelocations :: ![Reloc]
  , ciBranches :: ![BranchChanges]
  , ciEnvironment :: !Environment
  -- ^ The environment every branch continues with (the frame state may have changed).
  }
  deriving stock (Eq, Show)

-- | Everything a libfunc body may consult (upstream @CompiledInvocationBuilder@).
data Ctx = Ctx
  { cxRegistry :: !Registry
  , cxMetadata :: !Metadata
  , cxIdx :: !Int
  , cxInvocation :: !Invocation
  , cxLibfunc :: !Libfunc
  , cxRefs :: ![RefValue]
  , cxEnv :: !Environment
  }

-- | A builder exit: its label, the variables (cells) of each output, and its target statement.
type Exit = (String, [[Var]], Maybe Int)

-- | Why an invocation could not be compiled. Upstream reports these as errors or panics; both
-- mean the program is malformed or the compiler is wrong, never a silent miscompile.
data InvocationError
  = InvalidArgument !String
  | BuilderFailure !String
  | Internal !String
  deriving stock (Eq, Show)

-- | The invocation's token usages from the gas metadata (upstream @token_usages@).
tokenUsage :: Ctx -> Token -> Int
tokenUsage ctx = gasValue (mdGas (cxMetadata ctx)) (cxIdx ctx)

-- | Upstream @CompiledInvocationBuilder::build@.
build :: Ctx -> [CasmInstr] -> [Reloc] -> [[[CellExpr]]] -> Either InvocationError Compiled
build ctx instrs relocs outputs = do
  let sigs = sigBranches (lfSig (cxLibfunc ctx))
  changes <- either (Left . Internal) Right (libfuncApChanges (cxRegistry ctx) (tokenUsage ctx) (cxLibfunc ctx))
  unless (length sigs == length outputs && length sigs == length changes)
    (Left (Internal "output expressions do not match the signature"))
  branches <- sequence (zipWith3 (branchChanges ctx) sigs changes outputs)
  pure (Compiled instrs relocs branches (cxEnv ctx))

branchChanges :: Ctx -> BranchSig -> LibApChange -> [[CellExpr]] -> Either InvocationError BranchChanges
branchChanges ctx sig change exprs = do
  unless (length exprs == length (brVars sig))
    (Left (Internal "the number of expressions does not match the branch's outputs"))
  let md = cxMetadata ctx
      tracking = case change of
        LEnableApTracking -> TrackEnable
        LDisableApTracking -> TrackDisable
        _ -> TrackNone
  apChange <- case change of
    LKnown x -> Right (Known x)
    LEnableApTracking -> Right (Known 0)
    LDisableApTracking -> Right (Known 0)
    LAtLocalsFinalization _ -> Right (Known 0)
    LFinalizeLocals -> case envFrame (cxEnv ctx) of
      Finalized n -> Right (Known n)
      _ -> Left (Internal "unexpected frame state")
    LFunctionCall f -> Right (maybe Unknown (Known . (+ 2)) (Map.lookup f (mdFunctionApChange md)))
    LFromMetadata -> Right (Known (Map.findWithDefault 0 (cxIdx ctx) (mdVariableValues md)))
    LUnknown -> Right Unknown
  let
      clear = brApChange sig /= SApKnown True
      base = if clear then 0 else envStackSize (cxEnv ctx)
      param i = cxRefs ctx !! i
      outRef (outIdx, (cells, OutVar ty ref)) =
        let stackIdx = case ref of
              NewTempVar k -> Just (base + k)
              SameAsParam p | not clear -> rvStackIdx (param p)
              _ -> Nothing
            intro = case ref of
              SameAsParam p -> Left (rvIntro (param p))
              _ -> Right outIdx
         in OutRef cells ty stackIdx intro
      refs = map outRef (zip [0 ..] (zip exprs (brVars sig)))
      newSize = maximum (base : [k + 1 | Just k <- map orStackIdx refs])
  pure (BranchChanges refs apChange tracking clear newSize)

-- | Upstream @build_from_casm_builder@: runs the body, checks each exit's @ap@ change against
-- the libfunc's declared one, and reads each exit's outputs.
buildFromCasm :: Ctx -> Casm [Exit] -> Either InvocationError Compiled
buildFromCasm ctx = buildFromCasmPre ctx [] []

-- | Upstream @build_from_casm_builder_ex@: as 'buildFromCasm', after fixed pre-instructions
-- (with their own relocations) that the body's @ap@ accounting already includes.
buildFromCasmPre :: Ctx -> [CasmInstr] -> [Reloc] -> Casm [Exit] -> Either InvocationError Compiled
buildFromCasmPre ctx pre preRelocs body = do
  (exits, result) <- either (\(BuildError e) -> Left (BuilderFailure e)) Right (buildCasm body (map (\(n, _, _) -> n)))
  expected <- either (Left . Internal) Right (libfuncApChanges (cxRegistry ctx) (tokenUsage ctx) (cxLibfunc ctx))
  let actual = map (LKnown . bsApChange . branchState) (brBranches result)
  unless (expected == actual)
    (Left (Internal ("wrong ap changes: expected " <> show expected <> ", built " <> show actual)))
  relocs <- concat <$> zipWithM branchRelocs (brBranches result) exits
  outputs <- zipWithM branchOutputs (brBranches result) exits
  build ctx (pre <> brInstructions result) (preRelocs <> relocs) outputs
  where
    offset = length pre
    branchRelocs br (_, _, target) = case (branchRelocations br, target) of
      ([], Nothing) -> pure []
      (idxs, Just t) | not (null idxs) -> pure [Reloc (offset + i) (RelStatement t) | i <- idxs]
      _ -> Left (Internal "no relocations if nowhere to relocate to")
    branchOutputs br (_, vars, _) =
      traverse (traverse (either (\(BuildError e) -> Left (BuilderFailure e)) Right . stateAdjusted (branchState br))) vars

-- | The target of the second branch of a two-way branching invocation.
nonFallthroughTarget :: Ctx -> Either InvocationError Int
nonFallthroughTarget ctx = case invBranches (cxInvocation ctx) of
  [BranchInfo Fallthrough _, BranchInfo (ToStatement t) _] -> Right t
  _ -> Left (Internal "malformed invocation")

-- | All argument cells.
refCells :: Ctx -> [[CellExpr]]
refCells = map rvCells . cxRefs

-- | Exactly @n@ single-cell arguments.
singleCells :: Int -> Ctx -> Either InvocationError [CellExpr]
singleCells n ctx
  | length (cxRefs ctx) /= n = Left (InvalidArgument ("expected " <> show n <> " arguments"))
  | otherwise = traverse one (refCells ctx)
  where
    one [c] = Right c
    one _ = Left (InvalidArgument "expected a single-cell argument")

liftInput :: Maybe CellExpr -> Casm Var
liftInput = maybe (internal "one of the arguments does not satisfy the libfunc's requirements") addVar

-- | @deref x;@
inputDeref :: CellExpr -> Casm Var
inputDeref e = liftInput (EDeref <$> toDeref e)

-- | @deref_or_immediate x;@
inputDerefOrImm :: CellExpr -> Casm Var
inputDerefOrImm e = liftInput $ toDerefOrImm e >>= \case
  Deref c -> Just (EDeref c)
  Imm v -> Just (EImm v)

-- | @buffer(slack) x;@
inputBuffer :: Int -> CellExpr -> Casm Var
inputBuffer slack e = liftInput (toBuffer slack e)

-- | Upstream @check_references_on_stack@: the cells end exactly at @[ap - 1]@, contiguously.
checkReferencesOnStack :: [RefValue] -> Bool
checkReferencesOnStack refs = go (-1) (reverse (concatMap rvCells refs))
  where
    go :: Int -> [CellExpr] -> Bool
    go _ [] = True
    go expected (EDeref (CellRef Ap off) : rest) | fromIntegral off == expected = go (expected - 1) rest
    go _ _ = False
