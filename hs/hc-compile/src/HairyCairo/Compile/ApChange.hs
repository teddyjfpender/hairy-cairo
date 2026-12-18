-- | Static @ap@ changes: each libfunc branch's declared change, and the program-wide metadata
-- upstream's linear solver derives from them (which @branch_align@s pad, and by how much, and
-- each function's total @ap@ change).
--
-- Reproduces @cairo-lang-sierra-ap-change-2.19.6/src/core_libfunc_ap_change.rs@ and
-- @compute.rs@, with @reverse_topological_ordering@ from
-- @cairo-lang-sierra-2.19.6/src/algorithm/topological_order.rs@ (cited, not copied). The
-- traversal order matters: it decides which of several merging paths is visited first.
module HairyCairo.Compile.ApChange
  ( LibApChange (..)
  , libfuncApChanges
  , Metadata (..)
  , computeMetadata
  , computeMetadataWithEntryCosts
  , apMetadata
  ) where

import Control.Monad (when)
import Data.Foldable (toList)
import qualified Data.IntMap.Strict as IntMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Sequence as Seq
import HairyCairo.Compile.Gas
import HairyCairo.Compile.Topological (reverseTopological)
import qualified HairyCairo.Sierra.Circuit as C
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

-- | Upstream @cairo_lang_sierra_ap_change::ApChange@ for the supported libfuncs.
data LibApChange
  = LUnknown
  | LKnown !Int
  | LFromMetadata
  | LFunctionCall !FunctionId
  | LEnableApTracking
  | LDisableApTracking
  | LAtLocalsFinalization !Int
  | LFinalizeLocals
  deriving stock (Eq, Show)

-- | One entry per branch (upstream @core_libfunc_ap_change@), given the invocation's pre-cost
-- token usages (which only the gas libfuncs consult).
libfuncApChanges :: Registry -> (Token -> Int) -> Libfunc -> Either String [LibApChange]
libfuncApChanges reg usage lf = case lfKind lf of
  KFeltBinOp op -> one (if op == FDiv then 1 else 0)
  KFeltBinOpConst op _ -> one (if op == FDiv then 1 else 0)
  KFeltConst _ -> one 0
  KFeltIsZero -> known [0, 0]
  KStoreTemp t -> maybe (Left "store_temp of an unsized type") one (typeSize reg t)
  KRename -> one 0
  KDrop -> one 0
  KDup -> one 0
  KJump -> one 0
  KBranchAlign -> Right [LFromMetadata]
  KEnableApTracking -> Right [LEnableApTracking]
  KDisableApTracking -> Right [LDisableApTracking]
  KRevokeApTracking -> Right [LUnknown]
  KFunctionCall f -> Right [LFunctionCall (fnId f)]
  KConstAsImmediate _ -> one 0
  KStructConstruct -> one 0
  KStructDeconstruct _ -> one 0
  KEnumInit _ _ -> one 0
  KEnumMatch _ -> known (map (const 0) (sigBranches (lfSig lf)))
  KEnumMatchV2 boxed fields -> known (enumMatchV2ApChanges boxed (length fields))
  KUintConst _ -> one 0
  KUintToFelt -> one 0
  KUintWideMul -> one 0
  KUintOverflowingAdd U128 -> known [2, 3]
  KUintOverflowingAdd _ -> known [3, 3]
  KUintOverflowingSub _ -> known [2, 3]
  KUintEq -> known [1, 1]
  KUintIsZero -> known [0, 0]
  KUintDivmod U128 -> one 7
  KUintDivmod _ -> one 5
  KUintSqrt -> one 6
  KU256Sqrt -> one 25
  KU256IsZero -> known [0, 0]
  KUintTryFromFelt _ -> known [2, 7]
  KEcTryNew -> known [6, 6]
  KEcUnwrap -> one 0
  KSyscall {} -> known [2, 2]
  KArrayMultiPop _ _ -> known [3, 3]
  KU128ByteReverse -> one 16
  KDictNew -> one 6
  KDictSquash -> Right [LUnknown]
  KDictEntryGet -> one 0
  KDictEntryFinalize -> one 0
  KEcStateInit -> one 7
  KEcStateAddMul -> one 0
  KEcStateFinalize -> known [11, 3]
  KU128GuaranteeMul -> one 2
  KU128MulGuaranteeVerify -> one 15
  KUpcast -> one 0
  KDowncast from to _ _ | isFullFelt252Range from ->
    let start = fromEnum (rangeLower to /= 0)
        finish = fromEnum (rangeUpper to /= u128Bound)
     in known [1 + start + finish, 6 + fromEnum (rangeUpper to /= 0)]
  KDowncast _ to above below ->
    let extraBelow = if rangeLower to == 0 then 0 else 1
        extraAbove = if rangeUpper to == 0 then 0 else 1
     in known $ case (above, below) of
          (False, False) -> [0, 0]
          (True, False) -> [2, 1 + extraAbove]
          (False, True) -> [1 + extraBelow, 2]
          (True, True) -> [2 + extraBelow, 3]
  KSnapshotTake -> one 0
  KUnwrapNonZero -> one 0
  KArrayNew -> one 1
  KArrayAppend _ -> one 0
  KWithdrawGas ->
    let c = costComputationSteps False usage
     in known (if c == 0 then [2, 2] else [c + 2, c + 3])
  KWithdrawGasAll -> let c = costComputationSteps True usage in known [c + 2, c + 3]
  KRedepositGas -> one (costComputationSteps False usage)
  KGetBuiltinCosts -> one 3
  KAllocLocal t -> maybe (Left "alloc_local of an unsized type") (\s -> Right [LAtLocalsFinalization s]) (typeSize reg t)
  KStoreLocal _ -> one 0
  KFinalizeLocals -> Right [LFinalizeLocals]
  KBoundedIntOp _ -> one 0
  KBoundedIntTrim v -> let k = if v == 0 then 0 else 1 in known [k, k]
  KBoundedIntDivRem lhs rhs -> case divRemAlgorithm lhs rhs of
    Just KnownSmallRhs -> one 5
    Just (KnownSmallQuotient _) -> one 6
    Just (KnownSmallLhs _) -> one 7
    Nothing -> Left "bounded_int_div_rem without an algorithm"
  KBoundedIntConstrain b -> known [1 + (if b == u128Bound then 0 else 1), 1 + (if b == 0 then 0 else 1)]
  KEnumFromBoundedInt n -> one (if n <= 2 then 0 else 1)
  KSintOverflowing _ lo hi
    | lo == negate (2 ^ (127 :: Int)) && hi == 2 ^ (127 :: Int) - 1 -> known [3, 4, 4]
    | otherwise -> known [4, 4, 4]
  KSintDiff _ -> known [2, 3]
  KBitwise -> one 0
  KPedersen -> one 0
  KHadesPermutation -> one 0
  KU256Divmod -> one 19
  KU512DivmodU256 -> one 43
  KU128sFromFelt -> known [1, 6]
  KBoolNot -> one 1
  KArrayPopFront _ -> known [1, 1]
  KArrayPopBack _ -> known [1, 1]
  KArrayGet t -> sized t (\s -> if s == 1 then [4, 3] else [5, 4])
  KArrayLen t -> sized t (\s -> [if s == 1 then 0 else 1])
  KArraySlice t -> sized t (\s -> if s == 1 then [4, 5] else [6, 6])
  KUnbox -> one 0
  KConstAsBox _ _ -> one 3
  KNull -> one 0
  KNullableFromBox -> one 0
  KMatchNullable -> known [0, 0]
  KCircuit op -> case op of
    C.Modulus -> known [1, 1]
    C.Init {} -> one 0
    C.Input -> known [2, 2]
    C.Descriptor {} -> one 6
    C.Eval {} -> known [4, 4]
    C.Output _ -> one 5
    C.VerifyFailure -> one 12
    C.VerifyU96 -> one 0
    C.CompareLimbs 1 -> one 0
    C.CompareLimbs _ -> known [1, 1]
    C.CompareAll n -> one n
  KStorageBase -> one 7
  KSintTryFromFelt range -> known [if rangeSize range == u128Bound then 2 else 3, 7]
  KSplitU32 -> one 9
  KVerifyU32 -> one 1
  KIntoBox _ -> one 1
  KLocalIntoBox -> one 2
  KCheatcode _ -> one 2
  KSpanFromTuple _ -> one 0
  KTupleFromSpan _ -> known [2, 2]
  KU256Inv -> known [46, 14]
  KBoolAnd -> one 0
  KBoolOr -> one 2
  KBoolXor -> one 1
  KStructBoxed _ -> one 0
  KArrayPopConsume _ -> known [1,1]
  KUnspentGas -> one (costComputationSteps False usage)
  KReserveGas -> known [2,3]
  KUtilizeGas -> one 0
  KDebugPrint -> one 0
  KTrace _ -> one 0
  KUnsafePanic -> known []
  KEnumBoxed fields -> known (replicate (length fields) (if length fields > 1 then 1 else 0))
  KRangeNew -> known [2,3]
  KRangePop -> known [1,1]
  KEcZero -> one 0
  KEcNeg -> one 0
  KEcIsZero -> known [0,0]
  KEcFromX -> known [11,7]
  KEcAdd -> one 9
  KBlake _ -> one 1
  KQmBinary _ -> one 1
  KQmPack -> one 6
  KQmUnpack -> one 13
  KCouponBuy _ -> one 0
  KCouponRefund _ -> one 0
  KCouponCall f -> Right [LFunctionCall (fnId f)]
  KDummyCall _ unknown -> if unknown then Right [LUnknown] else one 2
  KWideTryFromFelt _ -> known [5, 6]
  where
    sized t f = maybe (Left "unsized element type") (known . f) (typeSize reg t)
    one x = Right [LKnown x]
    known = Right . map LKnown

-- | The solved metadata the compiler consumes.
data Metadata = Metadata
  { mdVariableValues :: !(Map Int Int)
  -- ^ Extra @ap@ a @branch_align@ at that statement must add.
  , mdFunctionApChange :: !(Map FunctionId Int)
  -- ^ Functions with a statically known total @ap@ change.
  , mdGas :: !GasInfo
  -- ^ The combined pre-cost and post-cost gas information.
  }
  deriving stock (Eq, Show)

-- | Upstream @calc_metadata@ with the default configuration (linear gas and ap-change solvers):
-- pre-costs, then ap changes (which the pre-costs feed), then post-costs (which the ap changes
-- feed).
computeMetadata :: Program -> Registry -> Either String Metadata
computeMetadata = computeMetadataWithEntryCosts Map.empty

-- | Apply entry-statement constraints in the post-cost solve only.
computeMetadataWithEntryCosts :: Map Int Int -> Program -> Registry -> Either String Metadata
computeMetadataWithEntryCosts entries prog reg = do
  pre <- computePrecost prog reg
  (values, functions) <- computeApChanges prog reg (gasValue pre)
  post <- computePostcostWithEntryCosts entries prog reg (\i -> Map.findWithDefault 0 i values) pre
  pure (Metadata values functions (combineGas pre post))

-- | Upstream's explicit unmetered mode disables wallet checks. Queries
-- of unspent gas and explicit withdrawals use zero token amounts.
apMetadata :: Program -> Registry -> Either String Metadata
apMetadata prog reg = do
  (values, functions) <- computeApChanges prog reg (\_ _ -> 0)
  pure (Metadata values functions (GasInfo Map.empty Map.empty))

-- | Upstream @calc_ap_changes@ (the linear solver, the default for runnable programs).
computeApChanges :: Program -> Registry -> (Int -> Token -> Int) -> Either String (Map Int Int, Map FunctionId Int)
computeApChanges prog reg usage = do
  branches <- traverse branchesOf (zip [0 ..] (toList (progStatements prog)))
  let n = length branches
      branchArr = Map.fromList (zip [0 ..] branches)
      branchesAt i = Map.findWithDefault [] i branchArr
      entryOf f = fnEntry <$> Map.lookup f functions
      functions = Map.fromList [(fnId f, f) | f <- progFunctions prog]
      isReturn i = case Seq.lookup i (progStatements prog) of
        Just (Return _) -> True
        _ -> False
  -- Locals sizes forwards, then the known ap change to return per statement, backwards.
  let knownOrder =
        reverseTopological n $ \i ->
          concat [t : [e | LFunctionCall f <- [c], Just e <- [entryOf f]] | (c, t) <- branchesAt i]
      locals = foldl stepLocals IntMap.empty (reverse knownOrder)
      stepLocals acc i =
        let here = IntMap.findWithDefault 0 i acc
         in foldl
              ( \m (c, t) -> case c of
                  LAtLocalsFinalization x -> IntMap.insert t (here + x) m
                  LUnknown -> m
                  LFinalizeLocals -> m
                  _ -> IntMap.insert t here m
              )
              acc
              (branchesAt i)
      branchChange i = branchChangeAt (IntMap.findWithDefault 0 i locals)
      knownToReturn = foldl stepKnown Map.empty knownOrder
      stepKnown acc i =
        let go [] best = Just best
            go ((c, t) : rest) best = do
              target <- Map.lookup t acc
              change <- branchChange i c (\f -> entryOf f >>= (`Map.lookup` acc))
              go rest (max best (target + change))
         in maybe acc (\v -> Map.insert i v acc) (go (branchesAt i) 0)
      functionApChange =
        Map.fromList [(fnId f, v) | f <- progFunctions prog, Just v <- [Map.lookup (fnEntry f) knownToReturn]]
      funcChange f = Map.lookup f functionApChange
      trackedOrder =
        reverseTopological n $ \i ->
          [ t
          | (c, t) <- branchesAt i
          , case c of
              LUnknown -> False
              LFunctionCall f -> isJust (funcChange f)
              _ -> True
          ]
  -- Tracking info (base function, ap change from base), forwards.
  let initialTracking = Map.fromList [(fnEntry f, (Just (fnId f), 0)) | f <- progFunctions prog]
      tracking = foldl stepTracking initialTracking (reverse trackedOrder)
      stepTracking acc i = foldl (track i) acc (branchesAt i)
      track i acc (c, t) = case c of
        LEnableApTracking -> Map.insert t (Nothing, 0) acc
        _ -> case (Map.lookup i acc, branchChange i c funcChange) of
          (Just (base, ch), Just d) ->
            Map.insertWith (\(_, new) (b0, old) -> (b0, max old new)) t (base, ch + d) acc
          _ -> acc
  -- Effective ap change from base, backwards, recording branch_align fixes.
  let (_, values) = foldl stepEffective (Map.empty, Map.empty) trackedOrder
      stepEffective (eff, vals) i = case Map.lookup i tracking of
        Nothing -> (eff, vals)
        Just (base, baseChange)
          | isReturn i -> case base >>= funcChange of
              Just fc -> (Map.insert i fc eff, vals)
              Nothing -> (eff, vals)
          | otherwise ->
              let visit (src, paths) (c, t) = case c of
                    LEnableApTracking -> (src, paths)
                    _ -> case branchChange i c funcChange of
                      Nothing -> (Just baseChange, paths)
                      Just d -> case Map.lookup t eff of
                        Nothing -> (src, paths)
                        Just te ->
                          let calc = te - d
                           in (Just (maybe calc (min calc) src), paths <> [(t, calc)])
                  (source, paths') = foldl visit (Nothing, []) (branchesAt i)
               in case source of
                    Nothing -> (eff, vals)
                    Just s ->
                      ( Map.insert i s eff
                      , foldl (\m (t, p) -> if p /= s then Map.insert t (p - s) m else m) vals paths'
                      )
  pure (values, functionApChange)
  where
    branchesOf (i, st) = case st of
      Return _ -> Right []
      Invoke inv -> do
        lf <- maybe (Left "unknown libfunc") Right (lookupLibfunc reg (invLibfunc inv))
        changes <- libfuncApChanges reg (usage i) lf
        when (length changes /= length (invBranches inv)) (Left ("branch count mismatch at statement " <> show (i :: Int)))
        pure (zip changes (map (nextStatement i . biTarget) (invBranches inv)))
    -- Upstream @branch_ap_change@, given the locals allocated before the statement.
    branchChangeAt localsHere c funcChange = case c of
      LUnknown -> Nothing
      LDisableApTracking -> Nothing
      LKnown x -> Just x
      LFromMetadata -> Just 0
      LAtLocalsFinalization _ -> Just 0
      LEnableApTracking -> Just 0
      LFinalizeLocals -> Just localsHere
      LFunctionCall f -> (+ 2) <$> funcChange f
