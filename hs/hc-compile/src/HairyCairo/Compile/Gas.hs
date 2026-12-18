-- | Gas metadata: the per-statement amounts @withdraw_gas@, @redeposit_gas@ and the
-- @branch_align@s after branching libfuncs take or burn, and each function's cost, exactly as
-- upstream's linear solver computes them.
--
-- Reproduces @cairo-lang-sierra-gas-2.19.6/src/compute_costs.rs@ (the wallet propagation,
-- excess handling and variable extraction), @objects.rs@ (@ConstCost@, @PreCost@,
-- @WithdrawGasBranchInfo@), @core_libfunc_cost_base.rs@ and @starknet_libfunc_cost_base.rs@ (the
-- per-libfunc branch costs), and @lib.rs@ (@compute_precost_info@, @compute_postcost_info@),
-- with @BuiltinCostsType::cost_computation_steps@ from
-- @cairo-lang-sierra-2.19.6/src/extensions/modules/gas.rs@ (cited, not copied). Orderings
-- follow upstream exactly: they decide which merge sees which wallet first.
--
-- The compiler also replays each signed branch charge on the function's gas
-- wallet. Underfunding and inconsistent balances at joins are rejected.
module HairyCairo.Compile.Gas
  ( Token (..)
  , precostTokens
  , tokenOffset
  , ConstCost (..)
  , constCostValue
  , GasInfo (..)
  , gasValue
  , GasWallet
  , entryWallet
  , branchWallets
  , costComputationSteps
  , computePrecost
  , computePostcost
  , computePostcostWithEntryCosts
  , combineGas
  ) where

import Control.Monad (foldM, forM_, when)
import Data.Int (Int32)
import qualified Data.IntSet as IntSet
import Data.Foldable (toList)

import qualified Data.IntMap.Strict as IntMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Sequence as Seq
import HairyCairo.Compile.Topological (reverseTopological, reverseTopologicalChecked)
import qualified HairyCairo.Sierra.Circuit as C
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry

-- | Upstream @CostTokenType@: 'TConst' (the post-cost) and the pre-cost builtin tokens.
data Token = TPedersen | TPoseidon | TBitwise | TEcOp | TAddMod | TMulMod | TBlake | TConst
  deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | Upstream @CostTokenType::iter_precost@, in its order.
precostTokens :: [Token]
precostTokens = [TPedersen, TPoseidon, TBitwise, TEcOp, TAddMod, TMulMod, TBlake]

-- | Upstream @offset_in_builtin_costs@.
tokenOffset :: Token -> Int
tokenOffset = \case
  TPedersen -> 0
  TBitwise -> 1
  TEcOp -> 2
  TPoseidon -> 3
  TAddMod -> 4
  TMulMod -> 5
  TBlake -> 6
  TConst -> error "offset_in_builtin_costs of the const token"

-- | Upstream @ConstCost@.
data ConstCost = ConstCost
  { ccSteps :: !Int
  , ccHoles :: !Int
  , ccRangeChecks :: !Int
  , ccRangeChecks96 :: !Int
  }
  deriving stock (Eq, Show)

instance Semigroup ConstCost where
  ConstCost a b c d <> ConstCost a' b' c' d' = ConstCost (a + a') (b + b') (c + c') (d + d')

instance Monoid ConstCost where
  mempty = ConstCost 0 0 0 0

-- | Upstream @ConstCost::cost@.
constCostValue :: ConstCost -> Int
constCostValue (ConstCost s h r r96) = s * 100 + h * 10 + r * 70 + r96 * 56

steps :: Int -> ConstCost
steps n = ConstCost n 0 0 0

rcs :: Int -> Int -> ConstCost
rcs s r = ConstCost s 0 r 0

-- | Upstream @BranchCost@, with a separate constructor for negative function costs.
data BranchCost
  = BCRegular !ConstCost !(Map Token Int)
  | BCFunction !ConstCost !Function
  | BCRefund !Function
  -- ^ The solver uses the entry statement, the wallet uses the function ID.
  | BCBranchAlign
  | BCWithdraw !Bool !Bool
  -- ^ Success, with a builtin cost table.
  | BCRedeposit
  | BCUnspent
  deriving stock (Eq, Show)

regular :: ConstCost -> BranchCost
regular c = BCRegular c Map.empty

builtin :: Token -> Int -> ConstCost -> BranchCost
builtin t n c = BCRegular c (Map.singleton t n)

-- | Upstream @BuiltinCostsType::cost_computation_steps@.
costComputationSteps :: Bool -> (Token -> Int) -> Int
costComputationSteps tableAvailable usage =
  let calc = sum [case usage t of 0 -> 0; 1 -> 2; _ -> 3 | t <- precostTokens]
   in if calc > 0 && not tableAvailable then calc + 4 else calc

-- | Upstream @WithdrawGasBranchInfo::const_cost@.
withdrawConstCost :: Bool -> Bool -> (Token -> Int) -> ConstCost
withdrawConstCost success withTable usage =
  let computation = costComputationSteps withTable usage
      extra
        | success = 0
        | withTable || computation > 0 = 2
        | otherwise = 1
   in ConstCost (3 + computation + extra) 0 1 0

-- | The branch costs of a libfunc (upstream @core_libfunc_cost@).
libfuncCosts :: Registry -> Libfunc -> Either String [BranchCost]
libfuncCosts reg lf = case lfKind lf of
  KFeltBinOp op -> pure [regular (steps (if op == FDiv then 5 else 0))]
  KFeltBinOpConst op _ -> pure [regular (steps (if op == FDiv then 5 else 0))]
  KFeltConst _ -> zero
  KFeltIsZero -> pure [regular (steps 1), regular (steps 1)]
  KStoreTemp t -> (\s -> [regular (steps s)]) <$> size t
  KRename -> zero
  KDrop -> zero
  KDup -> zero
  KJump -> pure [regular (steps 1)]
  KBranchAlign -> pure [BCBranchAlign]
  KEnableApTracking -> zero
  KDisableApTracking -> zero
  KRevokeApTracking -> zero
  KFunctionCall f -> pure [BCFunction (steps 2) f]
  KConstAsImmediate _ -> zero
  KStructConstruct -> zero
  KStructDeconstruct _ -> zero
  KEnumInit _ _ -> zero
  KEnumMatchV2 boxed fields -> pure $ case length fields of
    0 -> []
    1 -> [regular mempty]
    2 -> replicate 2 (regular (steps (if boxed then 2 else 1)))
    n -> [regular (steps (cells + 1 + fromEnum (i /= 0))) |
          (i,cells) <- zip [0 :: Int ..] (enumMatchV2ApChanges boxed n)]
  KEnumMatch _ -> pure $ case length (sigBranches (lfSig lf)) of
    0 -> []
    1 -> [regular mempty]
    2 -> [regular (steps 1), regular (steps 1)]
    n -> regular (steps 1) : replicate (n - 1) (regular (steps 2))
  KUintConst _ -> zero
  KUintToFelt -> zero
  KUintWideMul -> zero
  KUintOverflowingAdd U128 -> pure [regular (rcs 3 1), regular (rcs 5 1)]
  KUintOverflowingAdd _ -> pure [regular (rcs 4 1), regular (rcs 5 1)]
  KUintOverflowingSub U128 -> pure [regular (rcs 3 1), regular (rcs 5 1)]
  KUintOverflowingSub _ -> pure [regular (rcs 3 1), regular (rcs 5 1)]
  KUintEq -> pure [regular (steps 2), regular (steps 3)]
  KUintIsZero -> pure [regular (steps 1), regular (steps 1)]
  KUintDivmod U128 -> pure [regular (rcs 11 4)]
  KUintDivmod _ -> pure [regular (rcs 7 3)]
  KUintSqrt -> pure [regular (rcs 9 4)]
  KU256Sqrt -> pure [regular (rcs 30 7)]
  KU256IsZero -> pure [regular (steps 2), regular (steps 2)]
  KUintTryFromFelt _ -> pure [regular (rcs 4 2), regular (rcs 10 3)]
  KEcTryNew -> pure [regular (steps 7), regular (steps 7)]
  KEcUnwrap -> zero
  -- Upstream @syscall_cost@: @SYSTEM_CALL_STEPS + 5 + arg_size@ on both branches.
  KSyscall _ _ _ argSize -> let c = regular (steps (100 + 5 + argSize)) in pure [c, c]
  KArrayMultiPop _ _ -> pure [regular (rcs 4 1), regular (rcs 5 1)]
  KU128ByteReverse -> pure [builtin TBitwise 4 (steps 24)]
  -- Upstream @core_libfunc_cost_base@ with @SEGMENT_ARENA_ALLOCATION_COST@ (8 steps),
  -- @DICT_SQUASH_FIXED_COST@ (57 steps, 3 range checks) and @DICT_SQUASH_UNIQUE_KEY_COST@ (46
  -- steps, 6 range checks).
  KDictNew -> pure [regular (steps (9 + 8))]
  KDictSquash -> pure [regular (rcs 57 3)]
  KDictEntryGet -> pure [regular (rcs (1 + 46) 6)]
  KDictEntryFinalize -> pure [regular (steps 1)]
  KEcStateInit -> pure [regular (steps 7)]
  KEcStateAddMul -> pure [builtin TEcOp 1 (steps 5)]
  KEcStateFinalize -> pure [regular (steps 12), regular (steps 6)]
  KU128GuaranteeMul -> pure [regular (steps 1)]
  KU128MulGuaranteeVerify -> pure [regular (rcs 23 9)]
  KUpcast -> zero
  KDowncast from to _ _ | isFullFelt252Range from ->
    let start = fromEnum (rangeLower to /= 0)
        finish = fromEnum (rangeUpper to /= u128Bound)
     in pure [regular (rcs (3 + start + finish) 2), regular (rcs (9 + fromEnum (rangeUpper to /= 0)) 3)]
  KDowncast _ to above below ->
    let extraBelow = if rangeLower to == 0 then 0 else 1
        extraAbove = if rangeUpper to == 0 then 0 else 1
     in pure $ case (above, below) of
          (False, False) -> [regular mempty, regular mempty]
          (True, False) -> [regular (rcs 3 1), regular (rcs (3 + extraAbove) 1)]
          (False, True) -> [regular (rcs (2 + extraBelow) 1), regular (rcs 4 1)]
          (True, True) -> [regular (rcs (4 + extraBelow) 2), regular (rcs 5 1)]
  KSnapshotTake -> zero
  KUnwrapNonZero -> zero
  KArrayNew -> pure [regular (steps 1)]
  KArrayAppend t -> (\s -> [regular (steps s)]) <$> size t
  KWithdrawGas -> pure [BCWithdraw True False, BCWithdraw False False]
  KWithdrawGasAll -> pure [BCWithdraw True True, BCWithdraw False True]
  KRedepositGas -> pure [BCRedeposit]
  KGetBuiltinCosts -> pure [regular (steps 3)]
  KAllocLocal t -> (\s -> [regular (ConstCost 0 s 0 0)]) <$> size t
  KStoreLocal t -> (\s -> [regular (ConstCost s (negate s) 0 0)]) <$> size t
  KFinalizeLocals -> pure [regular (steps 1)]
  KBoundedIntOp _ -> zero
  KBoundedIntTrim v -> let c = regular (steps (if v == 0 then 1 else 2)) in pure [c, c]
  KBoundedIntDivRem lhs rhs -> case divRemAlgorithm lhs rhs of
    Just KnownSmallRhs -> pure [regular (rcs 7 3)]
    Just (KnownSmallQuotient _) -> pure [regular (rcs 9 4)]
    Just (KnownSmallLhs _) -> pure [regular (rcs 11 4)]
    Nothing -> Left "bounded_int_div_rem without an algorithm"
  KBoundedIntConstrain b ->
    pure
      [ regular (rcs (2 + if b == u128Bound then 0 else 1) 1)
      , regular (rcs (3 + if b == 0 then 0 else 1) 1)
      ]
  KEnumFromBoundedInt n -> pure [regular (steps (if n <= 2 then 0 else 1))]
  KSintOverflowing _ lo hi
    | lo == negate (2 ^ (127 :: Int)) && hi == 2 ^ (127 :: Int) - 1 -> pure [regular (rcs 4 1), regular (rcs 6 1), regular (rcs 6 1)]
    | otherwise -> pure [regular (rcs 6 2), regular (rcs 6 1), regular (rcs 6 1)]
  KSintDiff _ -> pure [regular (rcs 3 1), regular (rcs 5 1)]
  KBitwise -> pure [builtin TBitwise 1 (steps 2)]
  KPedersen -> pure [builtin TPedersen 1 (steps 2)]
  KHadesPermutation -> pure [builtin TPoseidon 1 (steps 3)]
  KU256Divmod -> pure [regular (rcs 26 6)]
  KU512DivmodU256 -> pure [regular (rcs 47 12)]
  KU128sFromFelt -> pure [regular (rcs 2 1), regular (rcs 11 3)]
  KBoolNot -> pure [regular (steps 1)]
  KArrayPopFront _ -> pure [regular (steps 2), regular (steps 3)]
  KArrayPopBack _ -> pure [regular (steps 2), regular (steps 3)]
  KArrayGet t -> (\s -> let c = regular (rcs (if s == 1 then 5 else 6) 1) in [c, c]) <$> size t
  KArrayLen t -> (\s -> [regular (steps (if s == 1 then 0 else 1))]) <$> size t
  KArraySlice t -> (\s -> if s == 1 then [regular (rcs 5 1), regular (rcs 7 1)] else [regular (rcs 7 1), regular (rcs 8 1)]) <$> size t
  KUnbox -> zero
  KConstAsBox _ _ -> pure [regular (steps 3)]
  KNull -> zero
  KNullableFromBox -> zero
  KMatchNullable -> pure [regular (steps 1), regular (steps 1)]
  KCircuit op -> case op of
    C.Modulus -> pure (map (regular . steps) [6, 7])
    C.Init _ n -> pure [regular (ConstCost 0 0 0 n)]
    C.Input -> pure (replicate 2 (regular (steps 7)))
    C.Descriptor {} -> pure [regular (steps 6)]
    C.Eval _ adds muls ->
      let used = Map.fromList [(TAddMod, adds), (TMulMod, muls)]
          fee = steps (if adds == 0 then 15 else 22)
       in pure (replicate 2 (BCRegular fee used))
    C.Output _ -> pure [regular (steps 5)]
    C.VerifyFailure -> pure [regular (ConstCost 32 0 0 6)]
    C.VerifyU96 -> pure [regular (ConstCost 1 0 0 1)]
    C.CompareLimbs 1 -> zero
    C.CompareLimbs _ -> pure (replicate 2 (regular (steps 2)))
    C.CompareAll n -> pure [regular (ConstCost (2 * n + 1) 0 0 1)]
  KStorageBase -> pure [regular (rcs 10 3)]
  KSintTryFromFelt range -> pure [regular (if rangeSize range == u128Bound then rcs 3 1 else rcs 5 2), regular (rcs 10 3)]
  KSplitU32 -> pure [regular (steps 7)]
  KVerifyU32 -> pure [regular (rcs 3 2)]
  KIntoBox t -> (\s -> [regular (steps (max 1 s))]) <$> size t
  KLocalIntoBox -> pure [regular (steps 2)]
  KCheatcode _ -> pure [regular (steps 1)]
  KSpanFromTuple _ -> zero
  KTupleFromSpan _ -> pure [regular (steps 3), regular (steps 3)]
  KU256Inv -> pure [regular (rcs 40 9), regular (rcs 25 7)]
  KBoolAnd -> zero
  KBoolOr -> pure [regular (steps 2)]
  KBoolXor -> pure [regular (steps 1)]
  KStructBoxed _ -> zero
  KArrayPopConsume _ -> pure [regular (steps 2), regular (steps 3)]
  KUnspentGas -> pure [BCUnspent]
  KReserveGas -> pure [regular (rcs 3 1), regular (rcs 5 1)]
  KUtilizeGas -> zero
  KDebugPrint -> pure [regular (steps 1)]
  KTrace _ -> pure [regular (steps 1)]
  KUnsafePanic -> pure []
  KEnumBoxed fields -> pure $ case length fields of
    0 -> []
    1 -> [regular mempty]
    2 -> replicate 2 (regular (steps 2))
    n -> regular (steps 2) : replicate (n - 1) (regular (steps 3))
  KRangeNew -> pure [regular (rcs 3 1),regular (rcs 5 1)]
  KRangePop -> pure (replicate 2 (regular (steps 2)))
  KEcZero -> zero
  KEcNeg -> zero
  KEcIsZero -> pure (replicate 2 (regular (steps 1)))
  KEcFromX -> pure [regular (rcs 14 3), regular (steps 9)]
  KEcAdd -> pure [regular (steps 10)]
  KBlake _ -> pure [builtin TBlake 1 (steps 0)]
  KQmBinary _ -> pure [regular (steps 1)]
  KQmPack -> pure [regular (steps 6)]
  KQmUnpack -> pure [regular (rcs 15 5)]
  KCouponBuy f -> pure [BCFunction (steps 0) f]
  KCouponRefund f -> pure [BCRefund f]
  KCouponCall _ -> pure [regular (steps 2)]
  KDummyCall _ _ -> pure [regular (steps 2)]
  KWideTryFromFelt _ -> pure [regular (rcs 7 3), regular (rcs 9 3)]
  where
    zero = pure [regular mempty]
    size t = maybe (Left "cost of an unsized type") Right (typeSize reg t)

-- Cost values -----------------------------------------------------------------------------------

-- | The two cost domains upstream instantiates @compute_costs@ with.
class CostValue c where
  addC :: c -> c -> c
  subC :: c -> c -> c
  minC :: c -> c -> c
  maxC :: c -> c -> c
  rectify :: c -> c
  zeroC :: c

-- | Upstream @i32@ (the post-cost, in the @Const@ token).
newtype Post = Post Int
  deriving stock (Eq, Show)

instance CostValue Post where
  addC (Post a) (Post b) = Post (a + b)
  subC (Post a) (Post b) = Post (a - b)
  minC (Post a) (Post b) = Post (min a b)
  maxC (Post a) (Post b) = Post (max a b)
  rectify (Post a) = Post (max a 0)
  zeroC = Post 0

-- | Upstream @PreCost@: a token map whose arithmetic drops zero entries, whose minimum keeps only
-- the tokens both sides have, and whose maximum keeps every token either side has.
newtype Pre = Pre (Map Token Int)
  deriving stock (Eq, Show)

instance CostValue Pre where
  addC (Pre a) (Pre b) = Pre (merge (+) a b)
  subC (Pre a) (Pre b) = Pre (merge (-) a b)
  minC (Pre a) (Pre b) = Pre (Map.intersectionWith min a b)
  maxC (Pre a) (Pre b) = Pre (Map.unionWith max a b)
  rectify (Pre a) = Pre (Map.filter (> 0) a)
  zeroC = Pre Map.empty

-- | Upstream @merge_collection@ on a @SmallOrderedMap@ (zero results are removed, zero inputs
-- never inserted).
merge :: (Int -> Int -> Int) -> Map Token Int -> Map Token Int -> Map Token Int
merge f = Map.foldlWithKey' step
  where
    step acc k v = case Map.lookup k acc of
      Just old -> let n = f old v in if n == 0 then Map.delete k acc else Map.insert k n acc
      Nothing -> if v /= 0 then Map.insert k (f 0 v) acc else acc

-- | What differs between the pre-cost and the post-cost runs (upstream
-- @SpecificCostContextTrait@).
data Context c = Context
  { cxFullCost :: c -> [(Token, Int)]
  , cxWithdrawal :: Int -> (Bool, Bool) -> c -> c -> c
  -- ^ Statement, withdraw info, wallet value, future wallet value.
  , cxRequirement :: (Int -> c) -> Int -> Int -> BranchCost -> c
  -- ^ Wallet lookup, statement, branch target, branch cost.
  }

preContext :: Context Pre
preContext = Context full withdrawal requirement
  where
    full (Pre m) = [(t, Map.findWithDefault 0 t m) | t <- precostTokens]
    withdrawal _ _ wallet future = subC future wallet
    requirement walletAt _ target = \case
      BCWithdraw True _ -> zeroC
      bc ->
        let cost = case bc of
              BCRegular _ pre -> Pre pre
              BCFunction _ f -> walletAt (fnEntry f)
              BCRefund f -> subC zeroC (walletAt (fnEntry f))
              _ -> zeroC
         in addC cost (walletAt target)

postContext :: (Int -> Int) -> Map (Int, Token) Int -> Context Post
postContext apVar pre = Context full withdrawal requirement
  where
    usage idx t = Map.findWithDefault 0 (idx, t) pre
    full (Post v) = [(TConst, v)]
    withdrawCost idx success table = Post (constCostValue (withdrawConstCost success table (usage idx)))
    withdrawal idx (success, table) wallet future = subC (addC future (withdrawCost idx success table)) wallet
    requirement walletAt idx target = \case
      BCWithdraw True table -> withdrawCost idx True table
      bc ->
        let cost = case bc of
              BCRegular c _ -> Post (constCostValue c)
              BCBranchAlign ->
                let ap = apVar idx
                 in Post (if ap == 0 then 0 else constCostValue (ConstCost 1 ap 0 0))
              BCFunction c f -> addC (walletAt (fnEntry f)) (Post (constCostValue c))
              BCRefund f -> subC zeroC (walletAt (fnEntry f))
              BCWithdraw False table -> withdrawCost idx False table
              BCUnspent -> Post (constCostValue (steps (costComputationSteps False (usage idx))))
              BCRedeposit -> Post (constCostValue (steps (costComputationSteps False (usage idx))))
         in addC cost (walletAt target)

-- | Upstream @GasInfo@: per-statement variables and per-function costs.
data GasInfo = GasInfo
  { giVariables :: !(Map (Int, Token) Int)
  , giFunctionCosts :: !(Map FunctionId (Map Token Int))
  }
  deriving stock (Eq, Show)

-- | A statement's variable, as the compiler reads it (absent means zero).
gasValue :: GasInfo -> Int -> Token -> Int
gasValue gi idx t = Map.findWithDefault 0 (idx, t) (giVariables gi)

-- | Available gas immediately before an invocation. Keep sparse balances
-- canonical so that an explicitly zero token equals an absent token.
newtype GasWallet = GasWallet (Map Token Integer)
  deriving stock (Eq, Show)

-- | Start a fresh function with its solved token budget.
entryWallet :: GasInfo -> FunctionId -> Either String GasWallet
entryWallet gas fid = case Map.lookup fid (giFunctionCosts gas) of
  Just costs -> Right (GasWallet (Map.map toInteger (Map.filter (/= 0) costs)))
  Nothing -> Left ("missing gas wallet for function " <> show fid)

-- | Replay signed branch charges from the solved metadata. This mirrors
-- @BranchCost::precost@ and @postcost@, independently of the solver's
-- requirement propagation. A withdrawal credits only its success arm.
branchWallets :: Registry -> GasInfo -> Int -> Int -> Libfunc -> GasWallet -> Either String [GasWallet]
branchWallets reg gas idx ap lf (GasWallet before) = do
  costs <- libfuncCosts reg lf
  traverse update (zip [0 :: Int ..] costs)
  where
    usage = gasValue gas idx
    vars = Map.fromList [(t,toInteger n) | t <- TConst : precostTokens, let n = usage t, n /= 0]
    plus = Map.unionWith (+)
    minus a b = plus a (Map.map negate b)
    constant c = Map.singleton TConst (toInteger (constCostValue c))
    callee f = do
      GasWallet cost <- entryWallet gas (fnId f)
      pure cost
    computation = constant (steps (costComputationSteps False usage))
    charge = \case
      BCRegular cost pre -> pure (plus (constant cost) (Map.map toInteger pre))
      BCFunction overhead f -> plus (constant overhead) <$> callee f
      BCRefund f -> minus vars <$> callee f
      BCBranchAlign -> pure (if ap == 0 then vars else plus vars (constant (ConstCost 1 ap 0 0)))
      BCWithdraw success table ->
        let cost = constant (withdrawConstCost success table usage)
        in pure (if success then minus cost vars else cost)
      BCRedeposit -> pure (plus vars computation)
      BCUnspent -> pure computation
    update (branch,cost) = do
      requested <- charge cost
      let after = Map.filter (/= 0) (minus before requested)
      case Map.lookupMin (Map.filter (< 0) after) of
        Nothing -> pure (GasWallet after)
        Just (token,balance) ->
          Left ("insufficient gas on branch " <> show branch <> " (" <> show token
             <> " deficit " <> show (negate balance) <> ")")

-- | Upstream @GasInfo::combine@.
combineGas :: GasInfo -> GasInfo -> GasInfo
combineGas a b =
  GasInfo
    (Map.unionWith (+) (giVariables a) (giVariables b))
    (Map.unionWith (Map.unionWith (+)) (giFunctionCosts a) (giFunctionCosts b))

-- | Upstream @compute_precost_info@.
computePrecost :: Program -> Registry -> Either String GasInfo
computePrecost prog reg = computeCosts prog reg preContext (\(Pre m) -> Map.filter (/= 0) m) Map.empty

-- | Upstream @compute_postcost_info@ for the @i32@ (@Const@) cost.
computePostcost :: Program -> Registry -> (Int -> Int) -> GasInfo -> Either String GasInfo
computePostcost = computePostcostWithEntryCosts Map.empty

-- | Prescribe the Const cost at selected function entry statements.
-- The token pre-costs and AP solve are independent of this constraint.
computePostcostWithEntryCosts :: Map Int Int -> Program -> Registry -> (Int -> Int) -> GasInfo -> Either String GasInfo
computePostcostWithEntryCosts entries prog reg apVar pre = do
  let starts = IntSet.fromList (map fnEntry (progFunctions prog))
      invalid (i,v) = not (IntSet.member i starts) || v < 0 || v > fromIntegral (maxBound :: Int32)
  when (any invalid (Map.toList entries)) (Left "invalid entry cost or statement")
  computeCosts prog reg (postContext apVar (giVariables pre))
    (\(Post v) -> if v == 0 then Map.empty else Map.singleton TConst v) (Map.map Post entries)

-- | Upstream @compute_costs@.
computeCosts :: (CostValue c, Eq c) => Program -> Registry -> Context c -> (c -> Map Token Int) -> Map Int c -> Either String GasInfo
computeCosts prog reg ctx toMap enforced = do
  costs <- traverse statementCosts (zip [0 ..] stmts)
  let costArr = IntMap.fromList (zip [0 ..] costs)
      costsAt i = IntMap.findWithDefault [] i costArr
      branchesAt i = case Seq.lookup i (progStatements prog) of
        Just (Invoke inv) -> map (nextStatement i . biTarget) (invBranches inv)
        _ -> []
      isReturn i = case Seq.lookup i (progStatements prog) of
        Just (Return _) -> True
        _ -> False
      -- Upstream @get_branch_requirements_dependencies@.
      deps i =
        dedup
          [ d
          | (t, bc) <- zip (branchesAt i) (costsAt i)
          , d <- case bc of
              BCFunction _ f -> [fnEntry f, t]
              BCRefund f -> [fnEntry f, t]
              BCWithdraw True _ -> []
              _ -> [t]
          ]
  walletOrder <- case reverseTopologicalChecked n deps of
    Left idx -> Left ("unexpected cycle in gas dependencies at statement " <> show idx)
    Right order -> Right order
  let requirements wallets i rect =
        [ (if rect then rectify else id) (cxRequirement ctx (walletAt wallets) i t bc)
        | (t, bc) <- zip (branchesAt i) (costsAt i)
        ]
      -- Callers see the prescribed price throughout both solves. Keep
      -- the body's own cost available separately to determine its excess.
      rawWallet wallets i = IntMap.findWithDefault zeroC i wallets
      walletAt wallets i = Map.findWithDefault (rawWallet wallets i) i enforced
      -- Upstream @no_cache_compute_wallet_at@ with @WalletInfo::merge@.
      computeWallet targets wallets i
        | isReturn i = zeroC
        | otherwise =
            let bcs = costsAt i
                maxed = case requirements wallets i True of
                  [] -> zeroC
                  (r : rs) -> foldl maxC r rs
                alignOrRedeposit = length bcs > 1 || bcs == [BCRedeposit]
             in case (alignOrRedeposit, targets >>= IntMap.lookup i) of
                  (True, Just tv) -> maxC maxed tv
                  _ -> maxed
      -- The second pass starts from the first pass's wallets (upstream resizes, never resets).
      prepare targets start = foldl (\w i -> IntMap.insert i (computeWallet targets w i) w) start walletOrder
      wallets0 = prepare Nothing IntMap.empty
      targetOrder = reverse (reverseTopological n branchesAt)
      -- Upstream @handle_excess_at@ (note its early return on a finalised target).
      handleExcess (inherited, finalized) i =
        let finalized' = IntMap.insert i True finalized
            wallet = rawWallet wallets0 i
            excess = case Map.lookup i enforced of
              Nothing -> inherited
              Just target -> IntMap.insert i (rectify (subC target wallet)) inherited
            current = IntMap.findWithDefault zeroC i excess
            go ex [] = ex
            go ex ((t, bc, req) : rest)
              | IntMap.findWithDefault False t finalized' = ex
              | otherwise =
                  let future = walletAt wallets0 t
                      actual
                        | length (costsAt i) > 1 = case bc of
                            BCWithdraw True table -> rectify (subC current (cxWithdrawal ctx i (True, table) wallet future))
                            _ -> addC current (rectify (subC wallet req))
                        | BCRefund _ <- bc = addC current (rectify (subC wallet req))
                        | bc == BCRedeposit = zeroC
                        | otherwise = current
                      ex' = IntMap.insert t (maybe actual (`minC` actual) (IntMap.lookup t ex)) ex
                   in go ex' rest
         in if isReturn i
              then (excess, finalized')
              else (go excess (zip3 (branchesAt i) (costsAt i) (requirements wallets0 i False)), finalized')
      (excessFinal, _) = foldl handleExcess (IntMap.empty, IntMap.empty) targetOrder
      targetValues = IntMap.fromList [(i, addC (rawWallet wallets0 i) (IntMap.findWithDefault zeroC i excessFinal)) | i <- [0 .. n - 1]]
      walletsFinal = prepare (Just targetValues) wallets0
  -- A straight-line body, for example, may have no way to absorb
  -- additional gas. Verify the solved costs before exposing metadata.
  forM_ (Map.toAscList enforced) $ \(i,target) ->
    when (IntMap.lookup i walletsFinal /= Just target)
      (Left ("cannot enforce cost at statement " <> show i))
  variables <- foldM (analyze costsAt branchesAt walletsFinal) Map.empty [0 .. n - 1]
  let functionCosts = Map.fromList [(fnId f, toMap (walletAt walletsFinal (fnEntry f))) | f <- progFunctions prog]
  pure (GasInfo variables functionCosts)
  where
    stmts = toList (progStatements prog)
    n = length stmts
    statementCosts (i, st) = case st of
      Return _ -> Right []
      Invoke inv -> do
        lf <- maybe (Left ("unknown libfunc at statement " <> show (i :: Int))) Right (lookupLibfunc reg (invLibfunc inv))
        cs <- libfuncCosts reg lf
        when (length cs /= length (invBranches inv)) (Left ("gas branch count mismatch at statement " <> show i))
        pure cs
    insertNew k v m
      | Map.member k m = Left ("gas variable set twice at statement " <> show (fst k))
      | otherwise = Right (Map.insert k v m)
    -- Upstream @analyze_gas_statements@.
    analyze costsAt branchesAt wallets vars i = case Seq.lookup i (progStatements prog) of
      Just (Invoke _) -> do
        let walletAt j = IntMap.findWithDefault zeroC j wallets
            wallet = walletAt i
            bcs = costsAt i
        foldM
          ( \m (t, bc) -> do
              let req = cxRequirement ctx walletAt i t bc
              case bc of
                BCWithdraw True table -> do
                  let w = cxWithdrawal ctx i (True, table) wallet (walletAt t)
                  foldM
                    (\m' (tok, amount) -> insertNew (i, tok) (max amount 0) m' >>= insertNew (t, tok) (max (negate amount) 0))
                    m
                    (cxFullCost ctx w)
                BCUnspent -> foldM (\m' (tok, amount) -> insertNew (i, tok) amount m') m (cxFullCost ctx wallet)
                BCRefund _ -> foldM (\m' (tok, amount) -> insertNew (i, tok) amount m') m (cxFullCost ctx (subC wallet req))
                BCRedeposit -> foldM (\m' (tok, amount) -> insertNew (i, tok) amount m') m (cxFullCost ctx (subC wallet req))
                _
                  | length bcs > 1 -> foldM (\m' (tok, amount) -> insertNew (t, tok) amount m') m (cxFullCost ctx (subC wallet req))
                  | otherwise -> pure m
          )
          vars
          (zip (branchesAt i) bcs)
      _ -> pure vars

dedup :: [Int] -> [Int]
dedup = go []
  where
    go seen [] = reverse seen
    go seen (x : xs) = if x `elem` seen then go seen xs else go (x : seen) xs
