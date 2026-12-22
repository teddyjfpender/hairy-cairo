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
libfuncCosts reg lf = traverse cost (lfPrice lf)
  where
    cost = \case
      Price counts ->
        let count k = sum [n | (k', n) <- counts, k == k']
            tokens = Map.filter (/= 0) (Map.fromList [(t, count k) | (k, t) <- names])
         in Right (BCRegular (ConstCost (count "steps") (count "hole") (count "rc") (count "rc96")) tokens)
      PriceRule rule args -> case (rule, args) of
        ("@call", [VInt overhead, VFun f]) -> BCFunction (steps (fromInteger overhead)) <$> function f
        ("@refund", [VFun f]) -> BCRefund <$> function f
        ("@align", _) -> Right BCBranchAlign
        ("@withdraw", [VInt success, VInt table]) -> Right (BCWithdraw (success /= 0) (table /= 0))
        ("@redeposit", _) -> Right BCRedeposit
        ("@unspent", _) -> Right BCUnspent
        _ -> Left ("unknown price rule " <> rule)
    function f = maybe (Left "price of an unknown function") Right (Map.lookup f (regFunctions reg))
    names =
      [ ("pedersen", TPedersen), ("poseidon", TPoseidon), ("bitwise", TBitwise), ("ecop", TEcOp)
      , ("addmod", TAddMod), ("mulmod", TMulMod), ("blake", TBlake)
      ]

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
