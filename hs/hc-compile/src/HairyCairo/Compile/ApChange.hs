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
libfuncApChanges :: (Token -> Int) -> Libfunc -> Either String [LibApChange]
libfuncApChanges usage lf = traverse change (lfAp lf)
  where
    change = \case
      ApKnown n -> Right (LKnown n)
      ApRule rule args -> case (rule, args) of
        ("@unknown", _) -> Right LUnknown
        ("@enable", _) -> Right LEnableApTracking
        ("@disable", _) -> Right LDisableApTracking
        ("@align", _) -> Right LFromMetadata
        ("@finalize", _) -> Right LFinalizeLocals
        ("@local", [VInt n]) -> Right (LAtLocalsFinalization (fromInteger n))
        ("@call", [VFun f]) -> Right (LFunctionCall f)
        ("@tokens", _) -> Right (LKnown (costComputationSteps False usage))
        -- A failed withdrawal computes one more cell, unless its cost is a constant.
        ("@withdraw", [VInt failed, VInt table]) ->
          let c = costComputationSteps (table /= 0) usage
           in Right (LKnown (if c == 0 && table == 0 then 2 else c + 2 + fromInteger failed))
        _ -> Left ("unknown ap change rule " <> rule)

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
        changes <- libfuncApChanges (usage i) lf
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
