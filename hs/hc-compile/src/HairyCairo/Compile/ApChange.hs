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
  ) where

import Control.Monad (when)
import Data.Foldable (toList)
import qualified Data.IntMap.Strict as IntMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust)
import qualified Data.Sequence as Seq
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
  deriving stock (Eq, Show)

-- | One entry per branch (upstream @core_libfunc_ap_change@).
libfuncApChanges :: Registry -> Libfunc -> Either String [LibApChange]
libfuncApChanges reg lf = case lfKind lf of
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
  KU128GuaranteeMul -> one 2
  KU128MulGuaranteeVerify -> one 15
  KUpcast -> one 0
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
  KArrayAppend -> one 0
  where
    one x = Right [LKnown x]
    known = Right . map LKnown

-- | The solved metadata the compiler consumes.
data Metadata = Metadata
  { mdVariableValues :: !(Map Int Int)
  -- ^ Extra @ap@ a @branch_align@ at that statement must add.
  , mdFunctionApChange :: !(Map FunctionId Int)
  -- ^ Functions with a statically known total @ap@ change.
  }
  deriving stock (Eq, Show)

-- | Upstream @calc_ap_changes@ (the linear solver, the default for runnable programs).
computeMetadata :: Program -> Registry -> Either String Metadata
computeMetadata prog reg = do
  branches <- traverse branchesOf (zip [0 ..] (toList (progStatements prog)))
  let n = length branches
      branchArr = Map.fromList (zip [0 ..] branches)
      branchesAt i = Map.findWithDefault [] i branchArr
      entryOf f = fnEntry <$> Map.lookup f functions
      functions = Map.fromList [(fnId f, f) | f <- progFunctions prog]
      isReturn i = case Seq.lookup i (progStatements prog) of
        Just (Return _) -> True
        _ -> False
  -- Known ap change to return, per statement.
  let knownOrder =
        reverseTopological n $ \i ->
          concat [t : [e | LFunctionCall f <- [c], Just e <- [entryOf f]] | (c, t) <- branchesAt i]
      knownToReturn = foldl stepKnown Map.empty knownOrder
      stepKnown acc i =
        let go [] best = Just best
            go ((c, t) : rest) best = do
              target <- Map.lookup t acc
              change <- branchChange c (\f -> entryOf f >>= (`Map.lookup` acc))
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
        _ -> case (Map.lookup i acc, branchChange c funcChange) of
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
                    _ -> case branchChange c funcChange of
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
  pure (Metadata values functionApChange)
  where
    branchesOf (i, st) = case st of
      Return _ -> Right []
      Invoke inv -> do
        lf <- maybe (Left "unknown libfunc") Right (lookupLibfunc reg (invLibfunc inv))
        changes <- libfuncApChanges reg lf
        when (length changes /= length (invBranches inv)) (Left ("branch count mismatch at statement " <> show (i :: Int)))
        pure (zip changes (map (nextStatement i . biTarget) (invBranches inv)))
    branchChange c funcChange = case c of
      LUnknown -> Nothing
      LDisableApTracking -> Nothing
      LKnown x -> Just x
      LFromMetadata -> Just 0
      LEnableApTracking -> Just 0
      LFunctionCall f -> (+ 2) <$> funcChange f

-- | Upstream @reverse_topological_ordering@ over every statement as a root, cycles allowed.
reverseTopological :: Int -> (Int -> [Int]) -> [Int]
reverseTopological n children = reverse (snd (foldl root (IntMap.empty, []) [0 .. n - 1]))
  where
    inRange i = i >= 0 && i < n
    root acc r = loop acc [r]
    loop acc [] = acc
    loop acc@(status, out) (i : stack)
      | not (inRange i) = loop acc stack
      | otherwise = case IntMap.findWithDefault NotStarted i status of
          NotStarted ->
            let status' = IntMap.insert i InProgress status
                kids = [c | c <- children i, inRange c, IntMap.findWithDefault NotStarted c status' == NotStarted]
             in loop (status', out) (reverse kids <> (i : stack))
          InProgress -> loop (IntMap.insert i Done status, i : out) stack
          Done -> loop acc stack

data Visit = NotStarted | InProgress | Done
  deriving stock (Eq)
