-- | Replay the final linear blocks before numbering Sierra statements.
-- An SSA name may survive a consuming operation (dup, snapshot_take,
-- store_temp, ...). Its old binding must be consumed before the new
-- binding is introduced. Every arm gets its own copy of the live set.
module HairyCairo.Front.Lower.Lint (lintLowered) where

import Control.Monad (foldM, forM_, unless, when, zipWithM_)
import Data.List (elemIndex, find, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic (FrontError (..))
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Sierra (signatureInfo)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Registry qualified as R

type Checked a = Either FrontError a
type Layouts = Map Ty S.TypeId
type Signatures = Map Op R.Signature

-- The second set records earlier definitions for diagnostics only. Two
-- predecessors need the same live bindings, not the same dead temporaries.
data Flow = Flow !(Set LVar) !(Set LVar)

problem :: LFunction -> BlockId -> [LVar] -> Text -> Text -> Checked a
problem fn (BlockId bid) vars rule message =
  let infos = lfnVars fn
      local = case Map.lookup (BlockId bid) (lfnBlocks fn) of
        Nothing -> []
        Just (LBlock ss end) -> concat [args <> outs | Invoke _ args outs <- ss] <> case end of
          EndReturn vs -> vs
          EndGoto _ pairs -> map snd pairs
          EndMatch _ xs _ -> xs
      positions = [lvarSpan info | v <- vars <> local, Just info <- [Map.lookup v infos]]
                  <> map lvarSpan (Map.elems infos)
      at = fromMaybe unknownSpan (find (/= unknownSpan) positions)
      label = nameText (lfnName fn) <> " block " <> decimal bid <> ": "
  in Left (FrontError ("INV-LOW-" <> rule) at (label <> message))

typeOf :: LFunction -> BlockId -> LVar -> Checked Ty
typeOf fn bid v = case Map.lookup v (lfnVars fn) of
  Just info -> pure (lvarTy info)
  Nothing -> problem fn bid [v] "1" ("missing type for " <> decimal v)

-- A join in the final form receives no implicit remapping. Linearisation
-- must have materialised all moves as typed operations on its incoming
-- edges. Leaving even one remap here would silently lose it in Sierra.
structure :: Program -> Set QualName -> LFunction -> Checked (Set Ty)
structure source available fn = do
  let entry = lfnEntry fn
      blocks = lfnBlocks fn
      order = blockOrder fn
      rank = Map.fromList (zip order [0 :: Int ..])
      unique vs = length vs == Set.size (Set.fromList vs)
      issue bid = problem fn bid []
      operation bid op@(Op name gs) args rows = do
        unless (name == "enum_match_v2" || Set.member (T.unpack name) R.supportedGenericLibfuncs)
          (issue bid "2" ("unknown operation " <> name))
        forM_ [q | UserFn q <- gs] $ \q ->
          unless (Set.member q available) (issue bid "2" ("missing call target " <> nameText q))
        permission source fn bid op args rows
      edge bid dest = do
        unless (Map.member dest blocks) (issue bid "7" ("missing successor " <> decimal dest))
        unless (Map.lookup bid rank < Map.lookup dest rank) (issue bid "7" "cyclic control flow")
      preflight used (bid,next) = do
        LBlock ss end <- maybe (issue bid "7" "missing block") pure (Map.lookup bid blocks)
        forM_ ss $ \(Invoke op args outs) -> operation bid op args [outs]
        extras <- case end of
          EndReturn vs -> pure vs
          EndGoto to pairs -> do
            edge bid to
            unless (null pairs) (issue bid "8" "unmaterialised join remap")
            pure []
          EndMatch op args arms -> do
            operation bid op args [outs | MatchArmL _ outs <- arms]
            forM_ arms $ \(MatchArmL to _) -> edge bid to
            case arms of
              MatchArmL to _:_ | next /= Just to -> issue bid "7" "invalid match fallthrough"
              _ -> pure ()
            pure (args <> concat [outs | MatchArmL _ outs <- arms])
        let values = extras <> concat [ins <> outs | Invoke _ ins outs <- ss]
        ts <- traverse (typeOf fn bid) values
        pure (used <> Set.fromList ts)
  unless (Map.member entry blocks) (issue entry "7" "missing entry")
  unless (unique (lfnParams fn)) (issue entry "1" "duplicate parameter binding")
  case Set.lookupMin (Map.keysSet blocks Set.\\ Map.keysSet rank) of
    Just bid -> issue bid "7" "unreachable block"
    Nothing -> pure ()
  params <- traverse (typeOf fn entry) (lfnParams fn)
  foldM preflight (Set.fromList (params <> lfnReturns fn)) (zip order (map Just (drop 1 order) <> [Nothing]))

-- Compare the lowered ABI to Core, including the first-write order of
-- returned reference parameters. Specialisation and panic helpers have
-- their own generated signatures, checked at every use and return.
abi :: Map QualName FnDecl -> LFunction -> Checked ()
abi declarations fn = case Map.lookup (lfnName fn) declarations of
  Nothing -> pure ()
  Just source -> do
    let implicit = fnImplicits source
        params = fnParams source
        rank p = fromMaybe maxBound (elemIndex (paramVar p) (fnRefOrder source))
        refs = map paramTy (sortOn rank (filter paramRef params))
        res = fnReturn source
        regular = refs <> [res | res /= unit || not (fnNoPanic source)]
        outputs
          | fnNoPanic source = regular
          | res == never = [panicData]
          | otherwise = [panicResult regular]
        width = length implicit
        issue = problem fn (lfnEntry fn) (lfnParams fn)
    inputs <- traverse (typeOf fn (lfnEntry fn)) (lfnParams fn)
    unless (take width inputs == implicit && take width (lfnReturns fn) == implicit)
      (issue "4" "incorrect builtin inputs or outputs")
    unless (drop width inputs == map paramTy params) (issue "2" "parameter ABI disagrees with Core")
    unless (drop width (lfnReturns fn) == outputs) (issue "5" "return or PanicResult ABI disagrees with Core")

-- Verify explicit permissions on the source type. The Sierra layout alone
-- can be duplicatable even if the source value, e.g. a coupon, is linear.
permission :: Program -> LFunction -> BlockId -> Op -> [LVar] -> [[LVar]] -> Checked ()
permission p fn bid (Op name gs) inputs outputs = do
  let issue = problem fn bid (inputs <> concat outputs)
      checkUse predicate = case (gs,inputs) of
        ([Type t],[x]) -> do
          actual <- typeOf fn bid x
          unless (actual == t && predicate t)
            (issue "3" (name <> " forbidden on " <> tyName actual))
        _ -> issue "3" ("invalid " <> name)
  case name of
    "dup" -> checkUse (copyable p)
    "drop" -> checkUse (droppable p)
    "snapshot_take" -> case (gs,inputs,outputs) of
      ([Type t],[x],[[kept,snap]]) -> do
        ts <- traverse (typeOf fn bid) [x,kept,snap]
        unless (ts == [t,t,TySnapshot t]) (issue "6" "invalid preserved value or snapshot type")
      _ -> issue "6" "invalid snapshot operation"
    "enum_init" | [Type t@(App "PanicResult" _),Value tag] <- gs -> do
      unless (tag `elem` [0,1] && Just t == listToMaybe (reverse (lfnReturns fn)))
        (issue "5" "panic constructor outside the function's return ABI")
      when (tag == 1) $ do
        ts <- traverse (typeOf fn bid) inputs
        unless (ts == [panicData]) (issue "5" "invalid panic payload")
    _ -> pure ()

replay :: Layouts -> Signatures -> LFunction -> Checked ()
replay layouts signatures fn = do
  let order = blockOrder fn
      initial = Set.fromList (lfnParams fn)
  rest <- foldM block (Map.singleton (lfnEntry fn) (Flow initial initial)) order
  unless (Map.null rest) (problem fn (lfnEntry fn) [] "7" "unvisited successor")
  where
    layout bid t = maybe (problem fn bid [] "2" ("unknown layout " <> tyName t)) pure (Map.lookup t layouts)
    typesAt bid = traverse (\v -> typeOf fn bid v >>= layout bid)
    consume bid (Flow live seen) v
      | Set.member v live = pure (Flow (Set.delete v live) seen)
      | Set.member v seen = problem fn bid [v] "3" ("value consumed twice " <> decimal v)
      | otherwise = problem fn bid [v] "1" ("use before definition " <> decimal v)
    bind bid (Flow live seen) v
      | Set.member v live = problem fn bid [v] "3" ("overwriting live binding " <> decimal v)
      | otherwise = pure (Flow (Set.insert v live) (Set.insert v seen))
    invoke bid env op@(Op name _) args rows = do
      let issue = problem fn bid (args <> concat rows)
      sig <- maybe (issue "2" ("missing signature " <> name)) pure (Map.lookup op signatures)
      residual <- foldM (consume bid) env args
      actual <- typesAt bid args
      unless (actual == R.sigParams sig) (issue "2" (name <> " parameter layout mismatch"))
      let branches = R.sigBranches sig
      unless (length rows == length branches && (null rows || R.sigFallthrough sig == Just 0))
        (issue "2" (name <> " branch count or fallthrough mismatch"))
      zipWithM_ (\row branch -> do
        found <- typesAt bid row
        unless (found == map R.ovType (R.brVars branch)) (issue "2" (name <> " result layout mismatch")))
        rows branches
      traverse (foldM (bind bid) residual) rows
    statement bid env (Invoke op args outs) =
      invoke bid env op args [outs] >>= \case
        [after] -> pure after
        _ -> problem fn bid args "2" "non-fallthrough statement"
    transfer bid pending (to,edge@(Flow live seen)) = case Map.lookup to pending of
      Nothing -> pure (Map.insert to edge pending)
      Just (Flow previous earlier) -> do
        unless (live == previous)
          (problem fn bid (Set.toList (live <> previous)) "8" ("inconsistent live bindings at " <> decimal to))
        pure (Map.insert to (Flow live (seen <> earlier)) pending)
    block pending bid = do
      let missing :: Checked a
          missing = problem fn bid [] "7" "unreachable block"
          remaining = Map.delete bid pending
      start <- maybe missing pure (Map.lookup bid pending)
      LBlock ss end <- maybe missing pure (Map.lookup bid (lfnBlocks fn))
      env <- foldM (statement bid) start ss
      case end of
        EndReturn vs -> do
          Flow left _ <- foldM (consume bid) env vs
          unless (Set.null left) (problem fn bid (Set.toList left) "3" "live values at return")
          actual <- typesAt bid vs
          expected <- traverse (layout bid) (lfnReturns fn)
          unless (actual == expected) (problem fn bid vs "2" "return layout mismatch")
          pure remaining
        EndGoto to _ -> transfer bid remaining (to,env)
        EndMatch op args arms -> do
          paths <- invoke bid env op args [outs | MatchArmL _ outs <- arms]
          foldM (transfer bid) remaining (zip [to | MatchArmL to _ <- arms] paths)

-- | This runs after pruning and final ownership/placement. Registry
-- specialisation works on declarations only, without a Sierra statement.
lintLowered :: Program -> LProgram -> Checked ()
lintLowered source lowered = do
  let functions = lprogFunctions lowered
      names = Set.fromList (map lfnName functions)
      declarations = Map.fromList [(fnName fn,fn) | fn <- progFns source]
  case functions of
    [] -> unless (null (progRoots source))
      (Left (FrontError "INV-LOW-7" unknownSpan "missing all entry functions"))
    f:_ -> do
      unless (length functions == Set.size names)
        (problem f (lfnEntry f) [] "1" "duplicate lowered function")
      unless (all (`Set.member` names) (progRoots source))
        (problem f (lfnEntry f) [] "7" "lost entry function")
      annotations <- Set.unions <$> traverse (structure source names) functions
      mapM_ (abi declarations) functions
      (layouts,signatures) <- case signatureInfo annotations lowered of
        Left (FrontError _ _ message) -> problem f (lfnEntry f) [] "2" ("registry: " <> message)
        Right info -> pure info
      mapM_ (replay layouts signatures) functions
