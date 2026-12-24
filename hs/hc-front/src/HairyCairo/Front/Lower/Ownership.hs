-- | Ownership is checked on the control-flow graph. Backward demand determines
-- where values need duplication or destruction, and which temporaries must
-- survive a call with unknown ap change. Local slots participate in the same
-- analysis, so a path which skips a store drops its Uninitialized token.
module HairyCairo.Front.Lower.Ownership (linearise, substituteValues) where

import Control.Monad (forM, unless)
import Control.Monad.State.Strict (StateT, get, put, runStateT)
import Data.Bifunctor (first)
import Data.List (elemIndex, foldl', mapAccumL, nub, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core (ConstValue (..), GenericArgC (..), Program (progTypes), QualName (..), Ty (..))
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Lower.Placement
import HairyCairo.Front.Sierra (referenceInfo)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Registry qualified as R

type Live = Set LVar
type Demand = Map BlockId Live

live :: Demand -> BlockId -> Live
live d b = Map.findWithDefault Set.empty b d

survivors :: Demand -> [MatchArmL] -> Live
survivors demand arms = Set.unions [live demand b Set.\\ Set.fromList vs | MatchArmL b vs <- arms]

-- A dead block parameter does not demand its corresponding argument.
bindings :: Demand -> BlockId -> [(LVar, LVar)] -> [(LVar, LVar)]
bindings demand to pairs =
  let subst = Map.fromList pairs
  in [(v, Map.findWithDefault v v subst) | v <- Set.toAscList (live demand to)]

endLive :: Demand -> BlockEnd -> Live
endLive d = \case
  EndReturn xs -> Set.fromList xs
  EndGoto to pairs -> Set.fromList (map snd (bindings d to pairs))
  EndMatch _ xs arms -> survivors d arms <> Set.fromList xs

before :: LStatement -> Live -> Live
before (Invoke _ args outs) next = Set.fromList args <> (next Set.\\ Set.fromList outs)

demandOf :: LFunction -> Demand
demandOf fn = foldr visit Map.empty (blockOrder fn)
  where
    visit b d = case Map.lookup b (lfnBlocks fn) of
      Just (LBlock ss end) -> Map.insert b (foldr before (endLive d end) ss) d
      Nothing -> d

-- The semantic demand is a set. Order the drops as the generator discovers
-- the last uses, independently of our internal variable IDs. Backwards
-- traversal sees arguments right to left. An introduced value frees its
-- position in that order, filled by the last outstanding value. Process
-- joins in the same implicit-then-explicit order as their stack transfers.
demandOrder :: (LStatement -> Bool) -> ((LVar,LVar) -> (Int,LVar))
            -> LFunction -> (Map BlockId [LVar],[LVar])
demandOrder revoke rank fn =
  let (_,ordered,candidates) = foldr visit (Map.empty,Map.empty,[]) (blockOrder fn)
  in (ordered,concat (reverse candidates))
  where
    release xs v = case break (== v) xs of
      (_,[]) -> xs
      (prefix,_:rest) -> case reverse rest of
        v' : tail' -> prefix <> [v'] <> reverse tail'
        [] -> prefix
    append xs v | elem v xs = xs
                | otherwise = xs <> [v]
    merge = foldl' append
    use vs inputs = merge vs (reverse inputs)
    -- The lifetime of a slot starts at the original definition of its
    -- value, independently of where instruction scheduling places its
    -- store. Record that demand after introducing a statement's outputs.
    slots = Map.fromList [(v,slot) | LBlock ss _ <- Map.elems (lfnBlocks fn),
                        Invoke (Op "store_local" _) [slot,v] _ <- ss]
    activate vars vs = merge vs [slot | v <- vars, Just slot <- [Map.lookup v slots]]
    introduce vars vs = activate vars (foldl' release vs vars)
    stmt (Invoke (Op "store_local" _) _ _) after = after
    stmt (Invoke (Op "snapshot_take" _) [v] [w,snap]) (after,kept)
      | v == w = (use (introduce [snap] after) [v],kept)
    stmt current@(Invoke _ args outs) (after,kept) =
      let alive = introduce outs after
      in (use alive args,if revoke current then alive : kept else kept)
    remap (dst,src) vs | dst `elem` vs = append (release vs dst) src
                       | otherwise = vs
    visit bid table@(entries,ordered,saved) = case Map.lookup bid (lfnBlocks fn) of
      Nothing -> table
      Just (LBlock ss end) ->
        let entry to = Map.findWithDefault [] to entries
            leave (MatchArmL to outs) = introduce outs (entry to)
            (vs,drops) = case end of
              EndReturn args -> (use [] args,ordered)
              EndGoto to pairs -> (activate (map fst pairs) (foldr remap (entry to) (sortOn rank pairs)),ordered)
              EndMatch _ args arms ->
                let shared = foldl' merge [] (map leave arms)
                    order m (MatchArmL to outputs) = Map.insert to (outputs <> shared) m
                in (use shared args,foldl' order ordered arms)
            (inputs,across) = foldr stmt (vs,[]) ss
        in (Map.insert bid inputs entries, drops, across <> saved)

-- Follow dependencies across branch boundaries. A value can move into
-- one arm only when every use, including those inside other moved
-- statements, is in that arm. Each bypass must be allowed to drop the
-- operands. Calls and effects stay at their original program points.
delayProjections :: Program -> LFunction -> LFunction
delayProjections prog fn = fn {lfnBlocks = foldl' visit (lfnBlocks fn) (blockOrder fn)}
  where
    d = demandOf fn
    count = useCount fn
    canDrop v = maybe False (droppable prog . lvarTy) (Map.lookup v (lfnVars fn))
    pureRef (Op "struct_deconstruct" [Type t@(TyTuple _)]) [v] outs =
      count v == 1 && all ((> 0) . count) outs && droppable prog t
    pureRef (Op "struct_construct" [Type t]) (_:_) _ = droppable prog t
    pureRef (Op "unbox" [Type t]) [v] _ = count v == 1 && droppable prog t
    -- A decoder may inspect later fields before it needs this word.
    -- Keep a single-use unbox with its desnap. Multiple consumers of
    -- the felt are fine when they all use the same successor, checked
    -- by choose below. Neither operation is duplicated.
    pureRef (Op "rename" [Type t]) [v] [_] =
      t == felt && count v == 1 && Set.member v unboxed
        && (lvarTy <$> Map.lookup v (lfnVars fn)) == Just (TySnapshot t)
    pureRef (Op name _) _ _ = name `elem`
      ["const_as_immediate","felt252_add","felt252_sub","felt252_mul",
       "snapshot_take","array_new","array_append"]
    unboxed = Set.fromList [v | LBlock ss _ <- Map.elems (lfnBlocks fn)
                               , Invoke (Op "unbox" _) [_] [v] <- ss]
    visit blocks bid = case Map.lookup bid blocks of
      Just (LBlock ss end@(EndMatch _ inputs arms)) ->
        let inherited = Map.fromListWith (<>)
              [(v,Set.singleton to) | MatchArmL to outs <- arms
               , v <- Set.toList (live d to Set.\\ Set.fromList outs)]
            add to m args = foldl' (\a v -> Map.insertWith (<>) v (Set.singleton to) a) m args
            choose stmt@(Invoke op args outs) (kept,moved,uses) =
              let sites = Set.unions [Map.findWithDefault Set.empty v uses | v <- outs]
              in case Set.toList sites of
                [to] | to /= bid, pureRef op args outs, all canDrop args, all canDrop outs ->
                  (kept, Map.insertWith (<>) to [stmt] moved, add to uses args)
                _ -> (stmt:kept,moved,add bid uses args)
            (remaining,delayed,_) = foldr choose ([],Map.empty,add bid inherited inputs) ss
            prepend stmts (LBlock other term) =
              let (deposits,tail') = span (\(Invoke (Op name _) _ _) -> name == "redeposit_gas") other
              in LBlock (deposits <> stmts <> tail') term
            move acc to stmts = Map.adjust (prepend stmts) to acc
        in Map.foldlWithKey' move (Map.insert bid (LBlock remaining end) blocks) delayed
      _ -> blocks

-- These outputs have the same underlying reference as the input, or
-- project an individual member from it. In particular both outputs of
-- get_available_gas alias its input. Only the first output does for
-- get_unspent_gas, whose second output requires computing the balance.
intLib :: Text -> [Text] -> Bool
intLib name suffixes = name `elem` [nameOf (ctor w) <> suffix | ctor <- [uint,sint],
                                     w <- [8,16,32,64,128], suffix <- suffixes]

reinterpret :: Text -> Bool
reinterpret name =
     name `elem` ["upcast", "bool_to_felt252", "storage_address_to_felt252", "storage_address_from_base",
                  "contract_address_to_felt252", "class_hash_to_felt252"]
  || intLib name ["_to_felt252"]

-- Literal zero/one identities survive a source-level Into conversion.
-- Forward only the resulting felt. Everything that produces either
-- operand still runs, including panics, calls and ref writes.
foldIdentities :: LFunction -> LFunction
foldIdentities fn = fn {lfnBlocks = Map.map rewrite (lfnBlocks fn)}
  where
    values = foldl' collect Map.empty [s | bid <- blockOrder fn,
      Just (LBlock ss _) <- [Map.lookup bid (lfnBlocks fn)], s <- ss]
    collect known (Invoke (Op "const_as_immediate" [Type (TyCon _ [GType _,GConst (ConstInt n)])]) [] [v])
      | n == 0 || n == 1 = Map.insert v n known
    collect known (Invoke (Op name _) [x] [v])
      | Just n <- Map.lookup x known, reinterpret name || name == "rename" = Map.insert v n known
    collect known _ = known
    count = useCount fn
    rewrite (LBlock ss (EndGoto to pairs)) =
      let -- A join can receive the source of a single-use identity
          -- directly. Preserve renames changing the semantic type.
          transfer (Invoke (Op "rename" [Type t]) [src] [dst]) (code,current)
            | Just info <- Map.lookup src (lfnVars fn), lvarTy info == t
            , count dst == 1, dst `elem` map snd current =
                (code,[(v,if x == dst then src else x) | (v,x) <- current])
          transfer stmt (code,current) = (stmt:code,current)
          (remaining,inputs) = foldr transfer ([],pairs) (map simplify ss)
      in LBlock remaining (EndGoto to inputs)
    rewrite (LBlock ss end) = LBlock (map simplify ss) end
    simplify original@(Invoke (Op name _) [x,y] [v]) =
      let use z = Invoke (typed "rename" felt) [z] [v]
      in case (name, Map.lookup x values, Map.lookup y values) of
        ("felt252_add",Just 0,_) -> use y
        ("felt252_add",_,Just 0) -> use x
        ("felt252_sub",_,Just 0) -> use x
        ("felt252_mul",Just 1,_) -> use y
        ("felt252_mul",_,Just 1) -> use x
        ("felt252_mul",Just 0,_) -> use x
        ("felt252_mul",_,Just 0) -> use y
        _ -> original
    simplify original = original

projections :: LFunction -> Live -> Live
projections fn initial = foldl' add Set.empty statements
  where
    statements = [s | bid <- blockOrder fn, Just (LBlock ss _) <- [Map.lookup bid (lfnBlocks fn)], s <- ss]
    add seen (Invoke (Op op _) [src] outs)
      | Set.member src initial || Set.member src seen =
          let stable
                | op == "get_unspent_gas" = take 1 outs
                -- A one-field structure keeps the field's references,
                -- including an FP-relative iterator cursor across calls.
                | op `elem` ["get_available_gas","snapshot_take","struct_construct","struct_deconstruct",
                             "struct_snapshot_deconstruct","rename"] || reinterpret op = outs
                | otherwise = []
          in seen <> Set.fromList (filter (/= src) stable)
    add seen _ = seen

fixedValues :: LFunction -> Live
fixedValues fn = stable <> frontBoxes <> constants
  where
    params = Set.fromList (lfnParams fn)
    stable = params <> projections fn params
    blocks = Map.elems (lfnBlocks fn)
    constants = Set.fromList [v | LBlock ss _ <- blocks, Invoke (Op "const_as_immediate" _) [] [v] <- ss]
    -- Pop-front's second success result is PartialParam 0, the start
    -- pointer of the original snapshot. Only inherit FP stability from
    -- an actual fixed snapshot. The advanced cursor and the result of
    -- pop-back are both computed references and cannot use this rule.
    frontBoxes = Set.fromList
      [ptr | LBlock _ (EndMatch (Op "array_snapshot_pop_front" [Type item]) [view]
                       (MatchArmL _ [_,ptr] : _)) <- blocks, item == felt, Set.member view stable]

-- Enabling AP tracking over a join has no benefit if the only surviving
-- values are already fp-relative, constants, or freshly packed on each
-- incoming edge. Count locals needed by unknown calls independently.
needsTracking :: Set QualName -> LFunction -> (Set BlockId, Live)
needsTracking unknown fn =
  let demand = demandOf fn
      saves = locals unknown (Map.keysSet (lfnBlocks fn)) fn demand
      fixed = fixedValues fn <> saves <> projections fn saves
      gotos = [(to,pairs) | LBlock _ (EndGoto to pairs) <- Map.elems (lfnBlocks fn)]
      counts = Map.fromListWith (+) [(to,1::Int) | (to,_) <- gotos]
      free = [(to,v) | (to,pairs) <- gotos, (v,w) <- bindings demand to pairs
                     , v == w, Set.notMember v fixed]
  in (Set.fromList (map fst free),
      Set.fromList [v | (to,v) <- free, Map.findWithDefault 0 to counts > 1])

-- Unknown ap changes destroy ap-relative references. An argument already
-- resides at a fixed fp offset. A temporary surviving a join must likewise
-- have a stable address, or be a freshly packed block parameter.
locals :: Set QualName -> Set BlockId -> LFunction -> Demand -> Live
locals unknown tracked fn d =
  let saves = foldMap scan (lfnBlocks fn) Set.\\ fixedValues fn
  in saves Set.\\ projections fn saves
  where
    scan (LBlock ss end) =
      let cross = case end of
            EndGoto b pairs | Set.notMember b tracked -> Set.fromList [v | (v, w) <- bindings d b pairs, v == w]
            _ -> Set.empty
          visit stmt@(Invoke _ _ outs) (next, needed) =
            let save = if unstable unknown stmt
                  then next Set.\\ Set.fromList outs
                  else Set.empty
            in (before stmt next, save <> needed)
      in snd (foldr visit (endLive d end, cross) ss)

nextId :: Map LVar LVarInfo -> Int
nextId vs = case Map.lookupMax vs of
  Just (LVar i, _) -> i + 1
  Nothing -> 0

-- The pinned Sierra generator uses local_into_box for fp-relative
-- objects of three or more cells. The size test is saturated at three,
-- avoiding a dependency on a specialised Sierra registry at this stage.
largeBoxes :: Program -> LFunction -> Live
largeBoxes prog fn =
  let constants = Set.fromList [v | LBlock ss _ <- blocks, Invoke (Op "const_as_immediate" _) [] [v] <- ss]
      blocks = Map.elems (lfnBlocks fn)
  in Set.fromList [v | LBlock ss _ <- blocks, Invoke (Op "into_box" [Type t]) [v] _ <- ss
                     , size Set.empty t >= 3, Set.notMember v constants]
  where
    size :: Set Ty -> Ty -> Int
    size seen t
      | Set.member t seen || Set.size seen > 128 = 0
      | otherwise = let child = size (Set.insert t seen) in case t of
          App "Array" _ -> 2
          App "NonZero" u -> child u
          TySnapshot u -> child u
          Named "EcPoint" -> 2
          Named "EcState" -> 3
          Named "qm31" -> 3
          _ | Just (True, fields) <- shape (progTypes prog) t -> min 3 (1 + maximum (0 : map (child . snd) fields))
            | Just (False, fields) <- shape (progTypes prog) t -> min 3 (sum (map (child . snd) fields))
            | otherwise -> 1

insertLocals :: Program -> Set QualName -> Set BlockId -> LFunction -> LFunction
insertLocals prog unknown tracked fn =
  let vs = lfnVars fn
      -- A successful u128s_from_felt252 aliases the input word
      -- (SameAsParam 1). For a single-use unboxed snapshot followed by
      -- rename, save that word directly to FP. This store also supplies
      -- the materialized input required by the range-check operation.
      -- Its failure outputs are fresh temporaries and never alias it.
      count = useCount fn
      wordsToSave = Map.fromList
        [(narrow,v) | LBlock ss (EndMatch (Op "u128s_from_felt252" []) [_,input]
                                   (MatchArmL _ [_,narrow] : _)) <- Map.elems (lfnBlocks fn)
                    , Invoke (Op "rename" [Type t]) [v] [named] : _ <- [reverse ss]
                    , input == named, t == felt, count input == 1, count v == 1
                    , (lvarTy <$> Map.lookup v vs) == Just (TySnapshot felt)
                    , Invoke (Op "unbox" _) [_] [unpacked] <- ss, unpacked == v]
      storage v = Map.findWithDefault v v wordsToSave
      large = largeBoxes prog fn
      movableBoxes = large Set.\\ Set.fromList (lfnParams fn)
      -- A call revoking AP selects its locals from the demand just
      -- after introducing the results. Preserve first discovery order
      -- across all calls, then append any extra spill slots for joins.
      required = locals unknown tracked fn (demandOf fn) Set.\\ movableBoxes
      candidates = snd (demandOrder (unstable unknown) (transferRank fn) fn)
      ordered = nub (map storage (filter (`Set.member` required) candidates))
      needed = ordered <> Set.toDescList (Set.map storage required Set.\\ Set.fromList ordered)
                       <> Set.toDescList movableBoxes
      slots = Map.fromList (zip needed (map LVar [nextId vs ..]))
      slotInfo = Map.fromList
        [ (slot, LVarInfo (App "Uninitialized" t) sp)
        | (v, slot) <- Map.toList slots, Just (LVarInfo t sp) <- [Map.lookup v vs]]
      alloc = [Invoke (typed "alloc_local" (lvarTy info)) [] [slot]
              | v <- needed, Just slot <- [Map.lookup v slots], Just info <- [Map.lookup v vs]]
      prologue = alloc <> [Invoke (plain "finalize_locals") [] [] | not (null alloc)]
      incoming = Map.fromList $ concatMap (\b -> case lblockEnd b of
        EndGoto to pairs -> [(to, map fst pairs)]
        EndMatch _ _ arms -> [(to, outs) | MatchArmL to outs <- arms]
        EndReturn _ -> []) (Map.elems (lfnBlocks fn))
      stores outs = [Invoke (typed "store_local" (lvarTy info)) [slot, v] [v]
                    | v <- outs, Just slot <- [Map.lookup v slots], Just info <- [Map.lookup v vs]]
      wrap stmt@(Invoke op args outs) =
        let adapted = case (op,args) of
              (Op "into_box" gs,[v]) | Set.member v large -> Invoke (Op "local_into_box" gs) args outs
              _ -> stmt
        in adapted : stores (filter (`notElem` args) outs)
      insert b (LBlock ss end) =
        let pre = if b == lfnEntry fn then prologue else stores (Map.findWithDefault [] b incoming)
        in LBlock (delayStores unknown (pre <> concatMap wrap ss)) end
  in fn {lfnVars = vs <> slotInfo, lfnBlocks = Map.mapWithKey insert (lfnBlocks fn)}

type Check = StateT (Map LVar LVarInfo) (Either FrontError)

varInfo :: LVar -> Check LVarInfo
varInfo v = get >>= maybe (lowError unknownSpan ("unknown lowered value " <> decimal v)) pure . Map.lookup v

ty :: LVar -> Check Ty
ty v = lvarTy <$> varInfo v

destruct :: Program -> Live -> Check [LStatement]
destruct prog vars = forM (Set.toAscList vars) $ \v -> do
  LVarInfo t sp <- varInfo v
  unless (droppable prog t) (semError sp ("value of type " <> tyName t <> " must be consumed (missing Drop)"))
  pure (Invoke (typed "drop" t) [v] [])

-- A value used more than once in one call also needs a dup. The original
-- name remains live until the last consumption, matching Sierra's variable
-- reuse convention.
consume :: Program -> Live -> [LVar] -> Check ([LStatement], [LVar])
consume prog = go
  where
    go _ [] = pure ([], [])
    go after (v : rest) = do
      (dup, value) <- if Set.member v after || v `elem` rest
        then do
          info@(LVarInfo t sp) <- varInfo v
          unless (copyable prog t) (semError sp ("use after move of " <> tyName t <> " (missing Copy)"))
          vs <- get
          let w = LVar (nextId vs)
          put (Map.insert w info vs)
          pure ([Invoke (typed "dup" t) [v] [v, w]], w)
        else pure ([], v)
      (ss, values) <- go after rest
      pure (dup <> ss, value : values)

-- Coupons and the unmetered corelib BuiltinCosts marker have no stack
-- cells. A join still needs a fresh SSA name for each distinct edge.
pack :: [(LVar, LVar)] -> Check [LStatement]
pack pairs = fmap concat $ forM pairs $ \(dst, src) -> do
  t <- ty src
  pure $ case t of
    Coupon _ _ -> [Invoke (typed "rename" t) [src] [dst] | dst /= src]
    _ | t == builtinCosts False -> [Invoke (typed "rename" t) [src] [dst] | dst /= src]
    _ -> [Invoke (typed "store_temp" t) [src] [dst]]

-- A multi-result instruction may form a Cairo tuple solely for the
-- following destructuring let. Retarget its outputs directly, retaining
-- all implicit results. Each intermediate SSA name must have precisely
-- one use and every field position must be preserved, including linear
-- witnesses which must later be consumed by their verifier.
unpackResults :: LFunction -> LFunction
unpackResults fn = fn {lfnBlocks = fmap rewrite (lfnBlocks fn)}
  where
    count = useCount fn
    rewrite (LBlock ss end) = LBlock (go ss) end
    go (Invoke (Op "struct_deconstruct" [Type (TyTuple _)]) [v] names : rest)
      | count v == 1, all ((== 0) . count) names = go rest
    go (Invoke op inputs outputs
        : Invoke (Op "struct_construct" [Type t]) fields [v]
        : Invoke (Op "struct_deconstruct" [Type u]) [w] names : rest)
      | t == u, v == w, count v == 1, length fields > 1
      , length fields == length names
      , let (prefix,suffix) = splitAt (length outputs - length fields) outputs
      , suffix == fields, all ((== 1) . count) fields =
        go (Invoke op inputs (prefix <> names) : rest)
    go (stmt : rest) = stmt : go rest
    go [] = []

-- Replace the results of removed pure operations. Every replacement is
-- an immutable reference defined on all paths leading to its use. A
-- snapshot_take reintroduces its input, so rewrite its preserved output
-- as well. Fresh block parameters and callable results keep their IDs.
substituteValues :: Live -> Map LVar LVar -> LFunction -> LFunction
substituteValues gone aliases fn
  | Set.null gone = fn
  | otherwise = fn {lfnBlocks = fmap rewrite (lfnBlocks fn)}
  where
    value v = maybe v value (Map.lookup v aliases)
    rewrite (LBlock ss term) = LBlock
      [Invoke op (map value args) (map value vs) | Invoke op args vs <- ss
        , null vs || not (all (`Set.member` gone) vs)] (finish term)
    finish (EndMatch op args arms) = EndMatch op (map value args) arms
    finish (EndGoto to pairs) = EndGoto to [(dst,value x) | (dst,x) <- pairs]
    finish (EndReturn xs) = EndReturn (map value xs)

-- A tuple or wide word produced only for a later projection can keep
-- its component references. Do not bypass any checks on linear fields.
forwardProducts :: Program -> LFunction -> LFunction
forwardProducts prog fn = substituteValues removed (Map.fromList pairs) fn
  where
    uses = useCount fn
    code = [(bid,stmt) | (bid,b) <- Map.toList (lfnBlocks fn), stmt <- lblockStmts b]
    accept (TyTuple _) = True
    accept (App "Span" _) = True
    accept (App "PedersenState" _) = True
    accept (Named "PoseidonState") = True
    accept t = t `elem` [uint 256, Named "ByteArray", Named "Formatter"]
    -- A linear product may also be forwarded within one basic block.
    -- Its sole consumer must split the entire product in the same order.
    -- Each field still undergoes the normal use and destruction checks.
    packs = Map.fromList
      [(v,(bid,t,args)) | (bid,Invoke (Op "struct_construct" [Type t]) args [v]) <- code
                        , accept t, uses v == 1]
    twins = [(v,zip vs args)
            | (bid,Invoke (Op "struct_deconstruct" [Type t]) [v] vs) <- code
            , Just (origin,u,args) <- [Map.lookup v packs], t == u
            , bid == origin || (copyable prog t && droppable prog t)
            , not (null vs), length vs == length args]
    pairs = concatMap snd twins
    removed = Set.fromList (map fst twins <> map fst pairs)

-- Repeat constructions with the same copyable SSA operands share a
-- dominating result. A match passes its expressions into its own arms.
-- At gotos we start afresh, since a join can also have other predecessors.
-- Keep every field producer and all ownership checks on linear inputs.
shareProducts :: Program -> LFunction -> LFunction
shareProducts prog fn = substituteValues (Map.keysSet aliases) aliases pruned
  where
    (_,aliases) = foldl' visit (Map.empty,Map.empty) (blockOrder fn)
    -- Every live use of an immutable receiver sees the same snapshot.
    -- The name preserved by snapshot_take is the original receiver,
    -- so only the second result becomes an alias. A write or a join
    -- changes the key or starts a fresh table.
    pruned = fn {lfnBlocks = Map.map remove (lfnBlocks fn)}
    remove (LBlock ss term) = LBlock (filter keep ss) term
    keep (Invoke (Op "snapshot_take" _) [v] [w,snap]) = v /= w || Map.notMember snap aliases
    keep _ = True
    visit state@(entries,subs) bid = case Map.lookup bid (lfnBlocks fn) of
      Nothing -> state
      Just (LBlock ss term) ->
        let (seen,rewrite) = foldl' reuseProduct (Map.findWithDefault Map.empty bid entries,subs) ss
            children = case term of
              EndMatch _ _ arms -> Map.fromList [(to,seen) | MatchArmL to _ <- arms]
              _ -> Map.empty
        in (children <> entries,rewrite)
    copy v = maybe False (\info -> copyable prog (lvarTy info) && droppable prog (lvarTy info))
                         (Map.lookup v (lfnVars fn))
    remember (seen,subs) op xs v =
      let key = (op,[Map.findWithDefault x x subs | x <- xs])
      in case Map.lookup key seen of
           Just old -> (seen,Map.insert v old subs)
           Nothing -> (Map.insert key v seen,subs)
    reuseProduct state (Invoke op@(Op "struct_construct" _) xs@(_:_:_) [v])
      | copy v && all copy xs = remember state op xs v
    reuseProduct state (Invoke op@(Op "snapshot_take" _) [v] [w,snap])
      | v == w && copy snap = remember state op [v] snap
    reuseProduct state _ = state

-- Rebuilding a private span from the same immutable elements can reuse
-- the dominating span. The backing array must have no other readers or
-- writers. Keep all element-producing effects, including fallible calls.
shareSpans :: Program -> LFunction -> LFunction
shareSpans prog fn = substituteValues removed aliases fn
  where
    uses = useCount fn
    -- Immediate definitions are rematerialized at their individual uses.
    -- They do not identify the same array across inlined call sites.
    immediate = Set.fromList [v | LBlock ss _ <- Map.elems (lfnBlocks fn)
                               , Invoke (Op "const_as_immediate" _) [] [v] <- ss]
    (_,removed,aliases) = foldl' block (Map.empty,Set.empty,Map.empty) (blockOrder fn)
    block state@(entries,gone,rewrites) bid = case Map.lookup bid (lfnBlocks fn) of
      Nothing -> state
      Just (LBlock ss term) ->
        let inherited = Map.findWithDefault Map.empty bid entries
            (_,spans,out,mapped) = foldl' visit (Map.empty,inherited,gone,rewrites) ss
            children = case term of
              EndMatch _ _ arms -> Map.fromList [(to,spans) | MatchArmL to _ <- arms]
              _ -> Map.empty
        in (Map.union children entries,out,mapped)
    visit state@(arrays,spans,gone,rewrites) stmt =
      let remember v elems chain =
            (Map.insert v (elems,Set.insert v chain) arrays,spans,gone,rewrites)
      in case stmt of
        Invoke (Op "array_new" [Type item]) [] [v]
          | copyable prog item && droppable prog item -> remember v [] Set.empty
        Invoke (Op "array_append" _) [prev,x] [v]
          | uses prev == 1, Just (xs,chain) <- Map.lookup prev arrays -> remember v (x:xs) chain
        Invoke (Op "snapshot_take" _) [prev] [_,snap]
          | uses prev == 1, Just (xs,chain) <- Map.lookup prev arrays -> remember snap xs chain
        Invoke (Op "struct_construct" [Type t@(App "Span" _)]) [snap] [v]
          | uses snap == 1, Just (xs,chain) <- Map.lookup snap arrays
          , all (`Set.notMember` immediate) xs ->
              case Map.lookup (t,xs) spans of
                Nothing -> (arrays,Map.insert (t,xs) v spans,gone,rewrites)
                Just prior -> (arrays,spans,Set.insert v (gone <> chain),Map.insert v prior rewrites)
        _ -> state

-- A private array whose only observation is its final length need not
-- allocate a segment. Require one use of each array and snapshot. Keep
-- element evaluation, including calls and side effects, and only discard
-- elements with both Copy and Drop so this cannot conceal a linearity error.
foldPrivateArrays :: Program -> LFunction -> LFunction
foldPrivateArrays p fn = fn {lfnBlocks = fmap rewrite (lfnBlocks fn)}
  where
    count = useCount fn
    rewrite (LBlock ss end) =
      let (_,removed,rev) = foldl' visit (Map.empty,Set.empty,[]) ss
          keep (Invoke _ _ outs) = not (any (`Set.member` removed) outs)
      in LBlock (filter keep (reverse rev)) end
    visit (arrays,removed,rev) stmt =
      let unchanged = (arrays,removed,stmt:rev)
          record v n chain = (Map.insert v (n,Set.insert v chain) arrays,removed,stmt:rev)
      in case stmt of
        Invoke (Op "array_new" [Type item]) [] [v]
          | copyable p item && droppable p item -> record v 0 Set.empty
        Invoke (Op "array_append" _) [prev,_] [v]
          | count prev == 1, Just (n,chain) <- Map.lookup prev arrays -> record v (n+1) chain
        Invoke (Op "snapshot_take" _) [prev] [_,snap]
          | count prev == 1, Just (n,chain) <- Map.lookup prev arrays -> record snap n chain
        Invoke (Op "array_len" _) [snap] [out]
          | count snap == 1, Just (n,chain) <- Map.lookup snap arrays ->
              let tyConst = TyCon (QualName ["Const"]) [GType usize,GConst (ConstInt n)]
              in (arrays,removed <> chain,Invoke (typed "const_as_immediate" tyConst) [] [out]:rev)
        _ -> unchanged

-- A private box consumed by its matching unbox in the same block never
-- escapes. The rename still consumes the value, including non-Copy types.
-- Retain dynamic evaluation and preserve nested constant structure.
foldBoxes :: LFunction -> LFunction
foldBoxes fn = fn {lfnBlocks = fmap rewrite (lfnBlocks fn)}
  where
    count = useCount fn
    rewrite (LBlock ss end) =
      let unboxed = Map.fromList [(v,t) | Invoke (Op "unbox" [Type t]) [v] _ <- ss, count v == 1]
          compatible (Op "into_box" [Type t]) v [_] = Map.lookup v unboxed == Just t
          compatible (Op "const_as_box" [Type (TyCon _ (GType t : _)),Value _]) v [] =
            Map.lookup v unboxed == Just t
          compatible _ _ _ = False
          producers = Map.fromList
            [ (b,(op,args)) | Invoke op args [b] <- ss, compatible op b args]
          change (Invoke (Op "unbox" [Type t]) [v] outs)
            | Just (Op "into_box" [Type u],args) <- Map.lookup v producers, t == u =
                [Invoke (typed "rename" t) args outs]
            | Just (Op "const_as_box" [Type c,Value _],[]) <- Map.lookup v producers =
                [Invoke (typed "const_as_immediate" c) [] outs]
          change (Invoke _ _ [v]) | Map.member v producers = []
          change stmt = [stmt]
      in LBlock (concatMap change ss) end

-- Projecting a single field and immediately boxing it again can reuse the
-- original box. Require a single use of the product and no other use of its
-- fields. The ordinary linearity pass still checks Drop on discarded fields.
boxedProjection :: LFunction -> LFunction
boxedProjection fn =
  let reduced = Map.map rewrite (lfnBlocks fn)
      boxed = foldMap snd reduced
      adjust v info
        | Set.member v boxed = info {lvarTy = box (lvarTy info)}
        | otherwise = info
  in fn {lfnBlocks = fmap fst reduced, lfnVars = Map.mapWithKey adjust (lfnVars fn)}
  where
    count = useCount fn
    rewrite (LBlock ss end) = let (ss',bs) = go ss in (LBlock ss' end,bs)
    go ( Invoke (Op "unbox" [Type t]) [arg] [value]
       : Invoke (Op "struct_deconstruct" [Type u]) [value'] fields
       : Invoke (Op "into_box" _) [picked] [out] : rest)
      | t == u, value == value', count value == 1
      , picked `elem` fields, count picked == 1, all ((== 0) . count) unused =
        let (tail',bs) = go rest
            outputs = map (\v -> if v == picked then out else v) fields
        in (Invoke (typed "struct_boxed_deconstruct" t) [arg] outputs : tail', Set.fromList unused <> bs)
      where unused = filter (/= picked) fields
    go (stmt : rest) = let (tail',bs) = go rest in (stmt : tail',bs)
    go [] = ([], Set.empty)

-- A deferred expression can be consumed by structure-preserving operations.
-- Individual numeric and pointer operands also permit selected reference
-- forms. Calls take a fully packed stack in argument order.
-- A struct built from direct fields is still composite. Wide division,
-- box allocation and the *element* of array_append require a packed
-- operand. Only the first parameter of array_append accepts AddConst.
-- Projections can still use the original references without repacking.
data Ref = Direct | Members | Pending R.DeferredKind
  deriving stock (Eq)

type RefTable = Map Op [[R.RefInfo]]

isCall :: Text -> Bool
isCall name = name `elem` ["function_call","coupon_call"]

needsStore :: Text -> Int -> Ty -> Ref -> Bool
needsStore name index t ref
  | isCall name || name == "circuit_failure_guarantee_verify" = True
  -- Both upstream releases use ParamSignature::new for the snapshot
  -- operation. Even a composite of already stored members remains a
  -- Deferred(Generic) product. Single-field wrappers instead inherit
  -- their field via SameAsParam and need no store when it is Direct.
  | name == "struct_snapshot_deconstruct" = ref /= Direct
  | ref == Members = name `elem` ["u256_safe_divmod","into_box"] || (name == "array_append" && index == 1)
  | ref == Direct || reinterpret name = False
  | name `elem` ["store_local", "store_temp", "struct_construct", "struct_deconstruct",
                 "enum_init", "rename", "snapshot_take", "dup", "drop"] = False
  | nameOf t `elem` ["RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon",
                     "SegmentArena", "EcOp", "System", "AddMod", "MulMod"] = False
  | index == 1 && ref == Pending R.DConst =
      not (name `elem` ["felt252_add","felt252_sub","felt252_mul","felt252_div",
                         "bounded_int_add","bounded_int_sub","bounded_int_mul",
                         "m31_add","m31_sub","m31_mul","m31_div",
                         "qm31_add","qm31_sub","qm31_mul","qm31_div"]
           || intLib name ["_eq","_wide_mul"])
  | index == 0 && ref == Pending R.DAddConst, name == "enum_match_v2", App "Box" _ <- t = False
  | index == 0 && ref == Pending R.DAddConst =
      name `notElem` ["array_append","felt252_dict_entry_get","felt252_dict_entry_finalize", "enum_boxed_match","struct_boxed_deconstruct"]
  | otherwise = True

-- Interpret the registry's per-branch output references in forward order.
-- SameAsParam and PartialParam inherit the /prepared/ argument, including
-- any store required by this operation. A join binds fresh stack locations.
referenceForms :: RefTable -> LFunction -> Map LVar Ref
referenceForms signatures fn = foldl' visit initial (blockOrder fn)
  where
    variables = lfnVars fn
    initial = Map.fromList [(v,Direct) | v <- lfnParams fn]
    step known op@(Op name _) args alternatives =
      let prepared index v =
            let ref = Map.findWithDefault (Pending R.DGeneric) v known
            in case Map.lookup v variables of
              Just info | needsStore name index (lvarTy info) ref -> Direct
              _ -> ref
          inputs = zipWith prepared [0..] args
          param i = case drop i inputs of
            x : _ -> x
            [] -> Pending R.DGeneric
          outputRef (R.SameAsParam i) = param i
          outputRef (R.PartialParam i) | param i == Members = Direct
          outputRef (R.PartialParam i) = param i
          -- Construct concatenates references. If each input is already
          -- materialized, projecting the limbs must preserve that fact.
          outputRef (R.Deferred _) | name == "struct_construct"
            , not (null inputs), all (== Direct) inputs = Members
          outputRef (R.Deferred kind) = Pending kind
          outputRef _ = Direct
          branches = Map.findWithDefault [] op signatures
      in Map.fromList [(v,outputRef ref) | (vars,refs) <- zip alternatives branches,
                                           (v,ref) <- zip vars refs] <> known
    stmt known (Invoke (Op "store_temp" _) _ [v]) = Map.insert v Direct known
    stmt known (Invoke op args outs) = step known op args [outs]
    visit known bid = case Map.lookup bid (lfnBlocks fn) of
      Nothing -> known
      Just (LBlock ss end) ->
        let next = foldl' stmt known ss
        in case end of
          EndReturn _ -> next
          EndGoto _ pairs -> Map.fromList [(dst,Direct) | (dst,_) <- pairs] <> next
          EndMatch op args targets -> step next op args [vs | MatchArmL _ vs <- targets]

-- Sierra's dup accepts immediates, but a deferred computation needs a
-- reference first. Materialize a shared result once at its dominating
-- definition so successors reuse the same address. Packed call arguments
-- have their own schedule in pushCopies.
shareDeferred :: RefTable -> LFunction -> LFunction
shareDeferred signatures fn
  | Set.null shared = fn
  | otherwise = fn {lfnBlocks = Map.mapWithKey insert (lfnBlocks fn)}
  where
    demand = demandOf fn
    duplicated after args = snd (foldr visit (after,Set.empty) args)
      where visit v (seen,dups) = (Set.insert v seen, if Set.member v seen then Set.insert v dups else dups)
    scan (LBlock ss end) =
      let final = case end of
            EndMatch _ args arms -> duplicated (survivors demand arms) args
            _ -> Set.empty
          stmt s@(Invoke (Op name _) args outs) (after,dups) =
            (before s after, if isCall name then dups
             else dups <> duplicated (after Set.\\ Set.fromList outs) args)
      in snd (foldr stmt (endLive demand end,final) ss)
    computed Direct = False
    computed Members = False
    computed (Pending kind) = kind /= R.DConst
    forms = referenceForms signatures fn
    packed = Set.fromList
      [v | LBlock ss _ <- Map.elems (lfnBlocks fn), Invoke (Op name _) args _ <- ss,
           name `elem` ["u256_safe_divmod","into_box"], v <- args, Map.lookup v forms == Just Members]
    demanded = foldMap scan (lfnBlocks fn) `Set.intersection`
               (packed <> Map.keysSet (Map.filter computed forms))
    -- An upcast or rename of a materialized value inherits the same
    -- address. If both the input and this view are duplicated, the
    -- dominating input store also satisfies every later view. Use the
    -- registry's alias guarantee, never just an equality of cell counts.
    aliases = Set.fromList
      [v | LBlock ss _ <- Map.elems (lfnBlocks fn), Invoke op [src] [v] <- ss
         , src /= v, Set.member src demanded
         , Just [[R.SameAsParam 0]] <- [Map.lookup op signatures]]
    shared = demanded Set.\\ aliases
    incoming = Map.fromList [(to,outs) | LBlock _ (EndMatch _ _ arms) <- Map.elems (lfnBlocks fn),
                                           MatchArmL to outs <- arms]
    stores vs = [Invoke (typed "store_temp" (lvarTy info)) [v] [v] | v <- vs,
                 Set.member v shared, Just info <- [Map.lookup v (lfnVars fn)]]
    insert bid (LBlock ss end) =
      let add s@(Invoke _ args outs) = s : stores (filter (`notElem` args) outs)
      in LBlock (stores (Map.findWithDefault [] bid incoming) <> concatMap add ss) end

-- A call that duplicates a deferred argument stores it and binds the name
-- to the new cell. If only one arm of a match has such a call, the arms
-- would disagree about the reference at their join. As upstream, store each
-- of these values before a match with several arms. The result gives, for
-- each block, the values that are stored on entry and those to store at its
-- match. Other duplicates are stored at their definition by shareDeferred.
beforeSplits :: Map LVar Ref -> LFunction -> Map BlockId (Set LVar, [LVar])
beforeSplits forms fn
  | Set.null repeated = Map.empty
  | otherwise = snd (foldl' visit (Map.empty,Map.empty) (blockOrder fn))
  where
    demand = demandOf fn
    blocks = lfnBlocks fn
    computed (Pending kind) = kind /= R.DConst
    computed _ = False
    copies (LBlock ss end) =
      let stmt s@(Invoke (Op name _) args outs) (after,found) =
            let kept = after Set.\\ Set.fromList outs
                twice v = Set.member v kept || length (filter (== v) args) > 1
            in (before s after,if isCall name then Set.fromList (filter twice args) <> found else found)
      in snd (foldr stmt (endLive demand end,Set.empty) ss)
    local = Map.map copies blocks
    repeated = foldMap id local `Set.intersection` Map.keysSet (Map.filter computed forms)
    visit (known,plan) bid = case Map.lookup bid blocks of
      Nothing -> (known,plan)
      Just (LBlock _ end) ->
        let ready = Map.findWithDefault Set.empty bid known
            stored = ready <> (Map.findWithDefault Set.empty bid local `Set.intersection` repeated)
            (targets,late) = case end of
              EndMatch _ _ arms ->
                ( [to | MatchArmL to _ <- arms]
                , if length arms < 2 then Set.empty
                  else (survivors demand arms `Set.intersection` repeated) Set.\\ stored )
              EndGoto to _ -> ([to],Set.empty)
              EndReturn _ -> ([],Set.empty)
            next = foldl' (\m to -> Map.insertWith Set.intersection to (stored <> late) m) known targets
        in (next,Map.insert bid (ready,Set.toAscList late) plan)

prepare :: Map LVar Ref -> Live -> Op -> [LVar] -> [LVar] -> Check [LStatement]
prepare forms shared (Op name _) original args = do
  stores <- forM (zip3 [0 :: Int ..] original args) $ \(index,src,v) -> do
    t <- ty v
    let ref | Set.member src shared = Direct
            | otherwise = Map.findWithDefault (Pending R.DGeneric) src forms
    pure [(v,v) | needsStore name index t ref]
  pack (concat stores)

-- Keep a shared store next to its first dup. Independent immediates,
-- aliases and a fresh EC state do not consume the deferred reference.
atDuplicate :: [LStatement] -> [LStatement]
atDuplicate [] = []
atDuplicate (s@(Invoke (Op "store_temp" _) [v] [dst]):ss)
  | v == dst
  , let independent (Invoke (Op op _) args outs) =
          op `elem` ["dup","const_as_immediate","ec_state_init"] && v `notElem` args && v `notElem` outs
        (skip,rest) = span independent ss
  , Invoke (Op "dup" _) [src] _ : _ <- rest, v == src =
      skip <> (s : atDuplicate rest)
atDuplicate (s:ss) = s : atDuplicate ss

-- A call pushes operands in argument order. Duplicate immediate values
-- just before their own push. For other deferred references a single
-- materialisation suffices and both aliases can refer to that address.
-- Track such aliases only within the current basic block.
pushCopies :: Live -> Live -> [LStatement] -> [LStatement]
pushCopies direct immediate = go direct
  where
    go _ [] = []
    -- The call above may have materialized a previously deferred
    -- value. An ordinary primitive can read that same reference, but
    -- a later call/return still needs its own contiguous argument stack.
    go known (Invoke (Op "store_temp" _) [v] [w] : rest@(Invoke (Op op _) args _ : _))
      | v == w, Set.member v known, Set.notMember v direct, v `elem` args
      , not (isCall op), op `notElem` ["store_temp","circuit_failure_guarantee_verify"] = go known rest
    go known (stmt@(Invoke (Op op _) _ _):rest) | op /= "dup" = stmt : go known rest
    go known code@(stmt:rest) =
      let isDup (Invoke (Op name _) _ _) = name == "dup"
          isStore (Invoke (Op name _) _ _) = name == "store_temp"
          (dups,more) = span isDup code
          (stores,tail') = span isStore more
          copies = Map.fromList [(to,(src,d)) | d@(Invoke _ [src] [_,to]) <- dups]
          push seen store@(Invoke op [input] [out])
            | Just (src,dup@(Invoke dupOp _ _)) <- Map.lookup input copies =
                if Set.member src seen || Set.member src immediate
                then (seen,[dup,store])
                else (Set.insert src seen,[Invoke op [src] [out],Invoke dupOp [out] [out,src]])
          push seen store = (seen,[store])
      in case tail' of
        call@(Invoke (Op name _) _ _) : done
          | isCall name, not (null dups), let pushed = Set.fromList [v | Invoke _ [v] [w] <- stores, v == w],
            Map.keysSet copies `Set.isSubsetOf` pushed ->
              let (next,pieces) = mapAccumL push known stores
              in concat pieces <> (call : go next done)
        _ -> stmt : go known rest

-- Reuse the stack arguments already packed by every predecessor of a
-- join. In a metered program, preserve each block's transfer order.
-- Helpers with no GasBuiltin of their own are charged to their callers.
-- As in KnownStack.compute_on_stack_prefix_size upstream, only a
-- contiguous suffix already in position can satisfy the next push.
-- Reordering predecessors to remove a store changes both branch costs
-- and the budget at which the next withdrawal succeeds.
joinStacks :: Bool -> ((LVar,LVar) -> (Int,LVar)) -> LFunction -> Demand -> Map BlockId ([LVar],[LVar],Int)
joinStacks metered rank fn demand = foldr visit Map.empty (blockOrder fn)
  where
    incoming = Map.fromListWith (<>)
      [(to,[Set.fromList [dst | (dst,src) <- bindings demand to pairs, dst /= src]])
      | LBlock _ (EndGoto to pairs) <- Map.elems (lfnBlocks fn)]
    transparent (Invoke (Op "struct_construct" [Type t]) [] _) = metered && t == unit
    transparent (Invoke (Op "enum_init" _) _ _) = metered
    transparent (Invoke (Op op _) _ _) =
      op `elem` ["disable_ap_tracking","enable_ap_tracking","store_local","const_as_immediate"]
    placementOrder vars args
      | metered =
          let order = sortOn (\v -> rank (v,v)) (Set.toAscList vars)
              suffix = case args of
                firstVar : _ -> dropWhile (/= firstVar) order
                [] -> []
          in (order, if take (length suffix) args == suffix then suffix else [])
      | otherwise =
          let prefix = takeWhile (`Set.member` vars) args
          in (Set.toAscList (vars Set.\\ Set.fromList prefix) <> prefix, prefix)
    visit bid plans = case Map.findWithDefault [] bid incoming of
      -- A consumed array lends its existing stack cells to the snapshot.
      -- Dropping the old handle and wrapping the snapshot as a one-field
      -- Span both preserve AP. Require a unique use at each step before
      -- reusing the incoming argument suffix for the following call.
      vars:rest
        | metered, not (Set.null vars), all (== vars) rest
        , Just (LBlock (Invoke (Op "snapshot_take" [Type container]) [source] [kept,snap]
                        : Invoke (Op "struct_construct" [Type (App "Span" t)]) [field] [wrapper]
                        : Invoke (Op name _) args _ : _) _) <- Map.lookup bid (lfnBlocks fn)
        , isCall name, container == array t, kept == source, field == snap
        , single source, single snap, single wrapper
        , let physical = [if v == wrapper then source else v | v <- args]
              (order,prefix) = placementOrder vars physical
        , source `elem` prefix, Set.size (Set.fromList prefix) == length prefix ->
          Map.insert bid (order,take (length prefix) args,2) plans
      -- A Span is the same two stack cells as its single snapshot field.
      -- Reconstructing the wrapper does not advance AP. Match the incoming
      -- stack against the field, then carry the wrapper's own SSA name to
      -- the return. Reject duplicate uses or any other touch of that suffix.
      vars:rest
        | metered, not (Set.null vars), all (== vars) rest
        , Just (LBlock ss (EndReturn outs)) <- Map.lookup bid (lfnBlocks fn)
        , [(snap,wrapper)] <- [(x,y) | Invoke (Op "struct_construct" [Type (App "Span" t)]) [x] [y] <- ss
                                      , (lvarTy <$> Map.lookup x (lfnVars fn)) == Just (TySnapshot (array t))]
        , single snap, single wrapper, wrapper `elem` outs
        , let physical = [if v == wrapper then snap else v | v <- outs]
              (order,prefix) = placementOrder vars physical
              top = Set.fromList prefix
              harmless (Invoke (Op "struct_construct" _) [x] [y]) | x == snap && y == wrapper = True
              harmless s@(Invoke _ xs ys) = transparent s && all (`Set.notMember` top) (xs <> ys)
        , Set.member snap top, Set.size top == length prefix, all harmless ss ->
          Map.insert bid (order,take (length prefix) outs,length ss) plans
      vars:rest
        | not (Set.null vars) && all (== vars) rest
        , Just (LBlock ss end) <- Map.lookup bid (lfnBlocks fn)
        -- Tuple construction concatenates references without advancing AP.
        -- Only cross it at a metered return. The disjointness test below
        -- rejects any tuple that reads or replaces the packed prefix.
        , let clear (Invoke (Op "struct_construct" [Type (TyTuple _)]) _ _) | EndReturn _ <- end = metered
              clear op = transparent op
              (prologue,body) = span clear ss
        , let args = case (body,end) of
                (Invoke (Op name _) inputs _ : _,_) | isCall name -> inputs
                ([], EndReturn outs) | metered -> outs
                ([], EndGoto to pairs) ->
                  let pending = [(dst,src) | (dst,src) <- bindings demand to pairs, dst /= src]
                  in case Map.lookup to plans of
                    Just (order,_,_) -> [src | dst <- order, Just src <- [lookup dst pending]]
                    Nothing -> map snd (sortOn rank pending)
                _ -> []
        , let (orderToPush,prefix) = placementOrder vars args
        , let top = Set.fromList prefix
        , not (null prefix) && Set.size top == length prefix
        , all (\(Invoke _ inputs outs) -> all (`Set.notMember` top) (inputs <> outs)) prologue ->
          Map.insert bid (orderToPush,prefix,length prologue) plans
      _ -> plans
    single = (== 1) . useCount fn

-- CircuitElement and tuples of elements are copyable selectors whose
-- only information is in their type. Erase dead constructions after
-- lowering their arguments. Never erase the production or consumption
-- of a circuit guarantee, the descriptor, or an evaluation.
eraseSelectors :: LFunction -> LFunction
eraseSelectors fn = fn {lfnBlocks = Map.map trim (lfnBlocks fn)}
  where
    phantom (App "CircuitElement" _) = True
    phantom (TyTuple xs) = not (null xs) && all phantom xs
    phantom _ = False
    demand = demandOf fn
    trim (LBlock ss end) =
      let keep stmt@(Invoke (Op "struct_construct" [Type t]) _ [v]) rest@(need,_)
            | phantom t, v `Set.notMember` need = rest
            | otherwise = retain stmt rest
          keep stmt rest = retain stmt rest
          retain stmt (need,kept) = (before stmt need,stmt : kept)
      in LBlock (snd (foldr keep (endLive demand end,[]) ss)) end

linearise :: Bool -> Program -> [LFunction] -> Either FrontError [LFunction]
linearise metered prog fns = do
  let unknown = unknownCalls fns
      schedule raw =
        let unpacked = eraseSelectors (forwardProducts prog (unpackResults raw))
            arrays = shareSpans prog (foldPrivateArrays prog (boxedProjection (foldBoxes unpacked)))
            reduced = delayProjections prog (shareProducts prog (foldIdentities arrays))
            (wanted,across) = needsTracking unknown reduced
            compact = placement False unknown wanted reduced
            extended = placement True unknown wanted reduced
            spills (region,_) = locals unknown region reduced (demandOf reduced)
            -- Extending through later joins can introduce additional
            -- alignment holes. Do it only to remove an actual spill.
            (tracked,scheduled)
              | Just placed <- trackUses unknown across reduced
              , spills placed `Set.isSubsetOf` spills compact = placed
              | not (Set.null wanted), not (Set.null (spills compact))
              , spills extended `Set.isProperSubsetOf` spills compact = extended
              | otherwise = compact
        in insertLocals prog unknown tracked scheduled
      ready = map schedule fns
  signatures <- referenceInfo (LProgram (progTypes prog) ready)
  let check fn =
        let annotate (FrontError code sp msg) = FrontError code sp (nameText (lfnName fn) <> ": " <> msg)
        in first annotate (lineariseFn metered prog signatures (shareDeferred signatures fn))
  traverse check ready

transferRank :: LFunction -> (LVar,LVar) -> (Int,LVar)
transferRank fn =
  let paramTypes = [lvarTy info | v <- lfnParams fn, Just info <- [Map.lookup v (lfnVars fn)]]
      builtins = ["RangeCheck","RangeCheck96","Bitwise","EcOp","SegmentArena","GasBuiltin",
                  "Pedersen","Poseidon","AddMod","MulMod","System"]
  in \(dst,_) -> case Map.lookup dst (lfnVars fn) of
       Just info | let t = lvarTy info, nameOf t `elem` builtins
                 , Just i <- elemIndex t paramTypes -> (i,dst)
       _ -> (length paramTypes,dst)

lineariseFn :: Bool -> Program -> RefTable -> LFunction -> Either FrontError LFunction
lineariseFn metered prog signatures fn = do
  let d = demandOf fn
      counts = useCount fn
      joins = joinStacks metered stackRank fn d
      forms = referenceForms signatures fn
      dropIndices = Map.map (Map.fromList . flip zip [0 :: Int ..]) (fst (demandOrder (const False) stackRank fn))
      stackRank = transferRank fn
      direct = Map.keysSet (Map.filter (`elem` [Direct,Members]) forms)
      splits = beforeSplits forms fn
      immediate = Map.keysSet (Map.filter (== Pending R.DConst) forms)
      incoming = Map.fromList ((lfnEntry fn, (Set.empty, Set.fromList (lfnParams fn))) :
        [(to, (Set.fromList outs, survivors d arms))
        | LBlock _ (EndMatch _ _ arms) <- Map.elems (lfnBlocks fn), MatchArmL to outs <- arms])
      block bid (LBlock ss end) = do
        let required = live d bid
            (outputs,carried) = Map.findWithDefault (Set.empty,required) bid incoming
            afters = drop 1 (scanr before (endLive d end) ss)
            (settled,late) = Map.findWithDefault (Set.empty,[]) bid splits
            formsHere = Map.fromSet (const Direct) settled <> forms
        dead <- case end of
          EndMatch (Op "unsafe_panic" _) _ [] -> pure []
          _ -> do
            let priority = Map.findWithDefault Map.empty bid dropIndices
                rank (Invoke _ [v] _) = Map.findWithDefault maxBound v priority
                rank _ = maxBound
            sortOn rank <$> destruct prog ((outputs <> carried) Set.\\ required)
        let -- Immediate constants leave the most recent packed return in place.
            previous = scanl prior Nothing ss
            prior p (Invoke (Op "const_as_immediate" _) _ _) = p
            prior p (Invoke (Op "struct_construct" _) [] _) = p
            prior _ stmt = Just stmt
            sharedBoxes = Set.fromList
              [v | Invoke (Op "local_into_box" _) _ [v] <- ss, counts v > 1, Set.notMember v direct]
            firstUse ready (prev,stmt@(Invoke _ args _),after) =
              let new = (Set.fromList args `Set.intersection` sharedBoxes) Set.\\ ready
              in (ready <> new,(prev,stmt,after,Set.toAscList new))
            (_,steps) = mapAccumL firstUse Set.empty (zip3 previous ss afters)
        body <- fmap concat $ forM (zip [0..] steps) $ \(pos,(prev,Invoke op args outs,after,new)) -> do
          materialise <- pack (zip new new)
          let remaining = case op of
                Op "snapshot_take" [Type receiver] | copyable prog receiver -> after
                _ -> after Set.\\ Set.fromList outs
          (dups, values) <- consume prog remaining args
          prefix <- case (prev,op) of
            (_,Op name _)
              | isCall name, Just (_,stack,firstCall) <- Map.lookup bid joins, pos == firstCall,
                take (length stack) values == stack ->
                  let rest = drop (length stack) values in pack (zip rest rest)
            (Just (Invoke (Op previousOp _) _ returned),Op name _)
              | isCall name, isCall previousOp || previousOp `elem` ["into_box","const_as_box"]
              , take (length returned) values == returned ->
                  let rest = drop (length returned) values in pack (zip rest rest)
            _ -> prepare formsHere sharedBoxes op args values
          case (op, args, outs) of
            -- A Copy receiver with other uses can lend a duplicate.
            -- Assign the unused receiver its own SSA name in both
            -- cases. A live linear receiver must retain the original.
            (Op "snapshot_take" [Type receiver], [v], [w,snap])
              | v == w, Set.notMember v after || copyable prog receiver -> do
                  variables <- get
                  let preserved = LVar (nextId variables)
                  info <- varInfo v
                  put (Map.insert preserved info variables)
                  drops <- destruct prog (Set.fromList [preserved,snap] Set.\\ after)
                  pure (materialise <> dups <> prefix <> [Invoke op values [preserved,snap]] <> drops)
            (Op "struct_construct" [Type t], [], [v]) | t == unit && Set.notMember v after -> pure []
            (Op "const_as_immediate" _, [], [v]) | Set.notMember v after -> do
              _ <- destruct prog (Set.singleton v)
              pure []
            _ -> do
              drops <- destruct prog (Set.fromList outs Set.\\ after)
              pure (materialise <> dups <> prefix <> [Invoke op values outs] <> drops)
        (suffix, end') <- case end of
          EndReturn args -> do
            (dups, values) <- consume prog Set.empty args
            let onStack = case foldl' prior Nothing ss of
                  Just (Invoke (Op previousOp _) _ returned) ->
                    (isCall previousOp || previousOp `elem` ["into_box","const_as_box"]) && returned == values
                  _ -> False
                packed = case Map.lookup bid joins of
                  Just (_,stack,position) | position == length ss, take (length stack) values == stack -> length stack
                  _ -> 0
            stores <- if onStack then pure [] else pack (drop packed (zip values values))
            pure (dups <> stores, EndReturn values)
          EndMatch op args arms -> do
            (dups, values) <- consume prog (survivors d arms) args
            stores <- prepare formsHere Set.empty op args values
            kept <- pack (zip late late)
            pure (dups <> stores <> kept, EndMatch op values arms)
          EndGoto to pairs -> do
            let (unchanged, pending) = foldl' split (Set.empty, []) (bindings d to pairs)
                changed = case Map.lookup to joins of
                  Nothing -> sortOn stackRank pending
                  Just (order,_,_) -> [(dst,src) | dst <- order, Just src <- [lookup dst pending]]
                split (keep, pushed) pair@(dst, src)
                  | dst == src = (Set.insert dst keep, pushed)
                  | otherwise = (keep, pair : pushed)
            (dups, values) <- consume prog unchanged (map snd changed)
            let placed = case Map.lookup bid joins of
                  Just (_,stack,position) | position == length ss, take (length stack) values == stack -> length stack
                  _ -> 0
                (reused,fresh) = splitAt placed (zip (map fst changed) values)
            aliases <- forM reused $ \(dst,src) -> do
              t <- ty src
              pure (Invoke (typed "rename" t) [src] [dst])
            pushes <- pack fresh
            let stores = aliases <> pushes
            pure (dups <> stores, EndGoto to [])
        let (pre,rest) = span (\(Invoke (Op key _) _ _) -> key == "disable_ap_tracking") body
            generated = pre <> dead <> pushCopies (direct <> settled) immediate rest <> suffix
        pure (LBlock (atDuplicate (postponeLocals generated)) end')
  (bs, vs) <- runStateT (Map.traverseWithKey block (lfnBlocks fn)) (lfnVars fn)
  pure fn {lfnBlocks = bs, lfnVars = vs}
