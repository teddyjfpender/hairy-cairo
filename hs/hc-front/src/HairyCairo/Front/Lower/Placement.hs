{-# LANGUAGE PatternSynonyms #-}

-- | Scheduling and AP tracking for Sierra. Cairo calls do not all invalidate
-- ap-relative values. A function has an unknown change if it is recursive,
-- invokes a non-static primitive, or reaches another such function.
module HairyCairo.Front.Lower.Placement
  ( unknownCalls, unstable, placement, trackUses, delayStores, postponeLocals, joinTails, threadProducts, threadEnums
  ) where

import Control.Monad (guard)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (find, foldl', nub, sort, sortOn, transpose)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core (Program, QualName (..), Ty (..))
import HairyCairo.Front.Types (pattern App, array, bool, copyable, droppable, nameOf, rc)
import HairyCairo.Front.Lower.IR

-- | A product which is immediately split again at a join can pass its
-- fields independently. Keep arbitrary user structs and linear products
-- unchanged, since destroying their fields must preserve ownership checks.
threadProducts :: Program -> LFunction -> LFunction
threadProducts prog fn = foldr visit fn (blockOrder fn)
  where
    visit target current
      | Just (LBlock (Invoke (Op "struct_deconstruct" [Type t@(TyTuple _)]) [productId] fields : rest) end) <-
          Map.lookup target blocks
      , copyable prog t && droppable prog t
      , let count = useCount current
            sources = [(bid,ss,edges) | (bid,LBlock ss (EndGoto dest edges)) <- Map.toList blocks, dest == target]
            unpack (bid,ss,edges) = do
              (Invoke (Op "struct_construct" [Type u]) args [v] : prefix) <- pure (reverse ss)
              guard (u == t && lookup productId edges == Just v && count v == 1 && length args == length fields)
              let new = zip fields args <> filter ((/= productId) . fst) edges
              pure (bid,LBlock (reverse prefix) (EndGoto target new))
      , not (null sources), count productId == 1, Just arrivals <- traverse unpack sources =
          current {lfnBlocks = Map.insert target (LBlock rest end) (Map.fromList arrivals <> blocks)}
      | Just updated <- joinedAppend prog target current = updated
      | otherwise = current
      where blocks = lfnBlocks current

-- An immutable array literal can have a checked computation between
-- appends. If only one arm consumes the extended array, the preceding
-- append belongs on that arm too. Transfer a joined record field by
-- field and rebuild it at the append. This preserves each incoming
-- alignment and the separate materialization cost of the record.
--
-- Require single use of the input array, output array and joined value.
-- The other path must be able to drop every input. No append can pass a
-- snapshot, syscall, destructor, gas operation or function taking an
-- affine value. The computation between appends still executes once.
joinedAppend :: Program -> BlockId -> LFunction -> Maybe LFunction
joinedAppend prog join fn = do
  LBlock ss end@(EndMatch _ _ arms) <- Map.lookup join blocks
  let (first,tail') = break isAppend ss
  append@(Invoke (Op "array_append" [Type t]) [before,item] [after]) : rest <- pure tail'
  guard (all pureStep rest && count before == 1 && count after == 1 && count item == 1)
  guard (reusable t && droppable prog (array t))
  [to] <- pure [target | MatchArmL target _ <- arms, Just (LBlock body _) <- [Map.lookup target blocks],
                         Invoke (Op "array_append" _) (v:_) _ <- body, v == after]
  let inputs = [(bid,body,edges) | (bid,LBlock body (EndGoto target edges)) <- Map.toList blocks,
                                  target == join]
      takeFields (bid,body,edges) = do
        Invoke (Op "struct_construct" [Type u]) fields [v] : previous <- pure (reverse body)
        guard (u == t && lookup item edges == Just v && count v == 1 && length fields >= 2)
        info <- traverse (`Map.lookup` vars) fields
        guard (all (reusable . lvarTy) info)
        pure (bid,reverse previous,filter ((/= item) . fst) edges,fields,info)
  arrivals@((_,_,_,_,types):_:_) <- traverse takeFields inputs
  guard (all (\(_,_,_,_,info) -> map lvarTy info == map lvarTy types) arrivals)
  (LVar lastId,_) <- Map.lookupMax vars
  let ids = take (length types) (map LVar [lastId+1..])
      route (bid,body,edges,fields,_) = (bid,LBlock body (EndGoto join (zip ids fields <> edges)))
      prepend (LBlock body exit) =
        LBlock (Invoke (typed "struct_construct" t) ids [item] : append : body) exit
      changed = Map.adjust prepend to (Map.insert join (LBlock (first <> rest) end) blocks)
  pure fn {lfnVars = Map.fromList (zip ids types) <> vars,
           lfnBlocks = Map.fromList (map route arrivals) <> changed}
  where
    blocks = lfnBlocks fn
    vars = lfnVars fn
    count = useCount fn
    reusable t = copyable prog t && droppable prog t
    isAppend (Invoke (Op name _) _ _) = name == "array_append"
    ordinary v = maybe False (\i -> lvarTy i == rc || reusable (lvarTy i)) (Map.lookup v vars)
    pureStep (Invoke (Op name _) args outs) =
      name `elem` ["const_as_immediate","struct_construct","struct_deconstruct","function_call","rename"]
      && all ordinary (args <> outs)

-- A continuation whose entire work is returning its parameters can
-- return directly from each predecessor. Apply the incoming parallel
-- assignment to all outputs, including implicit and mutable parameters.
directReturns :: LFunction -> LFunction
directReturns fn = fn {lfnBlocks = Map.map route (Map.withoutKeys blocks (Map.keysSet tails))}
  where
    blocks = lfnBlocks fn
    owned = Set.fromList (lfnEntry fn : [bid | LBlock _ (EndMatch _ _ arms) <- Map.elems blocks,
                                            MatchArmL bid _ <- arms])
    tails = Map.fromList [(bid,xs) | (bid,LBlock [] (EndReturn xs)) <- Map.toList blocks,
                                   Set.notMember bid owned]
    route (LBlock ss (EndGoto bid pairs)) | Just xs <- Map.lookup bid tails =
      LBlock ss (EndReturn [maybe x id (lookup x pairs) | x <- xs])
    route b = b

-- A nested match can relay an enum through several empty joins before
-- inspecting its tag. Compose the parallel transfers on each incoming
-- edge so the value is packed once. A target used as a libfunc arm must
-- remain in place because it owns the libfunc's outputs.
collapseRelays :: Set BlockId -> LFunction -> LFunction
collapseRelays original fn = foldr visit fn (blockOrder fn)
  where
    arms = Set.fromList [to | LBlock _ (EndMatch _ _ cases) <- Map.elems (lfnBlocks fn),
                              MatchArmL to _ <- cases]
    canForward (LBlock [] (EndMatch (Op op _) _ _)) = op `elem` ["enum_match","ec_point_is_zero"]
    -- A bounded lookup can join a prefix of its table first, then pass
    -- through an otherwise empty relay to the arithmetic continuation.
    -- Compose the edges, including the corresponding range-check input.
    canForward (LBlock ss (EndReturn _)) | all boundedOp ss && any division ss = True
    canForward (LBlock ss (EndReturn outs)) =
      hashTail ss || emptyVariant ss outs
    canForward _ = False
    -- Compose only the extra relay introduced by merging return tails.
    -- A pre-existing loop join can still need its own remapping.
    recursive (LBlock ss (EndReturn outs)) = selfTail fn ss outs
    recursive _ = False
    boundedOp (Invoke (Op op [Type (TyTuple _)]) _ _) =
      op `elem` ["struct_construct","struct_deconstruct"]
    boundedOp (Invoke (Op op _) _ _) =
      op `elem` ["const_as_immediate","bounded_int_div_rem","bounded_int_add",
                 "bounded_int_sub","bounded_int_mul","upcast"]
    division (Invoke (Op op _) _ _) = op == "bounded_int_div_rem"
    visit bid current
      | bid /= lfnEntry fn, Set.notMember bid arms
      , Just (LBlock [] (EndGoto next outgoing)) <- Map.lookup bid blocks
      , Just targetBlock <- Map.lookup next blocks
      , canForward targetBlock || (next `Set.notMember` original && recursive targetBlock) =
          let count = useCount current
              used v = count v > length [() | (_,w) <- outgoing, v == w]
              edge (LBlock ss (EndGoto target incoming)) | target == bid =
                let apply v = maybe v id (lookup v incoming)
                    mapped = [(dst,apply src) | (dst,src) <- outgoing]
                    live = [p | p@(v,_) <- incoming, used v, v `notElem` map fst mapped]
                in LBlock ss (EndGoto next (mapped <> live))
              edge b = b
          in current {lfnBlocks = Map.map edge (Map.delete bid blocks)}
      | otherwise = current
      where blocks = lfnBlocks current

-- | Thread a known variant through a match on a freshly joined enum.
-- Each variant must arrive from exactly one predecessor and its payload
-- must be consumed only by that constructor. This avoids duplicating
-- branch bodies or concealing an illegal reuse of a linear value. Tail
-- calls, early returns and nested matches remain in their original arms.
threadEnums :: LFunction -> LFunction
threadEnums raw =
  let fn = collapseRelays (Map.keysSet (lfnBlocks raw)) (directReturns raw)
      fused = foldr visit fn (blockOrder fn)
      blocks = lfnBlocks fused
      parents = Map.fromListWith (<>) [(to,[src]) | (src,LBlock _ (EndGoto to _)) <- Map.toList blocks]
      normalize bs to = case Map.lookup to parents of
        Nothing -> bs
        Just preds -> combine to preds bs
  in fused {lfnBlocks = foldl' normalize blocks (blockOrder fused)}
  where
    visit join current
      -- init_circuit_data always supplies an accumulator. Eliminate
      -- only the immediately consumed More wrapper. A later add can
      -- finish the circuit and its Done branch must still be checked.
      | Just (LBlock ss (EndMatch (Op "enum_match" [Type t]) [tag] [_,MatchArmL more [v]]))
          <- Map.lookup join blocks
      , App "AddInputResult" c <- t
      , Invoke (Op "enum_init" [Type u,Value 1]) [acc] [w] : prefix <- reverse ss
      , Invoke (Op "init_circuit_data" [Type d]) _ [_,out] : _ <- prefix
      , t == u, c == d, w == tag, out == acc, useCount current w == 1
      , useCount current acc == 1 =
          let routed = current {lfnBlocks = transfer blocks (join,reverse prefix,more,Map.singleton v acc)}
          in routed {lfnBlocks = Map.restrictKeys (lfnBlocks routed) (Set.fromList (blockOrder routed))}
      | Just (LBlock [] (EndMatch (Op "enum_match" [Type t]) [tag] arms)) <- Map.lookup join blocks
      , not (null arms)
      , let count = useCount current
            sources = [(bid,ss,edges) | (bid,LBlock ss (EndGoto dest edges)) <- Map.toList blocks, dest == join]
            select (bid,ss,edges) = do
              (Invoke (Op "enum_init" [Type u,Value k]) [payload] [v] : prefix) <- pure (reverse ss)
              guard (u == t && lookup tag edges == Just v && count v == 1 && count payload == 1)
              MatchArmL to [param] <- lookup k (zip [0..] arms)
              let aliases = Map.insert param payload (Map.delete tag (Map.fromList edges))
              pure (k,(bid,reverse prefix,to,aliases))
      , count tag == 1, Just routes <- traverse select sources
      , sort (map fst routes) == [0 .. toInteger (length arms)-1] =
          current {lfnBlocks = foldl' transfer (Map.delete join blocks) (map snd routes)}
      | otherwise = current
      where blocks = lfnBlocks current
    -- If every incoming edge supplies the same value, keep the original
    -- reference through the join. Otherwise a nested split would push that
    -- value at its inner join while a sibling pushes it at the outer one.
    combine target preds blocks =
      let incoming = [Map.fromList pairs | bid <- preds, Just (LBlock _ (EndGoto _ pairs)) <- [Map.lookup bid blocks]]
          common = case incoming of
            first : others -> Map.filterWithKey (\k v -> k /= v && all ((== Just v) . Map.lookup k) others) first
            [] -> Map.empty
          strip (LBlock ss (EndGoto to pairs)) = LBlock ss (EndGoto to [(d,s) | (d,s) <- pairs, Map.notMember d common])
          strip b = b
          reduced = foldl' (flip (Map.adjust strip)) blocks preds
      in if Map.null common then blocks else forward common reduced target
    forward aliases =
      let value v = Map.findWithDefault v v aliases
          -- snapshot_take preserves its linear receiver under the input
          -- ID. Forward that output together with the input, otherwise
          -- the next use of the receiver looks like a second consumption.
          -- All fresh outputs retain their own identities.
          subst (Invoke op inputs outs) =
            Invoke op (map value inputs) [if v `elem` inputs then value v else v | v <- outs]
          -- A match owns its child blocks. At the next shared continuation
          -- pass through the still-live aliases as parallel assignments.
          -- Demand analysis removes the unused ones before stack placement.
          descend acc block = case Map.lookup block acc of
            Nothing -> acc
            Just (LBlock ss end) ->
              let update end' = Map.insert block (LBlock (map subst ss) end') acc
              in case end of
                EndReturn xs -> update (EndReturn (map value xs))
                EndMatch op xs targets ->
                  let next = update (EndMatch op (map value xs) targets)
                  in foldl' descend next [to | MatchArmL to _ <- targets]
                EndGoto to pairs ->
                  let mapped = [(dst,value src) | (dst,src) <- pairs]
                      carried = Map.withoutKeys aliases (Set.fromList (map fst pairs))
                  in update (EndGoto to (mapped <> Map.toList carried))
      in descend
    transfer blocks (bid,prefix,start,aliases) =
      let changed = forward aliases blocks start
      in case Map.lookup start changed of
        Just (LBlock ss end) -> Map.insert bid (LBlock (prefix <> ss) end) (Map.delete start changed)
        Nothing -> blocks

-- A terminal hash can receive the selected arguments from multiple
-- comparison edges. This also works for identical panic-time cleanups.
-- Check every operand, result and free variable type after renaming.
hashTail :: [LStatement] -> Bool
hashTail [Invoke (Op n _) _ _] = n `elem` ["pedersen","hades_permutation"]
hashTail _ = False

-- Share a recursive tail only when it forwards the entire return ABI
-- unchanged. This includes every builtin and mutable parameter.
selfTail :: LFunction -> [LStatement] -> [LVar] -> Bool
selfTail fn [Invoke (Op "function_call" [UserFn q]) _ results] outs =
  lfnName fn == q && results == outs
selfTail _ _ _ = False

-- A group of failed checked operations can all return the same None
-- constructor. Merge only genuinely empty payloads. Distinct partially
-- evaluated fields and cleanup operations stay on their own paths.
emptyVariant :: [LStatement] -> [LVar] -> Bool
emptyVariant (Invoke (Op "struct_construct" [Type (TyTuple [])]) [] [payload] :
              Invoke (Op "enum_init" [Type t,Value variant]) [inner] [tag] : rest) outs =
  inner == payload && case rest of
    [] -> take 1 (reverse outs) == [tag]
    [Invoke (Op "struct_construct" [Type (TyTuple _)]) args [tuple],
     Invoke (Op "enum_init" [Type (App "PanicResult" _),Value 0]) [arg] [res]] ->
      -- A pure predicate may return the identical bool on several
      -- short-circuit edges. The merge key includes the tag itself,
      -- and the singleton test excludes all other return values.
      ((nameOf t == "Option" && variant == 1 && take 1 (reverse args) == [tag])
       || (t == bool && args == [tag]))
      && tuple == arg && take 1 (reverse outs) == [res]
    _ -> False
-- Failed readers return their updated span along with None. Only merge
-- matching ref layouts, keeping the actual cursor on each incoming edge.
emptyVariant (Invoke (Op "struct_construct" [Type (App "Span" _)]) [_] [cursor] : rest) outs =
  cursor `elem` resultFields rest outs && emptyVariant rest outs
emptyVariant _ _ = False

resultFields :: [LStatement] -> [LVar] -> [LVar]
resultFields ss outs = case reverse ss of
  Invoke (Op "enum_init" [Type (App "PanicResult" _),Value 0]) [arg] [res] :
    Invoke (Op "struct_construct" [Type (TyTuple _)]) args [tuple] : _
    | tuple == arg && take 1 (reverse outs) == [res] -> args
  _ -> outs

-- A failed cursor read can stop on the pop itself, or on a conversion of
-- the word it just popped. Both paths return None and the precise snapshot
-- reached on that path. Put the Span wrapper at the return on both paths,
-- so the common tail can take the snapshot as a block argument. Only the
-- copyable, immutable view is moved. No read or conversion is repeated.
normalizeFailures :: LFunction -> LFunction
normalizeFailures fn = case failures of
  _ : _ : _ -> foldl' prepare fn failures
  _ -> fn
  where
    blocks = lfnBlocks fn
    uses = useCount fn
    -- A removed Option match may leave its zero-width None payload.
    -- It is invisible to any successor once its only use was removed.
    unused (Invoke (Op "struct_construct" [Type (TyTuple [])]) [] [v]) = uses v == 0
    unused _ = False
    returnsSpan v = case lvarTy <$> Map.lookup v (lfnVars fn) of
      Just (App "Span" _) -> True
      _ -> False
    absent (Invoke (Op "enum_init" [Type (App "Option" _),Value 1]) _ _) = True
    absent _ = False
    failures = [(bid,LBlock ss (EndReturn outs)) | (bid,LBlock raw (EndReturn outs)) <- Map.toList blocks
                                                , let ss = filter (not . unused) raw, emptyVariant ss outs
                                                , any absent ss, any returnsSpan (resultFields ss outs)]
    spans = Map.fromList
      [(v,(op,snap)) | LBlock ss _ <- Map.elems blocks
                     , Invoke op@(Op "struct_construct" [Type (App "Span" t)]) [snap] [v] <- ss
                     , fmap lvarTy (Map.lookup snap (lfnVars fn)) == Just (TySnapshot (array t))]
    prepare current (bid,LBlock ss (EndReturn outs)) =
        let insert body vs vars = current
              {lfnBlocks = Map.insert bid (LBlock body (EndReturn vs)) (lfnBlocks current),
               lfnVars = vars}
            vars0 = lfnVars current
        in case [(v,op,snap) | v <- resultFields ss outs, Just (op,snap) <- [Map.lookup v spans]] of
             [(v,op,snap)]
               | all (\(Invoke _ _ defs) -> v `notElem` defs) ss
               , Just info <- Map.lookup v vars0
               , Just (LVar n,_) <- Map.lookupMax vars0 ->
                 let fresh = LVar (n+1)
                     subst x = if x == v then fresh else x
                     body = Invoke op [snap] [fresh] :
                            [Invoke prim (map subst args) defs | Invoke prim args defs <- ss]
                 in insert body (map subst outs) (Map.insert fresh info vars0)
             _ -> insert ss outs vars0
    prepare current _ = current

-- Several checks of one word can fail with exactly the same cursor and
-- different range-check pointers. Join the changed pointers first. This
-- avoids pushing the identical two-cell snapshot on every failure before
-- the common None continuation. The shared cursor is the same SSA name
-- on every incoming edge, not simply a span with the same element type.
groupCursors :: LFunction -> LFunction
groupCursors fn = foldl' bundle fn (Map.toList groups)
  where
    blocks = lfnBlocks fn
    readers = Map.fromList
      [(to,cursor) | (to,LBlock ss (EndReturn outs)) <- Map.toList blocks, emptyVariant ss outs
                   , Invoke (Op "struct_construct" [Type (App "Span" _)]) [cursor] [_] : _ <- [ss]]
    groups = Map.fromListWith (<>)
      [((to,snap),[(bid,pairs)]) | (bid,LBlock [] (EndGoto to pairs)) <- Map.toList blocks
                                , Just cursor <- [Map.lookup to readers], Just snap <- [lookup cursor pairs]]
    bundle current ((to,_),edges@((_,first):_:_))
      | let vars = lfnVars current
            body = lfnBlocks current
            dests = map fst first
      , all ((== dests) . map fst . snd) edges
      , Just (BlockId n,_) <- Map.lookupMax body
      , Just (LVar m,_) <- Map.lookupMax vars
      , let varying = [(dst,v) | (dst,v) <- first, any ((/= Just v) . lookup dst . snd) edges]
      , not (null varying) =
          let join = BlockId (n+1)
              fresh = Map.fromList (zip (map fst varying) (map LVar [m+1..]))
              info = Map.fromList [(v,i) | (dst,v) <- Map.toList fresh, Just i <- [Map.lookup dst vars]]
              inner = LBlock [] (EndGoto to [(dst,Map.findWithDefault src dst fresh) | (dst,src) <- first])
              redirect pairs = LBlock [] (EndGoto join
                [(v,src) | (dst,src) <- pairs, Just v <- [Map.lookup dst fresh]])
              jumps = Map.fromList [(bid,redirect pairs) | (bid,pairs) <- edges]
          in current {lfnVars = vars <> info, lfnBlocks = Map.insert join inner (jumps <> body)}
    bundle current _ = current

-- A dictionary dead on both sides of a comparison is destroyed at
-- its last use. Doing this before redeposit placement gives the two
-- outcomes the same pre-comparison wallet and just one squash call.
-- Only cross a total unsigned comparison with an unused difference.
-- Both arm continuations must return directly and use the three updated
-- builtins only in their return tuples.
finishDictionaries :: LFunction -> LFunction
finishDictionaries fn = fn {lfnBlocks = foldl' visit (lfnBlocks fn) (blockOrder fn)}
  where
    uses = useCount fn
    visit blocks bid = maybe blocks id $ do
      LBlock body (EndMatch op@(Op name _) [check,x,y] arms@[_,_]) <- Map.lookup bid blocks
      guard (name `elem` ["u8_overflowing_sub","u16_overflowing_sub","u32_overflowing_sub",
                          "u64_overflowing_sub","u128_overflowing_sub"])
      let branch (MatchArmL to [branchRc,difference]) = do
            guard (uses difference == 0 && uses branchRc == 1)
            LBlock stmts (EndReturn outs) <- Map.lookup to blocks
            let (literals,next) = span literal stmts
            Invoke call@(Op "function_call" [UserFn (QualName ["core","dict","Felt252DictImpl",_,"squash"])])
              [input,arena,wallet,dictionary] results@[r,a,g,s] : remaining <- pure next
            guard (input == branchRc && uses s == 0 && all (`elem` outs) [r,a,g])
            guard (all (\(Invoke _ args _) -> all (`notElem` results) args) remaining)
            let rewrite [_,arenaOut,gasOut,_] =
                  let ids = [(r,branchRc),(a,arenaOut),(g,gasOut)]
                      apply v = maybe v id (lookup v ids)
                  in (to,LBlock (literals <> remaining) (EndReturn (map apply outs)))
                rewrite _ = (to,LBlock stmts (EndReturn outs))
            pure ((call,[check,arena,wallet,dictionary]),results,rewrite)
          branch _ = Nothing
          literal (Invoke (Op "const_as_immediate" _) [] [_]) = True
          literal _ = False
      [((call,args),results@(newCheck:_),first), (other,_,second)] <- traverse branch arms
      guard ((call,args) == other)
      let start = LBlock (body <> [Invoke call args results]) (EndMatch op [newCheck,x,y] arms)
      pure (Map.fromList [(bid,start),first results,second results] <> blocks)

joinTails :: LFunction -> LFunction
joinTails raw = groupCursors (collapseRelays (Map.keysSet (lfnBlocks fn)) (foldl' merge fn (Map.elems groups)))
  where
    fn = normalizeFailures (finishDictionaries raw)
    groups = Map.fromListWith (<>)
      [ (shape,[(bid,ss,outs,inputs)])
      | (bid,LBlock ss (EndReturn outs)) <- Map.toList (lfnBlocks fn)
      , hashTail ss || emptyVariant ss outs || selfTail fn ss outs || panicTail ss outs || forwardedPanic ss outs
      , let defined = Set.fromList (concat [vs | Invoke _ _ vs <- ss])
            argsUsed = concat [vs | Invoke _ vs _ <- ss]
            used = nub (if emptyVariant ss outs then outs <> argsUsed else argsUsed <> outs)
            inputs = filter (`Set.notMember` defined) used
            ids = Map.fromList (zip (inputs <> concat [vs | Invoke _ _ vs <- ss]) [0 :: Int ..])
            index v = Map.lookup v ids
            shape = ([lvarTy <$> Map.lookup v (lfnVars fn) | v <- inputs],
                     [(op,map index args,map index results) | Invoke op args results <- ss], map index outs)]
    panicTail (Invoke (Op "function_call" _) [] [payload] : rest) outs
      | Invoke (Op "enum_init" [Type _,Value 1]) [inner] [tagged] : cleanup <- reverse rest
      , inner == payload, lastReturn : _ <- reverse outs, lastReturn == tagged =
          all destructor cleanup
    panicTail _ _ = False
    -- Distinct panicking calls may forward their error payload through
    -- identical destructors. Share only the complete failure continuation.
    -- The incoming dictionary, gas, builtins and panic payload are all
    -- independently mapped in the typed shape and carried by the edge.
    forwardedPanic ss outs
      | Invoke (Op "enum_init" [Type resultTy,Value 1]) [_] [tagged] : cleanup <- reverse ss
      , nameOf resultTy == "PanicResult", not (null cleanup), all destructor cleanup
      , lastReturn : _ <- reverse outs = lastReturn == tagged
    forwardedPanic _ _ = False
    destructor (Invoke (Op "function_call" [UserFn q]) _ _) =
      case q of
        QualName ["core","dict","Felt252DictImpl",_,"squash"] -> True
        _ -> False
    destructor _ = False
    merge current arms@((_,ss,outs,inputs):_:_) =
      let oldVars = lfnVars current
          oldBlocks = lfnBlocks current
          target = case Map.lookupMax oldBlocks of
            Just (BlockId n,_) -> BlockId (n+1)
            Nothing -> BlockId 0
          next = case Map.lookupMax oldVars of
            Just (LVar n,_) -> n+1
            Nothing -> 0
          columns = transpose [vs | (_,_,_,vs) <- arms]
          dests = [if all (== x) xs then x else LVar i | (x:xs,i) <- zip columns [next..]]
          info = Map.fromList [(dst,v) | (x:_,dst) <- zip columns dests, dst /= x
                                           , Just v <- [Map.lookup x oldVars]]
          edge args = EndGoto target [(dst,src) | (dst,src) <- zip dests args, dst /= src]
          jumps = Map.fromList [(bid,LBlock [] (edge vs)) | (bid,_,_,vs) <- arms]
          names = Map.fromList (zip inputs dests)
          value v = Map.findWithDefault v v names
          statements = [Invoke op (map value args) results | Invoke op args results <- ss]
          shared = LBlock statements (EndReturn (map value outs))
      in current {lfnVars = oldVars <> info, lfnBlocks = Map.insert target shared (jumps <> oldBlocks)}
    merge current _ = current

type Unknown = Set QualName

unknownCalls :: [LFunction] -> Unknown
unknownCalls fs =
  let code fn = concatMap lblockStmts (lfnBlocks fn)
      direct = Set.fromList [lfnName f | f <- fs, any (unstable Set.empty) (code f)]
      nodes = [(lfnName f, lfnName f, [q | Invoke (Op _ [UserFn q]) _ _ <- code f]) | f <- fs]
      loops = Set.fromList [q | CyclicSCC qs <- stronglyConnComp nodes, q <- qs]
      close old =
        let new = old <> Set.fromList [q | (_,q,edges) <- nodes, any (`Set.member` old) edges]
        in if new == old then old else close new
  in close (direct <> loops)

unstable :: Unknown -> LStatement -> Bool
unstable unknown (Invoke op _ _) = case op of
  Op _ [UserFn q] -> Set.member q unknown
  Op n _ -> n `elem` ["felt252_dict_squash", "revoke_ap_tracking"]

-- Sink pure, deferred references to their first use within a block. Moving an
-- instruction across a redefinition would change its operand, even for a
-- snapshot_take that keeps the original variable name. Local stores have an
-- additional barrier at calls with an unknown AP change.
delay :: (LStatement -> Bool) -> (LStatement -> Bool) -> [LStatement] -> [LStatement]
delay movable barrier = foldr insert []
  where
    insert inst@(Invoke _ args outs) following
      | movable inst =
          let stops next@(Invoke _ inputs defs) =
                barrier next || any (`elem` outs) inputs || any (`elem` (args <> outs)) defs
              (skip, rest) = break stops following
          in skip <> (inst : rest)
      | otherwise = inst : following

delayStores :: Unknown -> [LStatement] -> [LStatement]
delayStores unknown = delay isStore (unstable unknown)
  where isStore (Invoke (Op op _) _ _) = op == "store_local"

-- A store to a reserved FP slot leaves AP unchanged. Once call arguments
-- are packed, place independent local writes next to the call. A dependency
-- through a duplicate or the source variable still stops the move.
postponeLocals :: [LStatement] -> [LStatement]
postponeLocals = delay isStore barrier
  where
    isStore (Invoke (Op op _) _ _) = op == "store_local"
    barrier (Invoke (Op op _) _ _) = op `notElem` ["store_temp","dup"]

-- Move pure definitions near their first consumers. Statements targeting
-- the same consumer retain their source order, including chains in which
-- one deferred expression computes an input of another.
defer :: [LStatement] -> [LStatement]
defer body = delay wrap nonConstant (delay productValue barrier (map snd (sortOn fst scheduled)))
  where
    -- Constant product arguments are ready before a delayed span
    -- descriptor. A product made from runtime results keeps source order.
    immediate = Set.fromList [v | Invoke (Op "const_as_immediate" _) [] [v] <- body]
    wrap (Invoke (Op "struct_construct" [Type (App "Span" _)]) [_] _) = True
    wrap _ = False
    nonConstant (Invoke (Op "struct_construct" _) fields _) =
      null fields || not (all (`Set.member` immediate) fields)
    nonConstant _ = True
    -- Independent snapshots can precede a product that wraps an earlier
    -- one. The dependency test in delay still protects each snapshot.
    productValue (Invoke (Op "struct_construct" _) inputs _) = not (null inputs)
    productValue _ = False
    barrier (Invoke (Op "function_call" [UserFn (QualName ["core","dict","Felt252DictImpl",_,"squash"])]) _ _) = False
    -- An independent bounded increment and its view conversion belong
    -- before the product assembled for a call. Neither can consume a
    -- member of a product that has yet to be constructed.
    barrier (Invoke (Op op _) _ _) = op `notElem`
      ["snapshot_take","felt252_dict_squash","const_as_immediate","bounded_int_add","bounded_int_sub",
       "upcast","unbox","rename","array_append"]
    end = length body
    (_,scheduled) = foldr schedule (Map.empty,[]) (zip [0..] body)
    schedule (pos,stmt@(Invoke (Op op _) args outs)) (uses,rest) =
      let move = op `elem`
            ["felt252_add","felt252_sub","felt252_mul","felt252_div","unbox","rename","const_as_box",
             "const_as_immediate","struct_construct","struct_deconstruct","snapshot_take","enum_init",
             "bool_not_impl","array_new","array_append","box_forward_snapshot",
             "u8_wide_mul","u16_wide_mul","u32_wide_mul","u64_wide_mul",
             "i8_wide_mul","i16_wide_mul","i32_wide_mul","i64_wide_mul"]
          target = if move then minimum (end : [k | v <- outs, Just k <- [Map.lookup v uses]]) else pos
          -- If another operation uses the same argument, pin its
          -- definition before this operation's original location.
          demand m v = Map.insertWith choose v target m
          choose x y | op `elem` ["felt252_add","felt252_sub","felt252_mul"] = min x y
                     | otherwise = pos
          earlier = foldl' demand (foldl' (flip Map.delete) uses outs) args
      in (earlier, (target,stmt) : rest)

-- A variable crossing a join needs alignment precisely when two arms
-- eventually use that same binding at the same block. Mere liveness on
-- disjoint paths is insufficient. A goto consumes its edge arguments
-- in the predecessor, whereas a free variable stays live in the successor.
-- The backwards pass records those use sites before any copies or stores.
trackUses :: Unknown -> Set LVar -> LFunction -> Maybe (Set BlockId, LFunction)
trackUses unknown wanted fn = do
  guard (Set.member (lfnName fn) unknown && not (Set.null wanted))
  (_,aligned,body) <- foldl' emit (Just (Map.empty,Set.empty,Map.empty)) order
  pure (aligned,fn {lfnBlocks = body})
  where
    blocks = lfnBlocks fn
    order = blockOrder fn
    (_,opens,closes) = foldr collect (Map.empty,Set.empty,Set.empty) order
    collect bid state@(known,starts,stops) = case Map.lookup bid blocks of
      Nothing -> state
      Just (LBlock ss term) ->
        let used args m = foldr (\v -> if Set.member v wanted
                         then Map.insertWith (<>) v (Set.singleton bid) else id) m args
            without defs m = foldr Map.delete m defs
            at to = Map.findWithDefault Map.empty to known
            step (Invoke _ args outs) m = used args (without outs m)
            merge (m,common) (MatchArmL to outs) =
              let next = without outs (at to)
                  shared = Map.intersectionWith Set.intersection m next
              in (Map.unionWith (<>) m next,common || any (not . Set.null) shared)
            (after,begin,finish) = case term of
              EndReturn args -> (used args Map.empty,False,True)
              EndGoto to pairs ->
                let renamed = [(v,x) | (v,x) <- pairs, v /= x]
                    free = without (map fst renamed) (at to)
                in (used (map snd renamed) free,False,Map.null free)
              EndMatch _ args arms ->
                let (shared,common) = foldl' merge (Map.empty,False) arms
                in (used args shared,common,Map.null shared)
        in (Map.insert bid (foldr step after ss) known,
            if begin then Set.insert bid starts else starts,
            if finish then Set.insert bid stops else stops)
    -- Track the origin as well as the enabled bit. If the placement would
    -- merge different AP origins, retain the conservative spill analysis.
    emit acc bid = do
      (incoming,tracked,body) <- acc
      LBlock ss term <- Map.lookup bid blocks
      let states = Map.findWithDefault Set.empty bid incoming
      guard (Set.size states <= 1)
      let previous = case Set.toList states of
            [Just origin] -> Just origin
            _ -> Nothing
          entry = bid == lfnEntry fn
          stop = entry || (Set.member bid closes && previous /= Nothing)
          active = if stop || any (unstable unknown) ss then Nothing else previous
          start = active == Nothing && Set.member bid opens
          state = if start then Just bid else active
          revokes = case ss of
            Invoke (Op "revoke_ap_tracking" _) _ _ : _ -> True
            _ -> False
          prefix = [Invoke (plain "disable_ap_tracking") [] [] | stop && not revokes]
          suffix = [Invoke (plain "enable_ap_tracking") [] [] | start]
          edges = case term of
            EndGoto to _ -> [to]
            EndMatch _ _ arms -> [to | MatchArmL to _ <- arms]
            EndReturn _ -> []
          enter to = Map.insertWith (<>) to (Set.singleton state)
          written = LBlock (prefix <> defer ss <> suffix) term
      pure (foldr enter incoming edges,
            if previous /= Nothing then Set.insert bid tracked else tracked,
            Map.insert bid written body)

-- For a function with dynamic AP change, tracking starts disabled. A split
-- whose converging arms contain no further unknown calls can start its own
-- known AP region. This lets branch_align handle the join without spilling
-- every value used after the join. The lowered graph has only forward edges.
placement :: Bool -> Unknown -> Set BlockId -> LFunction -> (Set BlockId, LFunction)
placement extended unknown needed fn
  | not (Set.member (lfnName fn) unknown) =
      (Map.keysSet blocks, fn {lfnBlocks = fmap move blocks})
  | otherwise =
      let (covered, enable, disable) = foldl' choose (Set.empty,Set.empty,Set.singleton (lfnEntry fn)) order
          insert bid original =
            let b = move original
                pre = [Invoke (plain "disable_ap_tracking") [] [] | Set.member bid disable, not (revokes b)]
                post = [Invoke (plain "enable_ap_tracking") [] [] | Set.member bid enable]
            in b {lblockStmts = pre <> lblockStmts b <> post}
      in (covered, fn {lfnBlocks = Map.mapWithKey insert blocks})
  where
    revokes (LBlock (Invoke (Op "revoke_ap_tracking" _) _ _ : _) _) = True
    revokes _ = False
    blocks = lfnBlocks fn
    move b = b {lblockStmts = defer (lblockStmts b)}
    order = blockOrder fn
    edges bid = case lblockEnd <$> Map.lookup bid blocks of
      Just (EndGoto b _) -> [b]
      Just (EndMatch _ _ arms) -> [b | MatchArmL b _ <- arms]
      _ -> []
    parents = Map.fromListWith (<>) [(to,[bid]) | bid <- order, to <- edges bid]
    -- Close the AP region at the first off-path successor, before a
    -- shared panic tail can also receive an untracked predecessor.
    frontier start join region =
      Set.delete join (Set.fromList (concatMap edges (start : Set.toList region)) Set.\\ region)
    closed start join region =
      let predecessors bid = Map.findWithDefault [] bid parents
          enters bid = all (\b -> b == start || Set.member b region) (predecessors bid)
      in all enters (Set.insert join (region <> frontier start join region))
    reachable = foldr (\bid table -> Map.insert bid
                  (Set.insert bid (foldMap (\b -> Map.findWithDefault Set.empty b table) (edges bid))) table)
                Map.empty order
    reach bid = Map.findWithDefault Set.empty bid reachable
    overlap (allIds, shared) bid =
      let ids = reach bid in (allIds <> ids, shared <> Set.intersection allIds ids)
    known bid = maybe False (not . any (unstable unknown) . lblockStmts) (Map.lookup bid blocks)
    choose acc@(covered,enable,disable) bid
      | Set.member bid covered && Set.notMember bid disable = acc
      | Just (EndMatch _ _ (_ : _ : _)) <- lblockEnd <$> Map.lookup bid blocks
      , let (allIds, shared) = foldl' overlap (Set.empty,Set.empty) (edges bid)
            paths to = Set.filter (\b -> b /= to && Set.member to (reach b)) allIds
            eligible to = Set.member to needed && Set.member to shared
              && all known (paths to) && closed bid to (paths to)
      -- A region may have consecutive or disjoint joins. A multi-arm
      -- match can send some branches to a common failure and the
      -- others to a common continuation. When both need an AP-relative
      -- value, track up to each join and close at the combined frontier.
      , Just join <- if extended then find eligible (reverse order) else find (`Set.member` shared) order
      , eligible join
      , let joins = if extended then Set.filter eligible shared else Set.singleton join
            region = foldMap paths joins =
          ( covered <> region <> joins
          , Set.insert bid enable
          , Set.insert join (disable <> frontier bid join region))
      | otherwise = acc
