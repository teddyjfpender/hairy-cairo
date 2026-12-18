-- | Scheduling and AP tracking for Sierra. Cairo calls do not all invalidate
-- ap-relative values. A function has an unknown change if it is recursive,
-- invokes a non-static primitive, or reaches another such function.
module HairyCairo.Front.Lower.Placement
  ( unknownCalls, unstable, placement, delayStores, postponeLocals, joinTails, threadProducts, threadEnums
  ) where

import Control.Monad (guard)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (find, foldl', nub, sort, sortOn, transpose)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import HairyCairo.Front.Core (Program, QualName (..), Ty (..))
import HairyCairo.Front.Types (copyable, droppable)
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
      | otherwise = current
      where blocks = lfnBlocks current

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
collapseRelays :: LFunction -> LFunction
collapseRelays fn = foldr visit fn (blockOrder fn)
  where
    arms = Set.fromList [to | LBlock _ (EndMatch _ _ cases) <- Map.elems (lfnBlocks fn),
                              MatchArmL to _ <- cases]
    canForward (LBlock [] (EndMatch (Op op _) _ _)) = op `elem` ["enum_match","ec_point_is_zero"]
    canForward (LBlock ss (EndReturn outs)) = hashTail ss || emptyVariant ss outs
    canForward _ = False
    visit bid current
      | bid /= lfnEntry fn, Set.notMember bid arms
      , Just (LBlock [] (EndGoto next outgoing)) <- Map.lookup bid blocks
      , Just targetBlock <- Map.lookup next blocks, canForward targetBlock =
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
  let fn = collapseRelays (directReturns raw)
      fused = foldr visit fn (blockOrder fn)
      blocks = lfnBlocks fused
      parents = Map.fromListWith (<>) [(to,[src]) | (src,LBlock _ (EndGoto to _)) <- Map.toList blocks]
      normalize bs to = case Map.lookup to parents of
        Nothing -> bs
        Just preds -> combine to preds bs
  in fused {lfnBlocks = foldl' normalize blocks (blockOrder fused)}
  where
    visit join current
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

-- A group of failed checked operations can all return the same None
-- constructor. Merge only genuinely empty payloads. Distinct partially
-- evaluated fields and cleanup operations stay on their own paths.
emptyVariant :: [LStatement] -> [LVar] -> Bool
emptyVariant [Invoke (Op "struct_construct" [Type (TyTuple [])]) [] [payload],
              Invoke (Op "enum_init" [Type _,Value _]) [inner] [tag]] outs =
  inner == payload && take 1 (reverse outs) == [tag]
emptyVariant _ _ = False

joinTails :: LFunction -> LFunction
joinTails fn = collapseRelays (foldl' merge fn (Map.elems groups))
  where
    groups = Map.fromListWith (<>)
      [ (shape,[(bid,ss,outs,inputs)])
      | (bid,LBlock ss (EndReturn outs)) <- Map.toList (lfnBlocks fn)
      , hashTail ss || emptyVariant ss outs || panicTail ss outs
      , let defined = Set.fromList (concat [vs | Invoke _ _ vs <- ss])
            used = nub (concat [vs | Invoke _ vs _ <- ss] <> outs)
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
defer body = delay productValue barrier (map snd (sortOn fst scheduled))
  where
    -- Independent snapshots can precede a product that wraps an earlier
    -- one. The dependency test in delay still protects each snapshot.
    productValue (Invoke (Op "struct_construct" _) inputs _) = not (null inputs)
    productValue _ = False
    barrier (Invoke (Op "function_call" [UserFn (QualName ["core","dict","Felt252DictImpl",_,"squash"])]) _ _) = False
    barrier (Invoke (Op op _) _ _) = op `notElem` ["snapshot_take","felt252_dict_squash","const_as_immediate"]
    end = length body
    (_,scheduled) = foldr schedule (Map.empty,[]) (zip [0..] body)
    schedule (pos,stmt@(Invoke (Op op _) args outs)) (uses,rest) =
      let move = (op == "struct_construct" && null args) || op `elem`
            ["felt252_add","felt252_sub","felt252_mul","unbox","rename","const_as_box",
             "const_as_immediate","struct_deconstruct","snapshot_take","enum_init"]
          target = if move then minimum (end : [k | v <- outs, Just k <- [Map.lookup v uses]]) else pos
          -- If another operation uses the same argument, pin its
          -- definition before this operation's original location.
          demand m v = Map.insertWith choose v target m
          choose x y | op `elem` ["felt252_add","felt252_sub","felt252_mul"] = min x y
                     | otherwise = pos
          earlier = foldl' demand (foldl' (flip Map.delete) uses outs) args
      in (earlier, (target,stmt) : rest)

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
