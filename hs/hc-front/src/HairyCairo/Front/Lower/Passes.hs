-- | Optional passes over the flat blocks, each behind its own switch. All
-- are off by default: the default output follows the reference compiler.
--
-- A pass proposes sites. 'improve' keeps only those for which no path
-- through any function is charged more at any block than before, according
-- to the gas tables of the complete program. A site that cannot be priced is
-- refused. The passes and prices are untrusted. No output of this module may
-- be called proved unless a checker with a soundness theorem accepts it.
module HairyCairo.Front.Lower.Passes
  ( Pass (..), passNames, Costs (..), Priced (..), priced
  , Transform, improve, shareExpressions, mergeBlocks, trimParameters, trimmedDeclarations
  ) where

import Control.Monad.State.Strict (State, evalState, get, modify', put, runState)
import Data.List (find, foldl', mapAccumL, partition, transpose)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Lower.Ownership (substituteValues)
import HairyCairo.Front.Sierra (Emission (..), FunctionLayout (..))
import HairyCairo.Front.Types

data Pass = Expressions | Blocks | Parameters
  deriving stock (Eq, Ord, Show, Enum, Bounded)

passNames :: [(String, Pass)]
passNames = [("cse",Expressions),("dedup",Blocks),("params",Parameters)]

-- A site names its function and an identifier inside that function: the
-- first result of a repeated expression, a block or a parameter position.
type Site = (QualName, Int)
type Transform = (Site -> Bool) -> [LFunction] -> ([LFunction], Set Site)

-- * Pricing

-- | What the driver reports about one emitted program. Vectors hold one
-- entry per gas token. Words and entry costs follow the function order.
-- Charges are the amounts of withdrawals and redeposits by statement.
data Costs = Costs
  { costWords :: [Int]
  , costEntries :: [[Integer]]
  , costCharges :: Map Int [Integer]
  }

data Priced = Priced
  { pricedFn :: LFunction
  , pricedWords :: Int
  , pricedEntry :: [Integer]
  , pricedBlocks :: Map BlockId [Integer] -- ^ net charge on entering or running a block
  , pricedEdges :: Map BlockId [Integer] -- ^ charge of a withdrawal that enters this block
  }

plus, minus :: [Integer] -> [Integer] -> [Integer]
plus = zipWith (+)
minus = zipWith (-)

-- | Attribute the gas of a program to the blocks that pay it. A function's
-- own share is its entry cost plus withdrawals, less redeposits and less the
-- entry cost of each function it calls, which that function accounts for.
-- The shares of all activations then add up to the gas of a run.
priced :: [LFunction] -> Emission -> Costs -> Map QualName Priced
priced fns emission (Costs sizes entries charges) =
  Map.fromList [(lfnName f,one f n e l) | (f,n,e,l) <- zip4' fns sizes entries (functionLayouts emission)]
  where
    zip4' (a:as) (b:bs) (c:cs) (d:ds) = (a,b,c,d) : zip4' as bs cs ds
    zip4' _ _ _ _ = []
    zero = 0 <$ fromMaybe [] (find (const True) entries)
    owed = Map.fromList (zip (map lfnName fns) entries)
    at pc = Map.findWithDefault zero pc charges
    one f n e layout =
      let ranges = [(b,start,stop,block) | (b,start,stop) <- blockRanges layout
                                         , Just block <- [Map.lookup b (lfnBlocks f)]]
          withdraws (LBlock _ (EndMatch (Op op _) _ (MatchArmL to _ : _))) | "withdraw_gas" `T.isPrefixOf` op = Just to
          withdraws _ = Nothing
          -- A withdrawal ends its block. Every other charge is a refund.
          refunds (_,start,stop,b) =
            foldl' plus zero [at pc | pc <- [start .. stop - 1 - length (withdraws b)]]
          owing (LBlock ss _) = foldl' plus zero
            [if op == "coupon_refund" then map negate cost else cost
            | Invoke (Op op [arg]) _ _ <- ss, op `elem` ["function_call","coupon_buy","coupon_refund"]
            , Just cost <- [target arg >>= (`Map.lookup` owed)]]
      in Priced f n e
           (Map.fromList [(b,map negate (refunds r `plus` owing block)) | r@(b,_,_,block) <- ranges])
           (Map.fromList [(to,at (stop - 1)) | (_,_,stop,b) <- ranges, Just to <- [withdraws b]])
    target (UserFn q) = Just q
    target (Type (Coupon path gs)) = Just (instantiate (QualName path) gs)
    target _ = Nothing

data Verdict = Dearer | Same | Better
  deriving stock (Eq)

-- | Walk both versions of a function together. Shared blocks add gotos, so
-- either side may pass an unconditional edge alone. Anything else must
-- have the same shape. The result bounds the difference of every prefix.
compareFn :: Priced -> Priced -> Verdict
compareFn old new = case evalState (after (lfnEntry (pricedFn old)) (lfnEntry (pricedFn new))) Map.empty of
  Just (hi,lo)
    | any (> 0) (first `plus` map (max 0) hi) || any (> 0) (pricedEntry new `minus` pricedEntry old) -> Dearer
    | any (< 0) (first `plus` lo) -> Better
    | pricedWords new < pricedWords old -> Better
    | pricedWords new == pricedWords old -> Same
  _ -> Dearer
  where
    first = foldl' plus (pricedEntry new `minus` pricedEntry old)
      [weight new (lfnEntry (pricedFn new)), map negate (weight old (lfnEntry (pricedFn old)))]
    weight p b = Map.findWithDefault (0 <$ pricedEntry old) b (pricedBlocks p)
    edge p b = Map.findWithDefault (0 <$ pricedEntry old) b (pricedEdges p)
    ending p b = lblockEnd <$> Map.lookup b (lfnBlocks (pricedFn p))
    -- Largest and smallest further difference over the remaining paths.
    after :: BlockId -> BlockId -> State (Map (BlockId,BlockId) (Maybe ([Integer],[Integer]))) (Maybe ([Integer],[Integer]))
    after b c = do
      seen <- get
      case Map.lookup (b,c) seen of
        Just known -> pure known
        Nothing -> do
          found <- walk b c
          modify' (Map.insert (b,c) found)
          pure found
    enter b' c' delta = fmap (grow delta) <$> after b' c'
    grow delta (hi,lo) = (delta `plus` map (max 0) hi,delta `plus` map (min 0) lo)
    arrive p b = edge p b `plus` weight p b
    walk b c = case (ending old b,ending new c) of
      (Just (EndGoto b' _),Just (EndGoto c' _)) -> enter b' c' (weight new c' `minus` weight old b')
      (Just (EndGoto b' _),Just _) -> enter b' c (map negate (weight old b'))
      (Just _,Just (EndGoto c' _)) -> enter b c' (weight new c')
      (Just (EndReturn _),Just (EndReturn _)) -> pure (Just (none,none))
      (Just (EndMatch p _ xs),Just (EndMatch q _ ys)) | p == q, length xs == length ys -> do
        arms <- sequence [enter x y (arrive new y `minus` arrive old x)
                         | (MatchArmL x _,MatchArmL y _) <- zip xs ys]
        pure $ do
          bounds <- sequence arms
          pure $ case bounds of
            [] -> (none,none)
            (h,l) : rest -> foldl' (\(hi,lo) (h',l') -> (zipWith max hi h',zipWith min lo l')) (h,l) rest
      _ -> pure Nothing
    none = 0 <$ pricedEntry old

-- | Apply a pass where it pays. Functions are judged independently, so one
-- measurement decides every function. Sites rejected together are tried
-- again one per function, for a bounded number of rounds.
improve :: ([LFunction] -> Maybe (Map QualName Priced)) -> Transform -> [LFunction] -> [LFunction]
improve measure transform base = case measure base of
  Nothing -> base
  Just reference ->
    let build sites = transform (`Set.member` sites) base
        verdicts new = Map.intersectionWith compareFn reference <$> measure new
        -- Blame a site on its own function and, for a changed signature,
        -- on the functions that call it.
        users = Map.fromListWith (<>) [(q,Set.singleton (lfnName f)) | f <- base, q <- callees f]
        blamed bad (q,_) = Set.member q bad || not (Set.disjoint bad (Map.findWithDefault Set.empty q users))
        settle kept trial
          | Set.null trial = kept
          | otherwise = case verdicts (fst (build (kept <> trial))) of
              Nothing -> kept
              Just vs ->
                let dearer = Map.keysSet (Map.filter (== Dearer) vs)
                    useful = Map.keysSet (Map.filter (== Better) vs)
                    good = Set.filter (\s -> not (blamed dearer s) && blamed useful s) trial
                in if Set.null dearer && good == trial then kept <> trial
                   else if good == trial then kept
                   else settle kept good
        (_,everything) = transform (const True) base
        firstPass = settle Set.empty everything
        retry :: Int -> Set Site -> Set Site -> Set Site
        retry rounds kept rest
          | rounds == 0 || Set.null rest = kept
          | otherwise =
              let now = Set.fromList (Map.elems (Map.fromList [(q,s) | s@(q,_) <- Set.toDescList rest]))
              in retry (rounds - 1) (settle kept now) (rest Set.\\ now)
        chosen = retry 8 firstPass (everything Set.\\ firstPass)
    in if Set.null chosen then base else fst (build chosen)

callees :: LFunction -> [QualName]
callees f = [q | LBlock ss _ <- Map.elems (lfnBlocks f), Invoke (Op "function_call" [UserFn q]) _ _ <- ss]

-- * Common subexpressions

-- | Deterministic total operations with a single exit. The number counts
-- leading builtin pointers. An omitted call returns its pointer unchanged.
-- Allocations are included, as equal immutable cells are indistinguishable.
pureOp :: Op -> Maybe Int
pureOp (Op name _)
  | name `elem` free || any (`T.isSuffixOf` name) ["_wide_mul","_to_felt252"] = Just 0
  | name `elem` guarded || any (`T.isSuffixOf` name) ["_safe_divmod","_sqrt"] = Just 1
  | otherwise = Nothing
  where
    free = ["struct_construct","struct_deconstruct","struct_snapshot_deconstruct","enum_init","rename","upcast"
           ,"felt252_add","felt252_sub","felt252_mul","felt252_div","bounded_int_add","bounded_int_sub","bounded_int_mul"
           ,"unbox","into_box","const_as_box","box_forward_snapshot","struct_boxed_deconstruct","array_len"
           ,"bool_and_impl","bool_or_impl","bool_xor_impl","bool_not_impl"
           ,"storage_base_address_const","storage_address_from_base","storage_address_from_base_and_offset"]
    guarded = ["pedersen","hades_permutation","bitwise","u128_byte_reverse","bounded_int_div_rem"
              ,"storage_base_address_from_felt252"] :: [Text]

ownable :: Program -> LFunction -> LVar -> Bool
ownable prog fn v = case lvarTy <$> Map.lookup v (lfnVars fn) of
  Just t -> copyable prog t && droppable prog t
  Nothing -> False

-- | Reuse the results of an earlier identical operation on every path to a
-- repeated one. A join keeps an expression only when all predecessors hold
-- it under the same names and the join does not assign any of them.
shareExpressions :: Program -> Transform
shareExpressions prog allowed = foldMap' visitFn
  where
    foldMap' f fns = let (out,sites) = unzip (map f fns) in (out,Set.unions sites)
    visitFn fn
      | Set.null gone = (fn,Set.empty)
      | otherwise = (sweep prog fn (substituteValues (Map.keysSet aliases) aliases trimmed),sites)
      where
        blocks = lfnBlocks fn
        joins = Map.fromListWith (<>) [(to,Set.fromList (map fst pairs)) | LBlock _ (EndGoto to pairs) <- Map.elems blocks]
        -- Skip names bound in more than one place. All others dominate
        -- each point where their expression is still available.
        bound = concatMap Set.toList (Map.elems joins)
             <> concat [filter (`notElem` ins) outs | LBlock ss _ <- Map.elems blocks, Invoke _ ins outs <- ss]
             <> concat [outs | LBlock _ (EndMatch _ _ arms) <- Map.elems blocks, MatchArmL _ outs <- arms]
             <> lfnParams fn
        unique = Map.keysSet (Map.filter (== (1 :: Int)) (Map.fromListWith (+) (map (,1) bound)))
        (_,aliases,gone,sites) = foldl' visit (Map.singleton (lfnEntry fn) Map.empty,Map.empty,Set.empty,Set.empty) (blockOrder fn)
        trimmed = fn {lfnBlocks = Map.mapWithKey
          (\b (LBlock ss end) -> LBlock [s | (i,s) <- zip [0..] ss, Set.notMember (b,i) gone] end) blocks}
        visit (known,subs,cut,found) bid = case Map.lookup bid blocks of
          Nothing -> (known,subs,cut,found)
          Just (LBlock ss end) ->
            let start = Map.findWithDefault Map.empty bid known
                (table,subs',cut',found') = foldl' (stmt bid) (start,subs,cut,found) (zip [0 :: Int ..] ss)
                next = case end of
                  EndMatch _ _ arms -> [(to,table) | MatchArmL to _ <- arms]
                  EndGoto to _ ->
                    let assigned = Map.findWithDefault Set.empty to joins
                        safe (_,ins) outs = all (`Set.notMember` assigned) (ins <> outs)
                    in [(to,Map.filterWithKey safe table)]
                  EndReturn _ -> []
                common old new = Map.mapMaybeWithKey (\k v -> if Map.lookup k new == Just v then Just v else Nothing) old
            in (foldl' (\m (to,t) -> Map.insertWith common to t m) known next,subs',cut',found')
        stmt bid state@(table,subs,cut,found) (i,Invoke op ins outs) = case expression op ins outs of
          Just (threaded,args,results)
            | all (`Set.member` unique) results ->
                let value v = maybe v value (Map.lookup v subs)
                    key = (op,map value args)
                    site = (lfnName fn,case results of LVar n : _ -> n; [] -> 0)
                in case Map.lookup key table of
                  Just prior | allowed site ->
                    (table,Map.fromList (zip results prior <> threaded) <> subs,Set.insert (bid,i) cut,Set.insert site found)
                  Just _ -> state
                  Nothing | all (`Set.member` unique) (snd key) -> (Map.insert key results table,subs,cut,found)
                  Nothing -> state
          _ -> state
        expression (Op "snapshot_take" _) [v] [w,snap] | v == w, ownable prog fn snap = Just ([],[v],[snap])
        expression op ins outs = do
          n <- pureOp op
          let (args,results) = (drop n ins,drop n outs)
          if null results || null args || not (all (ownable prog fn) (args <> results)) then Nothing
            else Just (zip (take n outs) (take n ins),args,results)

-- Remove operations whose results lost their last use in this very pass.
-- Code that was already dead stays, since its removal is not this pass's
-- improvement and the ownership checks have accounted for it.
sweep :: Program -> LFunction -> LFunction -> LFunction
sweep prog before = go
  where
    old = useCount before
    go fn =
      let new = useCount fn
          can v = maybe False (droppable prog . lvarTy) (Map.lookup v (lfnVars fn))
          dead v = old v > 0 && new v == 0
          unused (Invoke (Op "snapshot_take" _) [v] [w,snap]) = v == w && dead snap
          unused (Invoke op@(Op name _) ins outs) =
            (pureOp op == Just 0 || name `elem` ["const_as_immediate","array_new"])
            && not (null outs) && all dead outs && all can (ins <> outs)
          next = fn {lfnBlocks = Map.map (\b -> b {lblockStmts = filter (not . unused) (lblockStmts b)}) (lfnBlocks fn)}
      in if lfnBlocks next == lfnBlocks fn then fn else go next

-- * Duplicate blocks

-- Variables are numbered by first appearance. Successors are represented by
-- the class of their own shape and by the values bound to their inputs.
data Shape = Shape [Maybe Ty] [(Op,[Int],[Int])] ShapeEnd
  deriving stock (Eq, Ord)
data ShapeEnd = Returns [Int] | Goes Int [Int] | Splits Op [Int] [(Int,[Int],[Int])]
  deriving stock (Eq, Ord)

shapeOf :: LFunction -> Map BlockId (Int,[LVar]) -> LBlock -> (Shape,[LVar])
shapeOf fn classes (LBlock ss end) =
  let ((body,tail'),(_,free)) = runState ((,) <$> traverse stmt ss <*> ending) (Map.empty,[])
      inputs = reverse free
  in (Shape [lvarTy <$> Map.lookup v (lfnVars fn) | v <- inputs] body tail',inputs)
  where
    number :: Bool -> LVar -> State (Map LVar Int,[LVar]) Int
    number input v = do
      (table,free) <- get
      case Map.lookup v table of
        Just i -> pure i
        Nothing -> do
          put (Map.insert v (Map.size table) table,if input then v : free else free)
          pure (Map.size table)
    use = traverse (number True)
    stmt (Invoke op ins outs) = (op,,) <$> use ins <*> traverse (number False) outs
    successor to = Map.findWithDefault (-1,[]) to classes
    ending = case end of
      EndReturn vs -> Returns <$> use vs
      EndGoto to pairs ->
        let (cls,vs) = successor to in Goes cls <$> use [fromMaybe v (lookup v pairs) | v <- vs]
      EndMatch op vs arms -> do
        args <- use vs
        Splits op args <$> traverse (\(MatchArmL to outs) -> do
          let (cls,ins) = successor to
          (cls,,) <$> traverse (number False) outs <*> use ins) arms

-- | Keep one copy of code that several blocks end with, including whole
-- branches. Each arm keeps its own refund, so sharing never pools budgets.
mergeBlocks :: Transform
mergeBlocks allowed fns =
  let (out,sites) = unzip (map (go (12 :: Int) Set.empty) fns) in (out,Set.unions sites)
  where
    go rounds done fn =
      let (next,found) = pass fn
      in if rounds == 0 || Set.null found then (fn,done) else go (rounds - 1) (done <> found) next
    split (LBlock ss end) =
      let (refund,rest) = span (\(Invoke (Op op _) _ _) -> op == "redeposit_gas") ss in (refund,LBlock rest end)
    trivial (LBlock _ EndMatch {}) = False
    trivial (LBlock ss _) = null ss
    pass fn =
      let order = blockOrder fn
          (_,classes) = foldr classify (Map.empty,Map.empty) order
          classify bid (known,table) = case Map.lookup bid (lfnBlocks fn) of
            Nothing -> (known,table)
            Just b ->
              let (form,ins) = shapeOf fn table b
                  cls = Map.findWithDefault (Map.size known) form known
              in (Map.insert form cls known,Map.insert bid (cls,ins) table)
          tails = [(form,(rank,bid,refund,body,ins)) | (rank,bid) <- zip [0 :: Int ..] order, bid /= lfnEntry fn
                  , Just b <- [Map.lookup bid (lfnBlocks fn)], let (refund,body) = split b, not (trivial body)
                  , let (form,ins) = shapeOf fn classes body]
          groups = Map.elems (Map.fromListWith (flip (<>)) [(s,[m]) | (s,m) <- tails])
          candidates = Map.elems (Map.fromList [(rank,g) | g@((rank,_,_,_,_):_:_) <- groups])
          ((current,_),found) = mapAccumL apply (fn,Set.empty) candidates
          live = Set.fromList (blockOrder current)
      in (current {lfnBlocks = Map.restrictKeys (lfnBlocks current) live},Set.fromList (concat found))
    apply state@(fn,touched) group@((_,first@(BlockId n),_,_,_):_)
      | allowed site, Set.disjoint touched region, Just merged <- merge fn group =
          ((merged,touched <> region),[site])
      | otherwise = (state,[])
      where
        site = (lfnName fn,n)
        region = foldMap (\(_,b,_,_,_) -> reachableFrom fn b) group <> Set.singleton first
    apply state [] = (state,[])

reachableFrom :: LFunction -> BlockId -> Set BlockId
reachableFrom fn b = Set.fromList (blockOrder fn {lfnEntry = b})

type Member = (Int,BlockId,[LStatement],LBlock,[LVar])

-- The first member supplies the shared body. An input that differs between
-- members becomes a block parameter. Rename it only in blocks owned by the
-- body. Refuse the merge if a block with another predecessor reads it.
merge :: LFunction -> [Member] -> Maybe LFunction
merge fn group = case group of
  (_,first,_,body,own) : _ | all owned (Map.keys affected) -> do
    (LVar v,_) <- Map.lookupMax (lfnVars fn)
    (BlockId b,_) <- Map.lookupMax (lfnBlocks fn)
    let target = BlockId (b + 1)
        fresh = Map.fromList (zip varying (map LVar [v + 1 ..]))
        value x = Map.findWithDefault x x fresh
        info = Map.fromList [(d,i) | (x,d) <- Map.toList fresh, Just i <- [Map.lookup x (lfnVars fn)]]
        arrival (_,bid,refund,_,ins) =
          (bid,LBlock refund (EndGoto target [(value x,y) | (x,y) <- zip own ins, value x /= y]))
        blocks = Map.mapWithKey (\k block -> if Map.member k affected then renameBlock value block else block) (lfnBlocks fn)
    pure fn { lfnVars = info <> lfnVars fn
            , lfnBlocks = Map.insert target (renameBlock value body) (Map.fromList (map arrival group) <> blocks)}
    where
      varying = [x | x : xs <- transpose [ins | (_,_,_,_,ins) <- group], any (/= x) xs]
      region = Set.delete first (reachableFrom fn first)
      affected = Map.filter (\block -> any (`elem` varying) (reads' block)) (Map.restrictKeys (lfnBlocks fn) region)
      closed = foldl' (\acc bid -> if bid /= first && all (`Set.member` acc) (Map.findWithDefault [] bid parents)
                                     then Set.insert bid acc else acc)
                      (Set.singleton first) (blockOrder fn {lfnEntry = first})
      owned bid = Set.member bid closed
      parents = Map.fromListWith (<>) [(to,[bid]) | (bid,LBlock _ end) <- Map.toList (lfnBlocks fn), to <- targets end]
  _ -> Nothing
  where
    targets = \case
      EndGoto to _ -> [to]
      EndMatch _ _ arms -> [to | MatchArmL to _ <- arms]
      EndReturn _ -> []
    reads' (LBlock ss end) = concat [ins | Invoke _ ins _ <- ss] <> case end of
      EndReturn vs -> vs
      EndGoto _ pairs -> concatMap (\(d,s) -> [d,s]) pairs
      EndMatch _ vs _ -> vs

renameBlock :: (LVar -> LVar) -> LBlock -> LBlock
renameBlock value (LBlock ss end) = LBlock [Invoke op (map value ins) (map value outs) | Invoke op ins outs <- ss] $
  case end of
    EndReturn vs -> EndReturn (map value vs)
    EndGoto to pairs -> EndGoto to [(d,value s) | (d,s) <- pairs]
    EndMatch op vs arms -> EndMatch op (map value vs) arms

-- * Unused parameters

-- | Drop parameters that no execution reads. Passing a value on to a dropped
-- parameter is not a use, so whole recursive chains disappear together.
-- Entry points and functions called through a coupon keep their signature. Every
-- free function without generic parameters is an entry point ('progRoots'), so in
-- practice only instances of generic functions and impl functions lose a parameter.
trimParameters :: Program -> Transform
trimParameters prog allowed fns = (map rewrite fns,unused)
  where
    names = Set.fromList (map lfnName fns)
    fixed = Set.fromList (progRoots prog) <> Set.fromList
      [instantiate q gs | f <- fns, i <- Map.elems (lfnVars f), (q,gs) <- couponTargets (progTypes prog) (lvarTy i)]
      <> Set.fromList [q | f <- fns, LBlock ss _ <- Map.elems (lfnBlocks f)
                         , Invoke (Op op gs) _ _ <- ss, op /= "function_call", q <- concatMap named gs]
    named (UserFn q) = [q]
    named (Type t) = [instantiate q gs | (q,gs) <- couponTargets (progTypes prog) t]
    named _ = []
    candidates = Set.fromList
      [ (lfnName f,i) | f <- fns, Set.notMember (lfnName f) fixed
      , (i,v) <- zip [0..] (lfnParams f), Just info <- [Map.lookup v (lfnVars f)]
      , droppable prog (lvarTy info), allowed (lfnName f,i)]
    -- Each parameter with the parameters that receive it, and those read.
    (reads',flows) = foldMap usesOf fns
    usesOf f =
      let position = Map.fromList (zip (lfnParams f) [0..])
          param v = [(lfnName f,i) | Just i <- [Map.lookup v position]]
          stmt (Invoke (Op "function_call" [UserFn q]) args _) | Set.member q names =
            ([],[(p,(q,j)) | (j,v) <- zip [0..] args, p <- param v])
          stmt (Invoke _ args _) = (concatMap param args,[])
          end = \case
            EndReturn vs -> vs
            EndGoto _ pairs -> map snd pairs
            EndMatch _ vs _ -> vs
          parts = [stmt s | b <- Map.elems (lfnBlocks f), s <- lblockStmts b]
      in (Set.fromList (concatMap fst parts <> concat [concatMap param (end (lblockEnd b)) | b <- Map.elems (lfnBlocks f)])
         ,concatMap snd parts)
    sources = Map.fromListWith (<>) [(to,[from]) | (from,to) <- flows]
    everything = Set.fromList (concat [[from,to] | (from,to) <- flows]) <> candidates
    spread seen [] = seen
    spread seen (p:rest) | Set.member p seen = spread seen rest
                         | otherwise = spread (Set.insert p seen) (Map.findWithDefault [] p sources <> rest)
    live = spread Set.empty (Set.toList (reads' <> (everything Set.\\ candidates)))
    unused = candidates Set.\\ live
    keep q xs = [x | (i,x) <- zip [0..] xs, Set.notMember (q,i) unused]
    affected = Set.map fst unused
    rewrite f
      | Set.member (lfnName f) affected || any (`Set.member` affected) (callees f) =
          sweep prog f f { lfnParams = keep (lfnName f) (lfnParams f)
                         , lfnBlocks = Map.map (\b -> b {lblockStmts = map call (lblockStmts b)}) (lfnBlocks f)}
      | otherwise = f
    call (Invoke op@(Op "function_call" [UserFn q]) args outs) = Invoke op (keep q args) outs
    call s = s

-- | The source declarations with the same parameters removed, which the final
-- signature check compares against.
trimmedDeclarations :: [LFunction] -> [LFunction] -> Program -> Program
trimmedDeclarations before after prog = prog {progFns = map adapt (progFns prog)}
  where
    removed = Map.fromList
      [ (lfnName new,[i | (i,v) <- zip [0..] (lfnParams old), v `notElem` lfnParams new])
      | (old,new) <- zip before after, lfnParams old /= lfnParams new]
    adapt fn = case Map.lookup (fnName fn) removed of
      Nothing -> fn
      Just gone ->
        let width = length (fnImplicits fn)
            (_,kept) = partition ((`elem` gone) . fst) (zip [width :: Int ..] (fnParams fn))
        in fn {fnParams = map snd kept}
