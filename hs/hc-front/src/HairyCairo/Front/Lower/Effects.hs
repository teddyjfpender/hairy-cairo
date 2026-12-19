-- | Infer builtins and the panic ABI over the call graph. Every cycle in
-- the metered cost graph crosses a withdrawal, including lifted loops.
module HairyCairo.Front.Lower.Effects (inferEffects, redeposit, withdrawalArms, arrayFront) where

import Control.Monad (forM, when)
import Data.List (find, foldl', mapAccumL)
import Data.Maybe (fromMaybe, isNothing)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.Map.Strict qualified as Map
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Lint (lintEffects)
import HairyCairo.Front.Core.Traversal qualified as Traversal
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Lower.Numeric (jumpTable, literalDivisor, literalTry, unitStep)
import HairyCairo.Front.Mono (calls, descendants)
import HairyCairo.Front.Types

type Effects = (Set Ty, Bool)

union :: Effects -> Effects -> Effects
union (a,p) (b,q) = (a <> b, p || q)

-- One withdrawal per mutually recursive function overcharges many cycles.
-- Work within each strongly connected component, starting at its first
-- discovered function. Select the target of each unresolved back edge,
-- always selecting direct recursion before descending into its callees.
-- Once a function is selected, the rest of its outgoing edges start fresh
-- walks: a cycle passing through this function is already covered.
withdrawals :: [(QualName, QualName, [QualName])] -> [[QualName]] -> Set QualName
withdrawals graph = foldMap component
  where
    edges = Map.fromList [(q,targets) | (q,_,targets) <- graph]
    component group =
      let componentSet = Set.fromList group
          children q = filter (`Set.member` componentSet) (Map.findWithDefault [] q edges)
          visit active q state@(seen,paid,pending)
            | Set.member q paid = state
            | Set.member q active = (seen,Set.insert q paid,pending)
            | Set.member q seen = state
            | otherwise =
                let targets = children q
                    charge = if q `elem` targets then Set.insert q paid else paid
                    follow acc [] = acc
                    follow acc@(seen',paid',queue) rest@(r:rs)
                      | Set.member q paid' = (seen',paid',queue <> Seq.fromList rest)
                      | otherwise = follow (visit (Set.insert q active) r acc) rs
                in follow (Set.insert q seen,charge,pending) targets
          walk (seen,paid,pending) = case Seq.viewl pending of
            Seq.EmptyL -> paid
            q Seq.:< rest -> walk (visit Set.empty q (seen,paid,rest))
      in case find (\(q,_,_) -> Set.member q componentSet) graph of
           Just (root,_,_) -> walk (Set.empty,Set.empty,Seq.singleton root)
           Nothing -> Set.empty

-- A successful explicit withdrawal is a cost edge boundary. The failure
-- continuation, argument evaluation and statements after a join can all
-- still require automatic withdrawals. Recognize only matches which the
-- emitter lowers directly to the two withdrawal successors.
withdrawalArms :: Expr -> [MatchArmC] -> Maybe ((Pattern,Expr),(Pattern,Expr))
withdrawalArms (Expr _ _ (EIntrinsic op _ _)) arms
  | op `elem` ["try_withdraw_gas", "withdraw_gas_all", "disabled_withdraw_gas"] =
      case arms of
        [MatchArmC (PVariant _ 0 p) a, MatchArmC (PVariant _ 1 q) b] -> Just ((p,a),(q,b))
        [MatchArmC (PVariant _ 1 q) b, MatchArmC (PVariant _ 0 p) a] -> Just ((p,a),(q,b))
        [MatchArmC (PVariant _ 0 p) a, MatchArmC PWild b] -> Just ((p,a),(PWild,b))
        [MatchArmC (PVariant _ 1 q) b, MatchArmC PWild a] -> Just ((PWild,a),(q,b))
        _ -> Nothing
withdrawalArms _ _ = Nothing

costCalls :: Expr -> [QualName]
costCalls e = case exprKind e of
  EMatch value arms | Just (_,(_,failure)) <- withdrawalArms value arms ->
    costCalls value <> costCalls failure
  ECall (CallFn q _) args -> q : concatMap costCalls args
  -- Paid calls have normal panic and implicit dependencies. Only the
  -- cost graph excludes the callee, as the ticket already paid for it.
  ECall (CallCoupon _ _) args -> concatMap costCalls args
  -- A purchase or refund needs the target's cost but never executes its
  -- body. A loop buying a fresh ticket for itself must still withdraw gas.
  ECall (CallExtern n [GType (Coupon path gs)]) args
    | lastName n `elem` ["coupon_buy","coupon_refund"] ->
        instantiate (QualName path) gs : concatMap costCalls args
  _ -> concatMap costCalls (Traversal.children e)

inferEffects :: Bool -> Program -> Either FrontError Program
inferEffects metered p = do
  let fns = progFns p
      graph = [(fnName f, fnName f, calls (fnBody f)) | f <- fns]
      cycles = [group | CyclicSCC group <- stronglyConnComp graph]
      recursive = Set.fromList (concat cycles)
      costGraph = [(fnName f,fnName f,costCalls (fnBody f)) | f <- fns]
      paid = withdrawals costGraph [group | CyclicSCC group <- stronglyConnComp costGraph]
      pay f = metered && Set.member (fnName f) paid
      withGas f =
        let e = fnBody f
            withdraw = Expr unit (exprSpan e) (EIntrinsic "withdraw_gas" [] [])
        in if pay f then Expr (exprTy e) (exprSpan e) (ESeq withdraw e) else e
      required f = foldr (union . effects) (mempty, False) (descendants (withGas f))
      direct = Map.fromList [(fnName f, required f) | f <- fns]
      closeEffects table =
        let add deps callee = union (Map.findWithDefault (mempty, False) callee table) deps
            next = Map.fromList [(q, foldl add (Map.findWithDefault (mempty,False) q direct) callees) | (q,_,callees) <- graph]
        in if table == next then table else closeEffects next
      solved = closeEffects direct
      -- Default precedence follows lexicographic, fully qualified
      -- corelib names. Only RangeCheck and SegmentArena live in core
      -- itself. The circuit, ec, gas and integer modules follow them.
      order = map Named ["RangeCheck", "SegmentArena", "AddMod", "MulMod", "RangeCheck96", "EcOp",
                         "GasBuiltin", "Bitwise", "Pedersen", "Poseidon", "System"]
      -- The Starknet wrapper ABI fixes a different builtin order, including
      -- System for entries whose body does not itself make a syscall.
      precedence f
        | "__wrapper__" `T.isPrefixOf` lastName (fnName f)
        , any (\case Expr _ _ (EIntrinsic "require_system" _ _) -> True; _ -> False) (descendants (fnBody f)) =
            map Named ["Pedersen", "RangeCheck", "Bitwise", "EcOp", "Poseidon", "SegmentArena",
                       "RangeCheck96", "AddMod", "MulMod", "GasBuiltin", "System"]
        | otherwise = order
  -- Deleting the paying functions must leave a DAG. Keep this check
  -- independent of the choice of representatives and traversal order.
  let residual = [edge | edge@(q,_,_) <- costGraph, Set.notMember q paid]
  when (metered && any cyclic (stronglyConnComp residual))
    (lowError unknownSpan "recursive call cycle without gas withdrawal")
  annotated <- forM fns $ \f -> do
    when (fnInline f == InlineAlways && Set.member (fnName f) recursive)
      (semError (exprSpan (fnBody f)) ("E3005: cannot inline a function that might call itself: " <> nameText (fnName f)))
    case [sp | Expr _ sp (EIntrinsic "gas_reserve_create" _ _) <- descendants (fnBody f)] of
      sp : _ | not metered -> semError sp "gas_reserve_create is unavailable with gas disabled"
      _ -> pure ()
    let (bs, canPanic) = Map.findWithDefault (mempty, False) (fnName f) solved
    when (fnNoPanic f && canPanic) (semError (exprSpan (fnBody f)) ("nopanic function may panic: " <> nameText (fnName f)))
    pure f {fnBody = withGas f, fnImplicits = filter (`Set.member` bs) (precedence f), fnNoPanic = not canPanic}
  let explicit = p {progFns = annotated}
  lintEffects effects explicit
  pure explicit
  where
    cyclic (CyclicSCC _) = True
    cyclic _ = False

-- A read at zero is a pop of a disposable snapshot. Both successors keep
-- the input array intact and neither consumes a range-check cell.
arrayFront :: T.Text -> [Expr] -> Maybe Expr
arrayFront op [a, Expr _ _ (ELit 0)] | op `elem` ["array_at","array_get"] = Just a
arrayFront _ _ = Nothing

effects :: Expr -> Effects
effects e = case exprKind e of
  EPanic _ -> (mempty, True)
  EMatch v arms | Just (cases,_) <- jumpTable (exprTy v) arms ->
    (Set.fromList [rc | exprTy v /= bounded 0 (toInteger (length cases) - 1)], False)
  ECall (CallExtern q _) _ -> (Set.fromList [rc | lastName q == "bounded_int_guarantee_verify"], False)
  EIntrinsic op _ args ->
    let ty = case args of x : _ -> exprTy x; _ -> exprTy e
        integer = case integerWidth ty of Just _ -> True; _ -> False
        arithmetic = op `elem` ["add", "sub", "mul", "div", "mod", "neg"]
        math = arithmetic || op `elem` ["le","lt","ge","gt","sqrt","div_rem","wide_mul"]
              || any (`T.isPrefixOf` op) ["checked_", "wrapping_", "overflowing_", "result_overflowing_"]
        withdrawals' = op `elem` ["try_withdraw_gas","withdraw_gas_all"]
        syscall = ("_syscall" `T.isSuffixOf` op && op /= "unwrap_syscall") || op `elem` ["execution_info","secp_generator"]
        dict = "dict_" `T.isPrefixOf` op || nameOf (exprTy e) == "Felt252Dict"
        checkedStep = case unitStep op args of Just _ -> True; Nothing -> False
        check = (math && integer && not checkedStep && (op /= "wide_mul" || ty `elem` [uint 128,uint 256]))
             || (op `elem` ["le","lt","ge","gt"] && ty == Named "ContractAddress")
             || (op `elem` ["array_get","array_at"] && isNothing (arrayFront op args))
             || op `elem` ["withdraw_gas","int_range_try_new","array_slice","array_try_slice","u512_div","inv_mod","div_mod_n","mul_mod_n","bounded_int_div_rem","multi_pop_back","multi_pop_front"
                          ,"append_byte","byte_count","byte_array_at","byte_at","byte_length_sub_offset","byte_append_info"
                          ,"storage_base_address_from_felt252","gas_reserve_create"]
             || (op == "try_into" && case (exprTy e,args) of
                   (App "Option" (App "NonZero" _),_) -> False
                   (App "Option" (TySnapshot (App "Box" (TyFixedArray _ _))),[Expr (App "Span" _) _ _]) -> False
                   (App "Option" dst,[x]) -> isNothing (literalTry dst x)
                   _ -> True)
             || (op == "into" && ty == felt && exprTy e == uint 256)
             || (op == "into" && ty == uint 256 && exprTy e == Named "EthAddress")
             || op `elem` ["ec_point_from_x_nz", "qm31_unpack"]
             || dict || withdrawals'
        builtins = [rc | check]
          <> [Named "SegmentArena" | dict]
          <> [gas | syscall || dict || withdrawals' || op `elem` ["withdraw_gas","redeposit_gas","get_available_gas","get_unspent_gas","gas_reserve_create","gas_reserve_utilize"]]
          <> [Named "Bitwise" | op == "u128_byte_reverse" || (ty /= bool && op `elem` ["and","or","xor"])]
          <> [Named "Pedersen" | op `elem` ["pedersen","pedersen_update"]]
          <> [Named "Poseidon" | op `elem` ["hades","poseidon_hash_span","poseidon_update","poseidon_finalize"]]
          <> [Named "System" | syscall || op == "require_system"]
          <> [Named "RangeCheck96" | op `elem` ["circuit_start","circuit_eval","circuit_output"]]
          <> [Named "AddMod" | op == "circuit_eval"]
          <> [Named "MulMod" | op == "circuit_eval"]
          <> [Named "EcOp" | op `elem` ["ec_state_add_mul","ec_point_mul"]]
        safeDivisor = case literalDivisor op args of Just _ -> True; Nothing -> False
        canPanic = (arithmetic && integer && not safeDivisor) || (op == "div" && ty == Named "qm31")
          || (op == "div_rem" && case integerWidth ty of Just (True,_) -> True; _ -> False)
          || op `elem` ["circuit_next","circuit_done","execution_info","secp_generator","withdraw_gas","panic_with_felt252","assert","unwrap","unwrap_err","unwrap_syscall","expect","array_at","array_slice"
                       ,"nullable_deref","byte_at","byte_array_at","append_byte","byte_count"]
    in (Set.fromList builtins, canPanic)
  _ -> (mempty, False)

-- | Return the unused part of a metered branch budget to the gas counter.
-- A split that immediately reaches a join or successful return needs a
-- redeposit in that arm. Nested splits account for their own arms, while a
-- panic never spends the returned credit. Re-thread just the implicit gas
-- value so the other ownership edges keep their original identifiers.
redeposit :: Bool -> LFunction -> LFunction
redeposit panicOnly fn = case find isGas (lfnParams fn) of
  Nothing -> fn
  Just initial ->
    let (_,blocks,vars) = foldl' rebuild (Map.singleton (lfnEntry fn) initial,mempty,lfnVars fn) order
    in fn {lfnBlocks = blocks, lfnVars = vars}
  where
    order = blockOrder fn
    original = lfnBlocks fn
    isGas v = (lvarTy <$> Map.lookup v (lfnVars fn)) == Just gas
    allArms = Set.fromList [bid | LBlock _ (EndMatch _ _ arms) <- Map.elems original, MatchArmL bid _ <- arms]
    hasSuccess (LBlock ss end) = case end of
      EndReturn _ | panicOnly -> False
      EndReturn vs -> case reverse vs of
        v : _ -> not (any (isPanic v) ss)
        _ -> True
      EndGoto {} -> True
      EndMatch {} -> False
    isPanic v (Invoke (Op "enum_init" [Type (App "PanicResult" _), Value 1]) _ [w]) = v == w
    isPanic _ _ = False
    fresh vars =
      let v = case Map.lookupMax vars of
            Nothing -> LVar 0
            Just (LVar i,_) -> LVar (i + 1)
      in (v, Map.insert v (LVarInfo gas unknownSpan) vars)
    replace current v = if isGas v then current else v
    next current outs = fromMaybe current (find isGas outs)
    thread current (Invoke op args outs) =
      (next current outs, Invoke op (map (replace current) args) outs)
    rebuild state@(incoming,blocks,vars) bid = case (Map.lookup bid original,Map.lookup bid incoming) of
      (Just block@(LBlock ss end), Just old) ->
        let (start,vars',prefix) = if Set.member bid allArms && hasSuccess block
              then let (g,updated) = fresh vars
                   in (g,updated,[Invoke (plain "redeposit_gas") [old] [g]])
              else (old,vars,[])
            (current,steps) = mapAccumL thread start ss
            put e = Map.insert bid (LBlock (prefix <> steps) e) blocks
        in case end of
          EndReturn vs -> (incoming,put (EndReturn (map (replace current) vs)),vars')
          EndMatch op args arms ->
            let add m (MatchArmL to outs) = Map.insert to (next current outs) m
            in (foldl' add incoming arms,put (EndMatch op (map (replace current) args) arms),vars')
          EndGoto to pairs ->
            let (dst,updated) = case Map.lookup to incoming of
                  Just g -> (g,vars')
                  Nothing -> fresh vars'
                edges = (dst,current) : filter (not . isGas . fst) pairs
            in (Map.insert to dst incoming,put (EndGoto to edges),updated)
      _ -> state
