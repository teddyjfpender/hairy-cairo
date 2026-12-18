-- | Check the Core program itself, without invoking the elaborator or
-- relying on its variable/type environments. In particular, a generic
-- declaration is a template but every reachable function is an instance.
module HairyCairo.Front.Core.Lint (lintCore, lintEffects) where

import Control.Monad (foldM, forM_, unless, when, zipWithM_)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal (descendants)
import HairyCairo.Front.Diagnostic (FrontError (..))
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Registry (supportedGenericLibfuncs)

type Checked a = Either FrontError a
type Locals = Map VarId Ty

broken :: QualName -> Span -> Text -> Text -> Checked a
broken owner at rule reason =
  Left (FrontError ("INV-CORE-" <> rule) at (nameText owner <> ": " <> reason))

unique :: Ord a => [a] -> Bool
unique xs = Set.size (Set.fromList xs) == length xs

-- Type variables may only occur in declaration-scoped templates. A type
-- nested under an impl argument, coupon, closure or snapshot is still part
-- of the concrete function's signature.
closed :: Map QualName TypeDecl -> QualName -> Span -> Set TyVarId -> Ty -> Checked ()
closed declarations owner at bound = go
  where
    bad = broken owner at "1"
    typeArg GType{} = True
    typeArg _ = False
    go = \case
      TyVar v -> unless (Set.member v bound) (bad ("unbound type " <> decimal v))
      TyCon (QualName ("$parameter":_)) _ -> bad "abstract type parameter"
      TyCon (QualName []) _ -> bad "missing nominal type"
      TyCon q args -> do
        -- A closed application can still omit an entire type argument,
        -- including a phantom one which does not occur in any field.
        forM_ (Map.lookup q declarations) $ \decl -> do
          let params = case decl of
                StructDecl _ vs _ -> vs
                EnumDecl _ vs _ -> vs
                ExternTypeDecl _ vs -> vs
          unless (length args == length params && all typeArg args)
            (bad ("incorrect application of " <> nameText q))
        mapM_ checkArg args
      TyTuple ts -> mapM_ go ts
      Callable _ ins out captures -> mapM_ go (out : ins <> captures)
      TyClosure {} -> bad "malformed closure type"
      TySnapshot t -> go t
      TyFixedArray t n -> do
        unless (n >= 0 && n <= 32767) (bad "invalid fixed array size")
        go t
    checkArg = \case
      GType t -> go t
      GImpl _ args -> mapM_ checkArg args
      GImplVar v -> bad ("unresolved impl argument " <> decimal v)
      GConst _ -> pure ()

-- | The boundary after generic instantiation and before loop lifting.
lintCore :: Program -> Checked ()
lintCore program = do
  let functions = progFns program
      table = Map.fromList [(fnName f,f) | f <- functions]
      location f = exprSpan (fnBody f)
      entry q = maybe unknownSpan location (Map.lookup q table)
  _ <- foldM (\seen f -> do
          let q = fnName f
          when (Set.member q seen) (broken q (location f) "1" "duplicate function")
          pure (Set.insert q seen)) Set.empty functions
  forM_ (progRoots program) $ \q ->
    unless (Map.member q table) (broken q (entry q) "1" "missing root function")
  forM_ (Map.toList (progTypes program)) $ \(q,decl) -> do
    let (name,params,fields) = case decl of
          StructDecl n vs fs -> (n,vs,fs)
          EnumDecl n vs fs -> (n,vs,fs)
          ExternTypeDecl n vs -> (n,vs,[])
    unless (name == q && unique params && unique (map fst fields))
      (broken q unknownSpan "1" "malformed type declaration")
    mapM_ (closed (progTypes program) q unknownSpan (Set.fromList params) . snd) fields
  forM_ (progMarkers program) $ \(Marker _ target constraints) -> do
    let check = closed (progTypes program) (QualName [tyName target]) unknownSpan (freeTypes target)
    check target
    mapM_ (check . snd) constraints
  mapM_ (checkFunction (progTypes program) table) functions

checkFunction :: Map QualName TypeDecl -> Map QualName FnDecl -> FnDecl -> Checked ()
checkFunction types table fn = do
  let ps = fnParams fn
      at = exprSpan (fnBody fn)
      order = fnRefOrder fn
      refs = [paramVar p | p <- ps, paramRef p]
  unless (null (fnTyParams fn) && null (fnImplParams fn))
    (broken owner at "1" "generic function after monomorphisation")
  unless (unique (map paramVar ps) && unique order && all (`elem` refs) order)
    (invalid at "duplicate parameter or invalid reference order")
  mapM_ (closed types owner at Set.empty) (fnReturn fn : fnImplicits fn <> map paramTy ps)
  expect at (fnReturn fn) (exprTy (fnBody fn))
  visit (Map.fromList [(paramVar p,paramTy p) | p <- ps]) Nothing (fnBody fn)
  where
    owner = fnName fn
    invalid :: Span -> Text -> Checked a
    invalid at = broken owner at "2"
    expect at expected actual =
      unless (actual == expected || actual == never)
        (invalid at ("expected " <> tyName expected <> ", found " <> tyName actual))
    fields at target = maybe (invalid at ("expected product " <> tyName target)) pure (members types target)
    item at i ts = case drop i ts of
      x:_ | i >= 0 -> pure x
      _ -> invalid at ("invalid member or variant " <> decimal i)
    payload at target i = case variants types target of
      Just ts -> item at i ts
      Nothing -> invalid at ("expected enum " <> tyName target)
    arguments at ts xs = do
      unless (length ts == length xs) (invalid at "incorrect arity")
      zipWithM_ (expect at) ts (map exprTy xs)
    binding at scope v = maybe (invalid at ("unknown variable " <> decimal v)) pure (Map.lookup v scope)
    reference = \case Expr _ _ ERef{} -> True; _ -> False
    introduce at scope (pat,t) = do
      let productPattern ps = do
            ts <- fields at t
            unless (length ts == length ps) (invalid at "wrong product pattern arity")
            foldM (introduce at) scope (zip ps ts)
      case pat of
        PWild -> pure scope
        PBind v -> do
          when (Map.member v scope) (invalid at ("duplicate binder " <> decimal v))
          pure (Map.insert v t scope)
        PStruct _ ps -> productPattern ps
        PTuple ps -> productPattern ps
        PVariant _ i p -> payload at t i >>= \u -> introduce at scope (p,u)
        PLit n -> literal at t n >> pure scope
    literal at t n = do
      let (base,ok) = case t of
            App "NonZero" u -> (u,n /= 0)
            _ -> (t,True)
      unless (ok && maybe False (\(lo,hi) -> n >= lo && n <= hi) (integerRange base))
        (invalid at ("invalid literal of type " <> tyName t))
    -- Concrete user calls must use the exact parameter convention. A
    -- coupon pays for the same signature and is consumed after its args.
    call at resultTy target args = do
      let known paid q gs = do
            unless (null gs) (broken owner at "1" "uninstantiated function call")
            callee <- maybe (invalid at ("unknown callee " <> nameText q)) pure (Map.lookup q table)
            let ps = fnParams callee
            ordinary <- if not paid then pure args else case reverse args of
              Expr (Coupon path params) _ k : rest
                | instantiate (QualName path) params == q, not (isRef k) -> pure (reverse rest)
              _ -> invalid at "coupon does not pay for the callee"
            arguments at (map paramTy ps) ordinary
            unless (map paramRef ps == map reference ordinary) (invalid at "wrong ref convention")
            -- Never may coerce at a use site but cannot replace the
            -- result annotation on a call which actually returns.
            unless (fnReturn callee == resultTy)
              (invalid at ("wrong result type for " <> nameText q))
          isRef ERef{} = True
          isRef _ = False
      case target of
        CallFn q gs -> known False q gs
        CallCoupon q gs -> known True q gs
        CallImplVar {} -> broken owner at "7" "unresolved trait call"
        CallExtern q gs -> do
          let n = lastName q
          unless (q == QualName [n] && Set.member (T.unpack n) supportedGenericLibfuncs)
            (broken owner at "6" ("unknown extern " <> nameText q))
          closed types owner at Set.empty (TyCon q gs)
          when (n == "coupon_buy" || n == "coupon_refund") $ case gs of
            [GType token@(Coupon path params)] -> do
              unless (Map.member (instantiate (QualName path) params) table)
                (invalid at "unknown coupon target")
              arguments at [token | n == "coupon_refund"] args
              expect at (if n == "coupon_buy" then token else unit) resultTy
            _ -> invalid at "missing coupon type"
    visit :: Locals -> Maybe Ty -> Expr -> Checked ()
    visit scope loop (Expr t at kind) = do
      closed types owner at Set.empty t
      let check = visit scope loop
          argument (Expr ty site (ERef v)) = do
            declared <- binding site scope v
            unless (declared == ty) (invalid site "wrong reference type")
          argument x = check x
          output u = expect at t u
          resultIs u = unless (t == u) (invalid at ("expected result " <> tyName u <> ", found " <> tyName t))
          construct xs = fields at t >>= \ts -> arguments at ts xs >> mapM_ check xs
          variable v = binding at scope v >>= resultIs
          jump = maybe (invalid at "loop exit outside a loop") pure loop
      case kind of
        EVar v -> variable v
        ERef _ -> invalid at "reference outside call arguments"
        ELit n -> literal at t n
        ELet p x rest -> do
          check x
          nested <- introduce at scope (p,exprTy x)
          visit nested loop rest
          output (exprTy rest)
        ESeq x rest -> do
          check x
          check rest
          unless (exprTy x == never) (output (exprTy rest))
        ECall target args -> call at t target args >> mapM_ argument args
        EIntrinsic op gs xs -> do
          closed types owner at Set.empty (TyCon (QualName [op]) gs)
          checkIntrinsic owner at op t xs
          mapM_ argument xs
        EConstruct _ xs -> construct xs
        ETuple xs -> construct xs
        EEnumVariant _ i x -> do
          u <- payload at t i
          expect at u (exprTy x)
          check x
        EMember x i -> do
          check x
          fields at (exprTy x) >>= item at i >>= resultIs
        EMatch x arms -> do
          check x
          forM_ arms $ \(MatchArmC p body) -> do
            nested <- introduce at scope (p,exprTy x)
            visit nested loop body
            output (exprTy body)
        EIf test yes no -> do
          expect at bool (exprTy test)
          check test
          forM_ [yes,no] $ \arm -> check arm >> output (exprTy arm)
        ELoop body -> visit scope (Just t) body
        EBreak mx -> do
          u <- jump
          expect at u (maybe unit exprTy mx)
          mapM_ check mx
          resultIs never
        EContinue -> jump >> resultIs never
        EReturn x -> expect at (fnReturn fn) (exprTy x) >> check x >> resultIs never
        EAssign v x -> do
          target <- binding at scope v
          expect at target (exprTy x)
          check x
          resultIs unit
        ESnapshot x -> check x >> resultIs (TySnapshot (exprTy x))
        EDesnap x -> check x >> expect at (TySnapshot t) (exprTy x)
        EPanic x -> expect at (array felt) (exprTy x) >> check x >> resultIs never

-- Intrinsics are a typed boundary, not unresolved method names. Their
-- lowered invocations are checked separately against the Sierra registry.
checkIntrinsic :: QualName -> Span -> Text -> Ty -> [Expr] -> Checked ()
checkIntrinsic owner at op out xs = do
  let inputs = map exprTy xs
      failType = broken owner at "2" ("invalid " <> op <> " operands or result")
      assert ok = unless ok failType
      same expected actual = actual == expected || actual == never
      check args t = assert (length args == length xs && and (zipWith same args inputs) && t == out)
      arity n = assert (length xs == n)
      argsLike n = case inputs of
        [] -> failType
        x:_ -> arity n >> assert (all (same x) inputs)
      arithmetic = ["add","sub","mul"]
      numericFamily prefix = maybe False (`elem` arithmetic) (T.stripPrefix prefix op)
      isRef = case xs of Expr _ _ ERef{}:_ -> True; _ -> False
      known = T.unpack op `Set.member` supportedGenericLibfuncs
  case (op,inputs) of
    ("assert",_) -> check [bool,felt] unit
    ("panic_with_felt252",_) -> check [felt] never
    ("unsafe_panic",_) -> check [] never
    ("require_system",_) -> check [] unit
    ("get_builtin_costs",_) -> check [] (builtinCosts True)
    ("disabled_builtin_costs",_) -> check [] (builtinCosts False)
    ("try_withdraw_gas",_) -> check [] (option unit)
    ("withdraw_gas_all",_) -> check [builtinCosts True] (option unit)
    ("disabled_withdraw_gas",_) -> assert (out == option unit && inputs `elem` [[],[builtinCosts False]])
    ("gas_reserve_create",_) -> check [uint 128] (option (Named "GasReserve"))
    ("gas_reserve_utilize",_) -> check [Named "GasReserve"] unit
    ("pedersen",_) -> check [felt,felt] felt
    ("hades",_) -> check (replicate 3 felt) (TyTuple (replicate 3 felt))
    -- Lowering chooses the concrete syscall from the inferred return
    -- curve. The generic names are never standalone Sierra libfuncs.
    ("secp_generator",_) -> arity 0 >> assert (curveName out /= Nothing)
    _ | Just second <- lookup op [("secp256_ec_new_syscall",uint 256),
                                   ("secp256_ec_get_point_from_x_syscall",bool)] ->
          case out of
            App2 "Result" (App "Option" point) _ | Just _ <- curveName point ->
              check [uint 256,second] (result (option point) (array felt))
            _ -> failType
    ("felt252_div",_) -> check [felt,nonzero felt] felt
    ("byte_length_dec",_) -> check [bounded 0 31] (option (bounded 0 30))
    ("byte_length_sub_offset",_) -> check [bounded 0 31,bounded 0 30] (option (bounded 0 31))
    ("byte_append_info",_) -> check [bounded 1 61] (result (bounded 0 30) (bounded 0 30))
    ("byte_nonempty_index",_) -> check [bounded 0 30] (option (bounded 1 30))
    ("byte_index_inc",_) -> check [bounded 0 30] (option (bounded 0 30))
    ("byte_count",_) -> check [usize,bounded 0 30] usize
    _ | op `elem` ["bounded_int_add","bounded_int_sub","bounded_int_mul"] -> case inputs of
          [a,b] -> assert (boundedResult op a b == Just out)
          _ -> failType
    ("not",_) -> check [bool] bool
    ("serialize",[_,dest]) -> assert (dest == array felt && out == unit)
    ("deserialize",_) -> assert (inputs == [App "Span" felt] && nameOf out == "Option")
    ("array_new",_) -> arity 0 >> assert (nameOf out == "Array")
    ("array_init",_) -> case out of
      App "Array" ty -> assert (all (same ty) inputs)
      _ -> failType
    ("array_append",_) -> case inputs of
      [App "Array" itemTy,v] -> assert (same itemTy v && out == unit && isRef)
      _ -> failType
    ("array_len",_) -> arity 1 >> assert (out == usize)
    ("array_pop_front",_) -> case inputs of
      [App key t] -> assert (key `elem` ["Array","ArrayIter"] && out == option t && isRef)
      _ -> failType
    ("default",_) -> arity 0
    ("Box",_) -> case out of App "Box" x -> check [x] out; _ -> failType
    ("Nullable",_) -> case out of App "Nullable" x -> check [x] out; _ -> failType
    ("unbox",_) -> check [box out] out
    ("qm31_pack",_) -> check (replicate 4 m31) (Named "qm31")
    ("qm31_unpack",_) -> check [Named "qm31"] (TyFixedArray m31 4)
    ("u128_byte_reverse",_) -> check [uint 128] (uint 128)
    ("try_into",_) -> arity 1 >> assert (nameOf out == "Option")
    ("is_zero_result",[t]) -> assert (out == App "IsZeroResult" t)
    ("ec_point_mul",_) -> check [Named "EcPoint",felt] (Named "EcPoint")
    ("int_range_try_new",_) -> case out of
      App "IntRange" itemTy -> check [itemTy,itemTy] out
      _ -> failType
    ("int_range_pop_front",[App "IntRange" itemTy]) -> assert (out == option itemTy && isRef)
    ("div_rem",_) -> case inputs of
      [t,_] -> check [t,nonzero t] (TyTuple [t,t])
      _ -> failType
    _ | op `elem` ["get_available_gas","get_unspent_gas"] -> check [] (uint 128)
      | op `elem` ["trace","revoke_ap_tracking","redeposit_gas"] -> check [] unit
      | op `elem` ["lt","le","ge","gt","eq","ne"] -> argsLike 2 >> assert (out == bool)
      | op `elem` ["and","or","xor","div","mod"] <> arithmetic -> check [out,out] out
      | op `elem` ["bit_not","neg"] -> check [out] out
      | op `elem` ["is_zero","is_some","is_none","is_ok","is_err","is_empty"] ->
          arity 1 >> assert (out == bool)
      | any numericFamily ["checked_","overflowing_","result_overflowing_","wrapping_"] -> argsLike 2
      | op `elem` ["MAX","MIN","poseidon_new","execution_info","ec_state_init"] -> arity 0
      | op `elem` ["into","upcast","unwrap","unwrap_err","unwrap_syscall","nullable_deref","forward_snapshot",
                   "match_nullable","span","fixed_span","boxed_span","array_pop_front_consume","span_pop_front",
                   "span_pop_back","multi_pop_front","multi_pop_back","dict_squash","dict_entries","sqrt",
                   "pedersen_new","pedersen_finalize","poseidon_finalize","ec_x","ec_y","ec_finalize",
                   "set_block_number","set_block_timestamp","set_contract_address","set_caller_address"] -> arity 1
      | op `elem` ["array_get","array_at","unwrap_or","expect","wide_mul","bounded_int_div_rem","u512_div",
                   "inv_mod","pedersen_update","poseidon_update","dict_get","dict_entry","dict_finalize",
                   "ec_state_sub"] -> arity 2
      | op `elem` ["array_try_slice","array_slice","dict_insert","div_mod_n","mul_mod_n"] -> arity 3
      | op == "circuit_gate" -> assert (length xs `elem` [1,2])
      | op `elem` ["circuit_start","circuit_next","circuit_done","circuit_eval","circuit_modulus","circuit_output"] -> pure ()
      | known -> pure ()
      | otherwise -> broken owner at "7" ("unresolved intrinsic " <> op)

-- | After lifting loops, builtin and panic ABIs are explicit. Independently
-- check them by reverse reachability from each primitive requirement. Using
-- the operation specification, rather than the inference pass's solution,
-- also catches a spurious builtin circulating in a recursive component.
lintEffects :: (Expr -> (Set Ty, Bool)) -> Program -> Checked ()
lintEffects primitive program = do
  let functions = progFns program
      bodies = [(fnName f, descendants (fnBody f)) | f <- functions]
      callers = Map.fromListWith (<>) [(q,Set.singleton name)
                | (name,nodes) <- bodies, Expr _ _ (ECall callee _) <- nodes
                , q <- case callee of CallFn n _ -> [n]; CallCoupon n _ -> [n]; _ -> []]
      sources = Map.fromListWith (<>) [(key,Set.singleton name)
                | (name,nodes) <- bodies, node <- nodes
                , let (types,panics) = primitive node
                , key <- [Nothing | panics] <> map Just (Set.toList types)]
      ancestors seen [] = seen
      ancestors seen (q:rest)
        | Set.member q seen = ancestors seen rest
        | otherwise = ancestors (Set.insert q seen)
            (Set.toList (Map.findWithDefault Set.empty q callers) <> rest)
      required = Map.map (ancestors Set.empty . Set.toList) sources
  forM_ functions $ \fn -> do
    let q = fnName fn
        at = exprSpan (fnBody fn)
        needs = Map.keys (Map.filter (Set.member q) required)
        bs = fnImplicits fn
        expected = Set.fromList [t | Just t <- needs]
    unless (unique bs && Set.fromList bs == expected)
      (broken q at "4" ("implicit parameters disagree with reachable operations, expected " <>
                          decimal (map tyName (Set.toList expected)) <> ", found " <> decimal (map tyName bs)))
    when (fnNoPanic fn == (Nothing `elem` needs))
      (broken q at "4" "panic ABI disagrees with reachable operations")
