-- | The corelib operations with native lowering rules. These signatures
-- express relations between arguments before literal defaults, in particular
-- the target of Into/TryInto can be fixed by uses several statements later.
module HairyCairo.Front.Typecheck.Builtin (builtin, builtinCall, intrinsic, mutableRef, borrow) where

import Control.Monad (unless)
import Data.List (findIndex)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Resolve (itemScope, visibleFrom, withdrawGas)
import HairyCairo.Front.Syntax (Span)
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Typecheck.Infer
import HairyCairo.Front.Typecheck.Projection (isReference, isTemporary, mutableRef)
import HairyCairo.Front.Typecheck.Traits (projectTypes)
import HairyCairo.Front.Types

intrinsic :: Span -> Text -> Ty -> [Expr] -> Expr
intrinsic sp op ty = Expr ty sp . EIntrinsic op []

borrow :: Expr -> Expr
borrow e = Expr (TySnapshot (exprTy e)) (exprSpan e) (ESnapshot e)

builtin :: Env -> Span -> QualName -> [S.Expr Span] -> [Expr] -> TC Expr
builtin = builtinCall False

builtinCall :: Bool -> Env -> Span -> QualName -> [S.Expr Span] -> [Expr] -> TC Expr
builtinCall method env sp q raw args = do
  tys <- traverse (walk . exprTy) args
  let owner = lastName (QualName (itemScope q))
      n = lastName q
      metered = withdrawGas (index env)
      typed op ret = pure (intrinsic sp op ret args)
      exact op inputs ret = unifyList sp tys inputs >> typed op ret
      affine op inputs = do
        -- Both constructors perform the same curve check as their
        -- nonzero variant. Only the successful payload changes type.
        subject <- exact op inputs (option (nonzero point))
        key <- newVar
        let name = QualName ["Option"]
            just = intrinsic sp "into" point [Expr (nonzero point) sp (EVar key)]
            arm i pat payload = MatchArmC (PVariant name i pat)
              (Expr (option point) sp (EEnumVariant name i payload))
        pure (Expr (option point) sp (EMatch subject
          [arm 0 (PBind key) just, arm 1 PWild (Expr unit sp (ETuple []))]))
      unary op expected ret = exact op [expected] ret
      sized defaultTy = case raw of
        [] -> defaultTy
        [t] -> parseType env t
        _ -> semError sp "too many type arguments"
      castTo = case raw of
        [] -> freshType
        [a, b] -> do
          src <- parseType env a
          unifyList sp tys [src]
          parseType env b
        [t] -> parseType env t
        _ -> semError sp "invalid cast arguments"
      byRef op ret = case args of
        x : xs
          | method && isTemporary x -> do
              temp <- newVar
              let receiver = Expr (exprTy x) sp (ERef temp)
              pure (Expr ret sp (ELet (PBind temp) x (intrinsic sp op ret (receiver : xs))))
          | method || isReference x -> do
              ref <- mutableRef env x
              pure (intrinsic sp op ret (ref : xs))
          | otherwise -> semError sp "missing ref modifier for mutable receiver"
        _ -> semError sp "missing receiver"
      bySnap op ret = case (args, tys) of
        (x : xs, t : _) -> pure (intrinsic sp op ret ((if peel t == t then borrow x else x) : xs))
        _ -> semError sp "missing receiver"
      arr op ret = case tys of
        App "Array" _ : _ -> bySnap op ret
        _ -> typed op ret
      notSupported = outside sp ("unresolved call " <> nameText q <> " on (" <> T.intercalate ", " (map tyName tys) <> ")")
      asCollection t = case peel t of
        App "Array" v -> pure v
        App "Span" v -> pure v
        TyFixedArray v _ -> pure v
        TyVar _ -> do
          v <- freshType
          unify sp t (array v)
          pure v
        _ -> notSupported
      requireWidth t f = case integerWidth t of
        Just (signed, width) -> f signed width
        _ -> notSupported
      nextWidth signed w = (if signed then sint else uint) (2 * w)
      ctor1 tag a = sized (pure a) >>= \b -> unary tag b (App tag b)
      dictionary a = require sp "Felt252DictValue" [a]
      hashState t = case t of
        App "PedersenState" _ -> True
        _ -> t == Named "PoseidonState"
      fieldLike t = case t of
        TyVar _ -> True
        _ -> t == felt
      open t = case t of
        TyVar _ -> True
        _ -> False
      defaultCtor = case owner of
        "ArrayTrait" -> array <$> sized freshType
        "BoxTrait" -> box <$> sized freshType
        _ -> sized freshType
  -- A user-defined module may not become a builtin simply because its
  -- last component happens to match a prelude function.
  case q of
    QualName [trait,_] | trait `elem` ["Zero","One"] -> semError sp ("E0006: trait not found " <> trait)
    QualName ("core" : _) -> pure ()
    QualName [_] -> pure ()
    QualName [prefix,_] | prefix `elem`
      ["Array", "ArrayTrait", "SpanTrait", "BoxTrait", "NullableTrait", "Default", "Into", "TryInto"
      ,"OptionTrait", "ResultTrait", "Serde", "DivRem", "Zero", "One", "PartialEq", "Zeroable"
      ,"ByteArrayTrait", "Append", "Felt252DictTrait"] -> pure ()
    _ -> notSupported
  case (n, tys) of
    ("new", []) | owner `elem` ["ArrayTrait", "Array", "ArrayImpl"] -> defaultCtor >>= typed "array_new"
    (op,_) | op `elem` ["keccak_u256s_be_inputs","keccak_u256s_le_inputs"] ->
      exact op [App "Span" (uint 256)] (uint 256)
    ("cairo_keccak",_) -> do
      unifyList sp tys [array (uint 64),uint 64,usize]
      byRef n (uint 256)
    ("compute_keccak_byte_array",_) -> exact n [TySnapshot (Named "ByteArray")] (uint 256)
    ("u128_byte_reverse", _) -> exact n [uint 128] (uint 128)
    (op,_) | Just width <- lookup op [("compute_sha256_byte_array",32),("compute_sha512_byte_array",64)] ->
      exact op [TySnapshot (Named "ByteArray")] (TyFixedArray (uint width) 8)
    ("compute_sha256_u32_array",_) ->
      exact n [array (uint 32),uint 32,usize] (TyFixedArray (uint 32) 8)
    (op,_) | Just (name,width,upper) <- lookup op
                [ ("compute_sha256_u32_array_safe",("compute_sha256_u32_array",32,3))
                , ("compute_sha512_u64_array",("compute_sha512_u64_array",64,7))]
           , [input,tailWord,count] <- args -> do
      unifyList sp tys [array (uint width),uint width,bounded 0 upper]
      pure (intrinsic sp name (TyFixedArray (uint width) 8)
            [input,tailWord,intrinsic sp "upcast" usize [count]])
    (op,_) | Just (width,handle) <- lookup op [("sha256_state_handle_init",(32,"Sha256StateHandle")),("sha512_state_handle_init",(64,"Sha512StateHandle"))] ->
      exact op [box (TyFixedArray (uint width) 8)] (Named handle)
    (op,_) | Just (width,handle) <- lookup op [("sha256_state_handle_digest",(32,"Sha256StateHandle")),("sha512_state_handle_digest",(64,"Sha512StateHandle"))] ->
      exact op [Named handle] (box (TyFixedArray (uint width) 8))
    ("get_execution_info",[]) -> typed "execution_info" (execution 3)
    (getter,[]) | itemScope q `elem` [["core","starknet"],["core","starknet","info"]]
      , Just fields <- lookup getter
          [("get_caller_address",["caller_address"]),("get_contract_address",["contract_address"])
          ,("get_block_info",["block_info"]),("get_tx_info",["tx_info"])
          ,("get_block_number",["block_info","block_number"])
          ,("get_block_timestamp",["block_info","block_timestamp"])] -> do
        unless (null raw) (semError sp "execution information takes no generic arguments")
        let get [] value = pure value
            get (key:rest) value
              | App "Box" ty <- exprTy value, Just (False,fs) <- shape Map.empty ty
              , Just i <- findIndex ((== key) . fst) fs =
                  get rest (Expr (snd (fs !! i)) sp (EMember (intrinsic sp "unbox" ty [value]) i))
              | otherwise = lowError sp "invalid execution information layout"
        get fields (intrinsic sp "execution_info" (execution 3) [])
    ("get_generator_point",[]) | owner == "Secp256Trait" -> sized freshType >>= typed "secp_generator"
    ("secp256_ec_new_syscall",_) -> do
      pt <- sized freshType
      exact n [uint 256,uint 256] (result (option pt) (array felt))
    ("secp256_ec_get_point_from_x_syscall",_) -> do
      pt <- sized freshType
      exact n [uint 256,bool] (result (option pt) (array felt))
    ("mul",[pt,k]) | Just curve <- curveName pt -> do
      unify sp k (uint 256)
      typed (curve <> "_mul_syscall") (result pt (array felt))
    ("add",[pt,other]) | Just curve <- curveName pt -> do
      unify sp other pt
      typed (curve <> "_add_syscall") (result pt (array felt))
    ("get_coordinates",[pt]) | Just curve <- curveName pt ->
      typed (curve <> "_get_xy_syscall") (result (TyTuple [uint 256,uint 256]) (array felt))
    (op,_) | Just argType <- lookup op [("set_block_number",uint 64),("set_block_timestamp",uint 64),
                                        ("set_caller_address",Named "ContractAddress"),("set_contract_address",Named "ContractAddress")] ->
      exact op [argType] unit
    (op,[App "CircuitElement" a,App "CircuitElement" b]) | Just gate <- lookup op
      [("circuit_add","AddModGate"),("circuit_sub","SubModGate"),("circuit_mul","MulModGate")] ->
        typed "circuit_gate" (App "CircuitElement" (App2 gate a b))
    ("circuit_inverse",[App "CircuitElement" a]) -> typed "circuit_gate" (App "CircuitElement" (App "InverseGate" a))
    ("new_inputs",[TyTuple elements]) | not (null elements), let gates = [g | App "CircuitElement" g <- elements], length gates == length elements ->
      typed "circuit_start" (App "AddInputResult" (App "Circuit" (TyTuple gates)))
    ("next",[state@(App "AddInputResult" _),v]) -> do
      case v of
        TyFixedArray _ _ -> unify sp v (TyFixedArray u96 4)
        _ -> unify sp v (Named "u384")
      typed "circuit_next" state
    ("done",[App "AddInputResult" c]) -> typed "circuit_done" (App "CircuitData" c)
    ("eval",[App "CircuitData" c,m]) -> do
      unify sp m (Named "CircuitModulus")
      -- The failure token is checked and consumed immediately by lowering.
      typed "circuit_eval" (result (App "CircuitOutputs" c) (App "CircuitPartialOutputs" c))
    ("get_output",[App "CircuitOutputs" _,App "CircuitElement" _]) -> typed "circuit_output" (Named "u384")
    ("new", _) | owner == "EcPointTrait" -> affine "ec_point_try_new_nz" [felt,felt]
    ("new_from_x", _) | owner == "EcPointTrait" -> affine "ec_point_from_x_nz" [felt]
    ("new_nz", _) | owner == "EcPointTrait" -> exact "ec_point_try_new_nz" [felt,felt] (option (nonzero point))
    ("new_nz_from_x", _) | owner == "EcPointTrait" -> exact "ec_point_from_x_nz" [felt] (option (nonzero point))
    ("init", []) | owner == "EcStateTrait" -> typed "ec_state_init" (Named "EcState")
    ("add_mul", [Named "EcState",k,p]) -> unify sp k felt >> unify sp p (nonzero point) >> byRef "ec_state_add_mul" unit
    ("add", [Named "EcState",p]) -> unify sp p (nonzero point) >> byRef "ec_state_add" unit
    ("sub", [Named "EcState",p]) -> unify sp p (nonzero point) >> byRef "ec_state_sub" unit
    ("mul", [Named "EcPoint",_]) -> exact "ec_point_mul" [point,felt] point
    ("finalize", [Named "EcState"]) -> typed "ec_finalize" point
    ("finalize_nz", [Named "EcState"]) -> typed "ec_state_try_finalize_nz" (option (nonzero point))
    ("coordinates", [_]) -> exact "ec_point_unwrap" [nonzero point] (TyTuple [felt,felt])
    ("x", [_]) -> exact "ec_x" [nonzero point] felt
    ("y", [_]) -> exact "ec_y" [nonzero point] felt
    ("new", _) | owner == "QM31Trait" -> exact "qm31_pack" (replicate 4 m31) (Named "qm31")
    ("unpack", [Named "qm31"]) -> typed "qm31_unpack" (TyFixedArray m31 4)
    ("qm31_const", []) | length raw == 4 -> do
      coeffs <- traverse (constInteger env) raw
      unless (all (\x -> x >= 0 && x < 2147483647) coeffs)
        (semError sp "E2008: coefficient is out of range for m31")
      pure (Expr (Named "qm31") sp (EIntrinsic n (map (GConst . ConstInt) coeffs) []))
    (op, _) | op `elem` ["m31_add","m31_sub","m31_mul","m31_div"] ->
      exact op [m31, if op == "m31_div" then nonzero m31 else m31] m31
    (operation, _) | owner == "m31_ops", operation `elem` ["add","sub","mul","div"] ->
      exact ("m31_" <> operation) [m31, if operation == "div" then nonzero m31 else m31] m31
    (operation, _) | operation `elem` ["blake2s_compress","blake2s_finalize"] ->
      let block k = box (TyFixedArray (uint 32) k)
      in exact operation [block 8,uint 32,block 16] (block 8)
    ("new", [a]) | owner == "BoxTrait" -> ctor1 "Box" a
    ("new", [a]) | owner == "NullableTrait" -> ctor1 "Nullable" a
    ("new", [a]) | owner == "PedersenTrait" -> exact "pedersen_new" [felt] (App "PedersenState" a)
    ("new", []) | owner == "PoseidonTrait" -> typed "poseidon_new" (Named "PoseidonState")
    ("default", []) -> sized freshType >>= typed "default"
    ("zero_default", []) -> do
      item <- sized freshType
      dictionary item
      typed "default" item
    ("serialize", [x,out]) -> do
      a <- sized (pure (peel x))
      unify sp a (peel x)
      unify sp out (array felt)
      bySnap "serialize" unit
    ("deserialize", [s]) -> do
      unify sp s (App "Span" felt)
      a <- sized freshType
      typed "deserialize" (option a)
    ("append", [Named "ByteArray", v]) -> do
      unify sp v (TySnapshot (Named "ByteArray"))
      byRef "byte_array_append" unit
    ("concat", [a,b]) | owner == "ByteArrayTrait" || peel a == Named "ByteArray" -> do
      mapM_ (unify sp (TySnapshot (Named "ByteArray"))) [a,b]
      typed "byte_array_concat" (Named "ByteArray")
    ("rev", [t]) | peel t == Named "ByteArray" -> bySnap "byte_array_rev" (Named "ByteArray")
    ("clone", [t]) -> do
      require sp "Clone" [peel t]
      bySnap "clone" (peel t)
    ("append_span", [App "Array" item, window]) -> do
      unify sp window (App "Span" item)
      require sp "Clone" [item]
      require sp "Drop" [item]
      byRef "append_span" unit
    ("append", [a, v]) -> unify sp a (array v) >> byRef "array_append" unit
    ("span", [t]) | App "Box" (TySnapshot (TyFixedArray a k)) <- peel t, k > 0 ->
      bySnap "boxed_span" (App "Span" a)
    -- SpanToSpan in Cairo 2.22 returns a copy of the span. Reusing the
    -- array-to-span intrinsic here would create a nested span payload.
    ("span", [t]) | App "Span" _ <- peel t, [value] <- args ->
      pure (if t == peel t then value else Expr (peel t) sp (EDesnap value))
    ("span", [t]) -> do
      a <- asCollection t
      case peel t of
        TyFixedArray {} -> bySnap "fixed_span" (App "Span" a)
        _ -> bySnap "span" (App "Span" a)
    ("len", [t]) | peel t == Named "ByteArray" -> bySnap "byte_array_len" usize
    ("len", [t]) -> asCollection t >> arr "array_len" usize
    ("is_empty", [t]) -> asCollection t >> arr "is_empty" bool
    ("at", [t, k]) | peel t == Named "bytes31" -> unify sp k usize >> bySnap "byte_at" (uint 8)
    ("at", [t, k]) | peel t == Named "ByteArray" -> unify sp k usize >> bySnap "byte_array_at" (option (uint 8))
    (op, [t, k]) | op `elem` ["get", "at"], nameOf t /= "Felt252Dict" -> do
      a <- asCollection t
      unify sp k usize
      arr ("array_" <> op) (if op == "at" then TySnapshot a else option (box (TySnapshot a)))
    ("slice", [t, i, len]) -> do
      a <- asCollection t
      mapM_ (unify sp usize) [i, len]
      arr "array_slice" (App "Span" a)
    (op, [App "Span" a]) | op `elem` ["pop_front","pop_back"] -> byRef ("span_" <> op) (option (TySnapshot a))
    ("pop_front", [App "Array" a]) -> byRef "array_pop_front" (option a)
    ("pop_front_consume", [t@(App "Array" a)]) -> typed "array_pop_front_consume" (option (TyTuple [t, a]))
    (operation, [App "Span" a]) | operation `elem` ["multi_pop_back","multi_pop_front"], [k] <- raw -> do
      amount <- constInteger env k
      unless (amount >= 1 && amount <= 32767) (outside sp "invalid multi-pop width")
      byRef operation (option (TySnapshot (box (TyFixedArray a amount))))
    ("panic_with_byte_array", [a]) -> do
      unify sp a (TySnapshot (Named "ByteArray"))
      pure (intrinsic sp "format_panic_data" never args)
    ("fmt", [TySnapshot source,fmt]) | owner `elem` ["Display","Debug","LowerHex"] -> do
      let fmtTy = Named "Formatter"
          out = result unit (Named "Error")
      unify sp fmt fmtTy
      case args of
        [x,y] -> do
          let value = Expr source sp (EDesnap x)
              base = Expr (uint 256) sp (ELit (if owner == "LowerHex" then 16 else 10))
              as target = intrinsic sp "into" target [value]
              unsigned = pure (intrinsic sp "format_unsigned" out [as (uint 256), y, base])
          case source of
            Named "bool" | owner /= "LowerHex" -> pure (intrinsic sp "format_bool" out [value,y])
            Named "ByteArray" | owner /= "LowerHex" -> do
              let debug = Expr bool sp (EEnumVariant (QualName ["bool"]) (if owner == "Debug" then 1 else 0) (Expr unit sp (ETuple [])))
              pure (intrinsic sp "format_text" out [x,y,debug])
            Named "felt252" -> unsigned
            TyVar _ -> unsigned
            _ | Just (True,_) <- integerWidth source, owner /= "LowerHex" ->
                  pure (intrinsic sp "format_signed" out [as (sint 128),y])
              | Just (False,w) <- integerWidth source, w <= 128 ->
                  let radix = Expr (nonzero source) sp (ELit (if owner == "LowerHex" then 16 else 10))
                  in pure (intrinsic sp ("format_" <> nameOf source) out [x,y,radix])
              | Just (False,w) <- integerWidth source, w <= 256 -> unsigned
              | TyFixedArray item _ <- source, owner == "Debug" ->
                  pure (Expr out sp (ECall (CallFn (QualName ["core","native","debug_fixed_array"]) [GType item])
                    [intrinsic sp "fixed_span" (App "Span" item) [x],y]))
              | Named wrapper <- source, wrapper `elem` ["ContractAddress","ClassHash","EthAddress","StorageAddress"]
              , owner /= "Display" ->
                  pure (intrinsic sp "format_unsigned" out [intrinsic sp "into" (uint 256) [as felt], y, base])
              -- Only a type without an implementation arrives here.
              | otherwise -> semError sp ("no implementation of core::fmt::" <> owner <> "::<" <> tyName source <> ">"
                  <> (if owner == "Debug" then ". Add #[derive(Debug)] to the type" else ""))
        _ -> notSupported
    ("byte_index_inc",_) | scope env == ["core","native"] ->
      exact n [bounded 0 30] (option (bounded 0 30))
    ("byte_length_dec",_) | scope env == ["core","native"] ->
      exact n [bounded 0 31] (option (bounded 0 30))
    ("byte_length_sub_offset",_) | scope env == ["core","native"] ->
      exact n [bounded 0 31,bounded 0 30] (option (bounded 0 31))
    ("byte_append_info",_) | scope env == ["core","native"] ->
      exact n [bounded 1 61] (result (bounded 0 30) (bounded 0 30))
    ("byte_nonempty_index",_) | scope env == ["core","native"] ->
      exact n [bounded 0 30] (option (bounded 1 30))
    ("byte_count",_) | scope env == ["core","native"] ->
      exact n [usize,bounded 0 30] usize
    -- Source calls require AddHelper/SubHelper/MulHelper witnesses. Only generated
    -- corelib code instantiates the checked primitive directly.
    (op,[lhs,rhs]) | scope env == ["core","native"], null raw
                   , op `elem` ["bounded_int_add","bounded_int_sub","bounded_int_mul"] ->
      case boundedResult op lhs rhs of
        Just out -> typed op out
        Nothing -> semError sp "unrepresentable bounded integer interval"
    (op, [a,b,c]) | op `elem` ["append_word","append_word_rev"] -> do
      unifyList sp [a,b,c] [Named "ByteArray",felt,usize]
      byRef op unit
    ("append_byte", [t, v]) -> unify sp t (Named "ByteArray") >> unify sp v (uint 8) >> byRef "append_byte" unit
    ("unbox", [App "Box" a]) -> typed "unbox" a
    ("deref", [App "Box" a]) -> typed "unbox" a
    ("deref", [TySnapshot a]) | [value] <- args ->
      require sp "Copy" [a] >> pure (Expr a sp (EDesnap value))
    ("unbox", [TySnapshot (App "Box" a)]) -> require sp "Copy" [a] >> typed "unbox" a
    ("as_snapshot", [t]) | App tag a <- peel t, tag `elem` ["Box", "Nullable"] ->
      bySnap "forward_snapshot" (App tag (TySnapshot a))
    ("deref", [App "Nullable" a]) -> typed "nullable_deref" a
    ("null", []) -> sized freshType >>= typed "default" . App "Nullable"
    ("match_nullable", [App "Nullable" a]) -> do
      sized (pure a) >>= unify sp a
      typed "match_nullable" (App "FromNullableResult" a)
    ("is_null", [t]) | App "Nullable" a <- peel t -> do
      -- Only inspect the pointer. The original payload may be non-Copy.
      self <- bySnap "forward_snapshot" (App "Nullable" (TySnapshot a))
      let value = intrinsic sp "match_nullable" (App "FromNullableResult" (TySnapshot a)) [self]
          arm i b = MatchArmC (PVariant (QualName ["FromNullableResult"]) i PWild)
                     (Expr bool sp (EEnumVariant (QualName ["bool"]) b (Expr unit sp (ETuple []))))
      pure (Expr bool sp (EMatch value [arm 0 1,arm 1 0]))
    ("unwrap", [App "Option" a]) -> typed "unwrap" a
    ("unwrap", [App2 "Result" a _]) -> typed "unwrap" a
    ("unwrap_syscall", [App2 "Result" a _]) -> typed "unwrap_syscall" a
    ("unwrap_err", [App2 "Result" _ b]) -> typed "unwrap_err" b
    ("unwrap_or", [App "Option" a, b]) -> unify sp a b >> typed "unwrap_or" a
    ("unwrap_or", [App2 "Result" a _, b]) -> unify sp a b >> typed "unwrap_or" a
    ("expect", [App "Option" a, b]) -> unify sp b felt >> typed "expect" a
    ("expect", [App2 "Result" a _, b]) -> unify sp b felt >> typed "expect" a
    (op, [App "Option" _]) | op `elem` ["is_some", "is_none"] -> bySnap op bool
    (op, [App2 "Result" _ _]) | op `elem` ["is_ok", "is_err"] -> bySnap op bool
    ("into", [_]) -> castTo >>= typed "into"
    ("try_into", [src]) -> do
      target <- castTo >>= walk
      if target == Named "CircuitModulus"
        then unify sp src (TyFixedArray u96 4) >> typed "circuit_modulus" (option target)
        else typed "try_into" (option target)
    ("upcast", [_]) -> castTo >>= typed "upcast"
    ("bounded_int_is_zero", [a]) -> typed "is_zero_result" (App "IsZeroResult" a)
    ("is_zero", [a]) | owner `elem` ["bounded_int","zeroable"] -> typed "is_zero_result" (App "IsZeroResult" a)
    ("is_zero", [a]) | peel a `elem` [point,nonzero point] -> semError sp "E0002: is_zero is not defined for an EC point"
    (op, [_]) | method && op `elem` ["is_zero","is_non_zero","is_one","is_non_one"] ->
      semError sp ("E0002: method not found " <> op)
    (op, [a,b]) | op == "bounded_int_div_rem" || (op == "div_rem" && owner == "bounded_int") -> do
      (lhs,rhs) <- case raw of
        [x,y] -> (,) <$> parseType env x <*> parseType env y
        [] -> case b of
          App "NonZero" x -> pure (a,x)
          _ -> notSupported
        _ -> semError sp "bounded div_rem requires two operand types"
      unifyList sp [a,b] [lhs,nonzero rhs]
      case (integerRange lhs,integerRange rhs) of
        (Just (lo,hi),Just (rlo,rhi)) | lo >= 0, rlo >= 0, rhi > 0 -> do
          let qTy = bounded (lo `quot` rhi) (hi `quot` max rlo 1)
              rTy = bounded 0 (rhi - 1)
          -- Internally supplied library routines instantiate the primitive
          -- directly. Source calls need a matching associated-type witness.
          unless (scope env == ["core","native"]) $ do
            declared <- projectTypes env sp (QualName ["core","internal","bounded_int","DivRemHelper"])
                          [lhs,rhs] ["DivT","RemT"]
            unifyList sp declared [qTy,rTy]
          typed "bounded_int_div_rem" (TyTuple [qTy,rTy])
        _ -> semError sp "bounded div_rem requires nonnegative ranges and a nonzero divisor"
    ("div_rem", [a,b]) -> unify sp b (nonzero a) >> typed "div_rem" (TyTuple [a,a])
    ("felt252_div", _) -> exact "felt252_div" [felt, nonzero felt] felt
    ("wide_mul", [a,b]) -> do
      unless (null raw) (traverse (parseType env) raw >>= unifyList sp [a,b])
      unify sp a b
      operand <- walk a
      requireWidth operand (\sig w -> typed "wide_mul" (nextWidth sig w))
    ("sqrt", [a]) -> requireWidth a (\_ w -> typed "sqrt" (uint (max 8 (w `div` 2))))
    ("u512_safe_div_rem_by_u256", _) -> exact "u512_div" [uint 512, nonzero (uint 256)] (TyTuple [uint 512, uint 256])
    ("u256_inv_mod", _) -> exact "inv_mod" [uint 256, nonzero (uint 256)] (option (nonzero (uint 256)))
    ("u256_mul_mod_n", _) -> exact "mul_mod_n" [uint 256, uint 256, nonzero (uint 256)] (uint 256)
    ("u256_div_mod_n", _) -> exact "div_mod_n" [uint 256, uint 256, nonzero (uint 256)] (option (uint 256))
    (op,[_,_]) | q == QualName ["core","integer",op], (word, rest) <- T.breakOn "_" op
               , let t = Named word
               , Just (False,w) <- integerWidth t, w <= 256
               , let suffix = T.drop 1 rest ->
      let binary name ty = do
            if "checked_" `T.isPrefixOf` suffix
              then unless (visibleFrom (index env) (scope env) ["core","integer"] S.VisDefault)
                     (semError sp ("private function " <> nameText q))
              else unless ("corelib-internal-use" `elem` activeFeatures env)
                     (semError sp ("deprecated function " <> nameText q <> " requires feature corelib-internal-use"))
            exact name [t,t] ty
      in case suffix of
        _ | suffix `elem` ["checked_add","checked_sub"] || (w >= 128 && suffix == "checked_mul") ->
              binary suffix (option t)
          | w <= 128 && suffix `elem` ["wrapping_add","wrapping_sub"] -> binary suffix t
          | w <= 128 && suffix `elem` ["overflowing_add","overflowing_sub"] ->
              binary ("result_" <> suffix) (result t t)
          | (w == 256 && suffix `elem` ["overflowing_add","overflowing_sub"])
              || (w >= 128 && suffix == "overflowing_mul") -> binary suffix (TyTuple [t,bool])
          | otherwise -> notSupported
    (op,[a,b]) | op `elem` [mode <> "_" <> kind | mode <- ["checked","wrapping","overflowing"], kind <- ["add","sub","mul"]] -> do
      unify sp a b
      typed op (if "checked" `T.isPrefixOf` op then option a else if "wrapping" `T.isPrefixOf` op then a else TyTuple [a, bool])
    ("pedersen", _) -> exact "pedersen" [felt,felt] felt
    ("hades_permutation", _) -> exact "hades" [felt,felt,felt] (TyTuple [felt,felt,felt])
    ("poseidon_hash_span", _) -> exact "poseidon_hash_span" [App "Span" felt] felt
    -- Only a field element is hashed as it is. Other types have an impl of Hash.
    ("update_with", [state, v]) | hashState state, not (fieldLike v) -> outside sp ("update_with on " <> tyName v)
    (op,[state@(App "PedersenState" _), v]) | op `elem` ["update", "update_with"] -> unify sp v felt >> typed "pedersen_update" state
    ("finalize", [App "PedersenState" _]) -> typed "pedersen_finalize" felt
    (op,[state@(Named "PoseidonState"), v]) | op `elem` ["update", "update_with"] -> unify sp v felt >> typed "poseidon_update" state
    ("finalize", [Named "PoseidonState"]) -> typed "poseidon_finalize" felt
    ("assert", _) -> exact "assert" [bool,felt] unit
    ("panic", [a]) -> unify sp a (array felt) >> pure (Expr never sp (EPanic (head args)))
    ("panic_with_felt252", _) -> exact "panic_with_felt252" [felt] never
    ("unsafe_panic", _) -> exact "unsafe_panic" [] never
    ("revoke_ap_tracking", _) -> exact "revoke_ap_tracking" [] unit
    ("require_implicit", []) | q == QualName ["core","internal","require_implicit"], [arg] <- raw -> do
      ty <- parseType env arg
      if ty == Named "System" then typed "require_system" unit
        else outside sp ("required implicit " <> tyName ty)
    ("print_byte_array_as_string", _) -> exact n [TySnapshot (Named "ByteArray")] unit
    ("print_felt252", _) -> exact n [felt] unit
    ("print", [t])
      | owner /= "PrintTrait" || nameOf t == "Array" -> exact "print" [array felt] unit
      | t == felt -> typed "print_felt252" unit
      | t == bool -> typed "print_bool" unit
      | t == uint 256 -> typed "print_u256" unit
      | t == Named "ContractAddress" || open t || maybe False ((<= 128) . snd) (integerWidth t) ->
          pure (intrinsic sp "print_felt252" unit [intrinsic sp "into" felt args])
      | otherwise -> notSupported
    ("print", _) -> exact "print" [array felt] unit
    ("trace", []) | [k] <- raw -> do
      i <- constInteger env k
      pure (Expr unit sp (EIntrinsic "trace" [GConst (ConstInt i)] []))
    ("get_available_gas", []) -> typed n (uint 128)
    ("get_unspent_gas", []) -> typed n (uint 128)
    ("get_builtin_costs", []) -> typed (if metered then n else "disabled_builtin_costs") (builtinCosts metered)
    ("withdraw_gas", []) -> typed (if metered then "try_withdraw_gas" else "disabled_withdraw_gas") (option unit)
    ("withdraw_gas_all", _) -> exact (if metered then "withdraw_gas_all" else "disabled_withdraw_gas")
                                [builtinCosts metered] (option unit)
    ("redeposit_gas", []) -> typed n unit
    ("gas_reserve_create", _) -> exact n [uint 128] (option (Named "GasReserve"))
    ("gas_reserve_utilize", _) -> exact n [Named "GasReserve"] unit
    ("get", [App "Felt252Dict" a, key]) -> do
      dictionary a
      require sp "Copy" [a]
      unify sp key felt
      byRef "dict_get" a
    ("insert", [App "Felt252Dict" a, key, v]) -> do
      dictionary a
      require sp "Destruct" [a]
      unify sp key felt
      unify sp v a
      byRef "dict_insert" unit
    ("entry", [App "Felt252Dict" a, key]) -> do
      dictionary a
      unify sp key felt
      typed "dict_entry" (TyTuple [App "Felt252DictEntry" a, a])
    ("finalize", [App "Felt252DictEntry" a, v]) -> do
      dictionary a
      unify sp v a
      typed "dict_finalize" (App "Felt252Dict" a)
    ("squash", [App "Felt252Dict" a]) ->
      dictionary a >> typed "dict_squash" (App "SquashedFelt252Dict" a)
    ("into_entries", [App "SquashedFelt252Dict" a]) -> typed "dict_entries" (array (TyTuple [felt,a,a]))
    ("storage_base_address_from_felt252", _) -> exact n [felt] (Named "StorageBaseAddress")
    ("storage_address_from_base", _) -> exact n [Named "StorageBaseAddress"] (Named "StorageAddress")
    ("storage_address_from_base_and_offset", _) -> exact n [Named "StorageBaseAddress", uint 8] (Named "StorageAddress")
    (op, []) | Just ty <- lookup op [("bytes31_const", "bytes31"), ("contract_address_const", "ContractAddress"), ("class_hash_const", "ClassHash"), ("storage_base_address_const", "StorageBaseAddress")], [k] <- raw -> do
      i <- constInteger env k
      pure (Expr (Named ty) sp (EIntrinsic op [GConst (ConstInt i)] []))
    (op, _) | Just (ins,out) <- lookup op syscalls -> exact op ins (result out (array felt))
    _ -> notSupported
  where
    point = Named "EcPoint"
    syscalls =
      let spanF = App "Span" felt
          address = Named "ContractAddress"
          hash = Named "ClassHash"
          slot = Named "StorageAddress"
      in [ ("get_execution_info_syscall",([],execution 1))
         , ("get_execution_info_v2_syscall",([],execution 2))
         , ("get_execution_info_v3_syscall",([],execution 3))
         , ("keccak_syscall", ([App "Span" (uint 64)], uint 256))
         , ("sha256_process_block_syscall", ([Named "Sha256StateHandle",box (TyFixedArray (uint 32) 16)],Named "Sha256StateHandle"))
         , ("sha512_process_block_syscall", ([Named "Sha512StateHandle",box (TyFixedArray (uint 64) 16)],Named "Sha512StateHandle"))
         , ("storage_read_syscall", ([uint 32,slot],felt))
         , ("storage_write_syscall", ([uint 32,slot,felt],unit))
         , ("emit_event_syscall", ([spanF,spanF],unit))
         , ("send_message_to_l1_syscall", ([felt,spanF],unit))
         , ("call_contract_syscall", ([address,felt,spanF],spanF))
         , ("library_call_syscall", ([hash,felt,spanF],spanF))
         , ("replace_class_syscall", ([hash],unit))
         , ("deploy_syscall", ([hash,felt,spanF,bool],TyTuple [address,spanF]))
         , ("get_class_hash_at_syscall", ([address],hash))
         , ("meta_tx_v0_syscall", ([address,felt,spanF,spanF],spanF))
         , ("get_block_hash_syscall", ([uint 64],felt))
         ]
