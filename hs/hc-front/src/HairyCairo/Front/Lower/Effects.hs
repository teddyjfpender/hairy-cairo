-- | Infer builtins and the panic ABI over the call graph. A metered recursive
-- SCC pays at every member entry, including lifted loop back edges.
module HairyCairo.Front.Lower.Effects (inferEffects) where

import Control.Monad (forM, when)
import Data.Graph (SCC (..), stronglyConnComp)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Mono (calls, descendants)
import HairyCairo.Front.Types

type Effects = (Set Ty, Bool)

union :: Effects -> Effects -> Effects
union (a,p) (b,q) = (a <> b, p || q)

inferEffects :: Bool -> Program -> Either FrontError Program
inferEffects metered p = do
  let fns = progFns p
      graph = [(fnName f, fnName f, calls (fnBody f)) | f <- fns]
      recursive = Set.fromList [q | CyclicSCC group <- stronglyConnComp graph, q <- group]
      pay f = metered && Set.member (fnName f) recursive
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
      order = map Named ["RangeCheck", "RangeCheck96", "Bitwise", "EcOp", "SegmentArena", "GasBuiltin", "Pedersen", "Poseidon", "AddMod", "MulMod", "System"]
  annotated <- forM fns $ \f -> do
    case [sp | Expr _ sp (EIntrinsic "gas_reserve_create" _ _) <- descendants (fnBody f)] of
      sp : _ | not metered -> semError sp "gas_reserve_create is unavailable with gas disabled"
      _ -> pure ()
    let (bs, canPanic) = Map.findWithDefault (mempty, False) (fnName f) solved
    when (fnNoPanic f && canPanic) (semError (exprSpan (fnBody f)) ("nopanic function may panic: " <> nameText (fnName f)))
    pure f {fnBody = withGas f, fnImplicits = filter (`Set.member` bs) order, fnNoPanic = not canPanic}
  pure p {progFns = annotated}

effects :: Expr -> Effects
effects e = case exprKind e of
  EPanic _ -> (mempty, True)
  ECall (CallExtern q _) _ -> (Set.fromList [rc | lastName q == "bounded_int_guarantee_verify"], False)
  EIntrinsic op _ args ->
    let ty = case args of x : _ -> exprTy x; _ -> exprTy e
        integer = case integerWidth ty of Just _ -> True; _ -> False
        arithmetic = op `elem` ["add", "sub", "mul", "div", "mod", "neg"]
        math = arithmetic || op `elem` ["le","lt","ge","gt","sqrt","div_rem","wide_mul"]
              || any (`T.isPrefixOf` op) ["checked_", "wrapping_", "overflowing_"]
        syscall = ("_syscall" `T.isSuffixOf` op && op /= "unwrap_syscall") || op `elem` ["execution_info","secp_generator"]
        dict = "dict_" `T.isPrefixOf` op || nameOf (exprTy e) == "Felt252Dict"
        check = (math && integer && (op /= "wide_mul" || ty `elem` [uint 128,uint 256]))
             || op `elem` ["withdraw_gas","array_get","array_at","array_slice","array_try_slice","u512_div","inv_mod","div_mod_n","multi_pop_back"
                          ,"append_byte","byte_array_at","byte_at","storage_base_address_from_felt252","gas_reserve_create"]
             || (op == "try_into" && case exprTy e of App "Option" (App "NonZero" _) -> False; _ -> True)
             || (op == "into" && ty == felt && exprTy e == uint 256)
             || op `elem` ["ec_point_from_x_nz", "qm31_unpack"]
             || dict
        builtins = [rc | check]
          <> [Named "SegmentArena" | dict]
          <> [gas | syscall || dict || op `elem` ["withdraw_gas","get_available_gas","get_unspent_gas","gas_reserve_create","gas_reserve_utilize"]]
          <> [Named "Bitwise" | op == "u128_byte_reverse" || (ty /= bool && op `elem` ["and","or","xor"])]
          <> [Named "Pedersen" | op `elem` ["pedersen","pedersen_update"]]
          <> [Named "Poseidon" | op `elem` ["hades","poseidon_hash_span","poseidon_update","poseidon_finalize"]]
          <> [Named "System" | syscall]
          <> [Named "RangeCheck96" | op `elem` ["circuit_start","circuit_eval","circuit_output"]]
          <> [Named "AddMod" | op == "circuit_eval"]
          <> [Named "MulMod" | op == "circuit_eval"]
          <> [Named "EcOp" | op == "ec_state_add_mul"]
        canPanic = (arithmetic && integer) || (op == "div" && ty == Named "qm31")
          || (op == "div_rem" && case integerWidth ty of Just (True,_) -> True; _ -> False)
          || op `elem` ["circuit_next","circuit_done","execution_info","secp_generator","withdraw_gas","panic_with_felt252","assert","unwrap","unwrap_err","unwrap_syscall","expect","array_at","array_slice"
                       ,"nullable_deref","byte_at","byte_array_at","append_byte"]
    in (Set.fromList builtins, canPanic)
  _ -> (mempty, False)
