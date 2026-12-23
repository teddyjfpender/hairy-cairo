import HairyCairoChecker.SierraCasm.DescribedProofs

/-! # Proofs of the described signatures

One theorem for each goal of `DescribedGoals` that holds, at the strongest grade that is
proved, together with a proof that the operation has a meaning. `tools/check_described.lean`
lists the goals without a theorem. `make test-lean` runs it.

Three kinds of result cannot be typed from the relation of one operation alone, and stop
at `sized`: cells that come from memory (`unbox`, `felt252_dict_entry_get`), answers of a
builtin or of the operating system, and gas that a call or a refund returns.
-/

namespace HairyCairoChecker.V1.Described

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

-- For looking up a name near the end of the registry.
set_option maxRecDepth 4000

/-! ## Moves, locals and structs -/

theorem store_temp.done : Done (store_temp.Goal .typed) store_temp.Applies :=
  generic (fun _ => .storeTemp) family (fun _ => rfl) fun T _ => .eq (move T) rfl rfl

theorem rename.done : Done (rename.Goal .typed) rename.Applies :=
  generic (fun _ => .rename) family (fun _ => rfl) fun T _ => .eq (move T) rfl rfl

theorem dup.done : Done (dup.Goal .typed) dup.Applies :=
  generic (fun _ => .dup) family (fun _ => rfl) fun T _ => .eq (copy T) rfl rfl

theorem snapshot_take.done : Done (snapshot_take.Goal .typed) snapshot_take.Applies :=
  generic (fun _ => .dup) family (fun _ => rfl) fun T _ => .eq (copy T) rfl rfl

theorem drop.done : Done (drop.Goal .typed) drop.Applies :=
  generic (fun _ => .drop) family (fun _ => rfl) fun T _ => .eq (erase T) rfl rfl

theorem coupon_refund.done : Done (coupon_refund.Goal .typed) coupon_refund.Applies :=
  generic (fun _ => .drop) family (fun _ => rfl) fun T _ => .eq (erase T) rfl rfl

theorem store_local.done : Done (store_local.Goal .typed) store_local.Applies :=
  generic (fun _ => .storeLocal) family (fun _ => rfl) fun T u => .eq (store T u) rfl rfl

theorem branch_align.done : Done (branch_align.Goal .typed) branch_align.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .eq Safe.skip rfl rfl, means (i := .branchAlign 0) family ⟨0, rfl⟩⟩

theorem finalize_locals.done : Done (finalize_locals.Goal .typed) finalize_locals.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .eq Safe.skip rfl rfl, means (i := .finalizeLocals 0) family ⟨0, rfl⟩⟩

theorem alloc_local.done : Done (alloc_local.Goal .typed) alloc_local.Applies :=
  ⟨fun T _ => meets family fun _ ⟨_, e⟩ => e ▸ .eq (reserve T.size) rfl rfl,
    felt, rfl, means (i := .allocLocal 0 1) family ⟨0, rfl⟩⟩

theorem jump.done : Done (jump.Goal .typed) jump.Applies :=
  only .jump family rfl (.of Safe.skip rfl rfl)

theorem disable_ap_tracking.done : Done (disable_ap_tracking.Goal .typed) disable_ap_tracking.Applies :=
  only .passthrough family rfl (.of (same []) rfl rfl)

theorem enable_ap_tracking.done : Done (enable_ap_tracking.Goal .typed) enable_ap_tracking.Applies :=
  only .passthrough family rfl (.of (same []) rfl rfl)

theorem revoke_ap_tracking.done : Done (revoke_ap_tracking.Goal .typed) revoke_ap_tracking.Applies :=
  only .revokeAp family rfl (.of (same []) rfl rfl)

theorem struct_construct.done : Done (struct_construct.Goal .typed) struct_construct.Applies :=
  ⟨fun Ts _ => (only .structConstruct family rfl (.eq (Safe.pack Ts) rfl rfl)).holds,
    [], rfl, means (i := .structConstruct) family rfl⟩

theorem struct_deconstruct.done : Done (struct_deconstruct.Goal .typed) struct_deconstruct.Applies :=
  ⟨fun Ts u => (only (.structDeconstruct _) family rfl (.eq (Safe.unpack Ts u) rfl rfl)).holds,
    [], rfl, means (i := .structDeconstruct []) family rfl⟩

theorem struct_snapshot_deconstruct.done : Done (struct_snapshot_deconstruct.Goal .typed) struct_snapshot_deconstruct.Applies :=
  ⟨fun Ts u => (only (.structDeconstruct _) family rfl (.eq (Safe.unpack Ts u) rfl rfl)).holds,
    [], rfl, means (i := .structDeconstruct []) family rfl⟩

theorem struct_boxed_deconstruct.done : Done (struct_boxed_deconstruct.Goal .typed) struct_boxed_deconstruct.Applies :=
  ⟨fun Ts _ => meets family fun _ e => e ▸ boxedFields Ts,
    [], rfl, means (i := .boxedStruct []) family rfl⟩

theorem unwrap_non_zero.done : Done (unwrap_non_zero.Goal .typed) unwrap_non_zero.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun T _ => .eq (unwrapped T) rfl rfl

theorem bounded_int_wrap_non_zero.done :
    Done (bounded_int_wrap_non_zero.Goal .sized) bounded_int_wrap_non_zero.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun T u => .eq (sizeOnly T u) rfl
    (by change [[count (nonzero T)]] = [[Shape.cells T.size]]; rw [count, nonzero_size])

/-! ## Enums -/

theorem enum_init.done : Done (enum_init.Goal .typed) enum_init.Applies :=
  ⟨fun _ _ _ => meets family fun _ ⟨_, _, low, e, i⟩ => i ▸ injected low e,
    [felt], 0, rfl, means (i := .enumInit 0 0) family ⟨1, by decide, by decide, rfl, rfl⟩⟩

theorem enum_match.done : Done (enum_match.Goal .typed) enum_match.Applies :=
  ⟨fun _ u => meets family (chosenMatch u), [felt], rfl, means (i := .enumMatchOne 1) family rfl⟩

theorem enum_snapshot_match.done : Done (enum_snapshot_match.Goal .typed) enum_snapshot_match.Applies :=
  ⟨fun _ u => meets family (chosenMatch u), [felt], rfl, means (i := .enumMatchOne 1) family rfl⟩

theorem enum_match_v2.done : Done (enum_match_v2.Goal .typed) enum_match_v2.Applies :=
  ⟨fun _ u => meets family fun _ ⟨small, _, e⟩ => e ▸ chosenMatchV2 (by simpa using small) u,
    [felt], rfl, means (i := .enumV2 false [1] #[]) family ⟨by decide, #[], rfl⟩⟩

theorem enum_from_bounded_int.done : Done (enum_from_bounded_int.Goal .sized) enum_from_bounded_int.Applies :=
  ⟨fun _ _ => meets family fun _ ⟨pos, _, empty, e⟩ => e ▸ indexed (by simpa using pos) empty,
    [.unit], rfl, means (i := .indexEnum 1) family ⟨by decide, by decide, by simp [Shape.size], rfl⟩⟩

/-! ## Arrays and boxes -/

theorem array_new.done : Done (array_new.Goal .typed) array_new.Applies :=
  generic (fun _ => .arrayNew) family (fun _ => rfl) fun _ _ => .of newArray rfl rfl

theorem array_append.done : Done (array_append.Goal .typed) array_append.Applies :=
  generic (fun _ => .arrayAppend) family (fun _ => rfl) fun T u =>
    .of (append T.size) (subsCons rfl (subsCons (toCells u) rfl)) rfl

theorem array_len.done : Done (array_len.Goal .sized) array_len.Applies :=
  ⟨fun T _ => meets family fun _ ⟨_, _, e⟩ => e ▸ .of (Safe.length T.size) rfl rfl,
    felt, rfl, means (i := .arrayLen 1) family ⟨by decide, by decide, rfl⟩⟩

theorem array_get.done : Done (array_get.Goal .typed) array_get.Applies :=
  generic (fun T => .arrayGet T.size) family (fun _ => rfl) fun T _ => .of (Safe.get T.size) rfl rfl

theorem array_slice.done : Done (array_slice.Goal .typed) array_slice.Applies :=
  generic (fun T => .arraySlice T.size) family (fun _ => rfl) fun T _ => .of (slice T.size) rfl rfl

theorem array_pop_front.done : Done (array_pop_front.Goal .typed) array_pop_front.Applies :=
  generic (fun T => .arrayPopFront T.size false) family (fun _ => rfl) fun T _ => .of (popFront T.size false) rfl rfl

theorem array_pop_front_consume.done : Done (array_pop_front_consume.Goal .typed) array_pop_front_consume.Applies :=
  generic (fun T => .arrayPopFront T.size true) family (fun _ => rfl) fun T _ => .of (popFront T.size true) rfl rfl

theorem array_snapshot_pop_front.done : Done (array_snapshot_pop_front.Goal .typed) array_snapshot_pop_front.Applies :=
  generic (fun T => .arrayPopFront T.size false) family (fun _ => rfl) fun T _ => .of (popFront T.size false) rfl rfl

theorem array_snapshot_pop_back.done : Done (array_snapshot_pop_back.Goal .typed) array_snapshot_pop_back.Applies :=
  generic (fun T => .arrayPopBack T.size) family (fun _ => rfl) fun T _ => .of (popBack T.size) rfl rfl

theorem span_from_tuple.done : Done (span_from_tuple.Goal .typed) span_from_tuple.Applies :=
  generic (fun T => .spanFromTuple T.size) family (fun _ => rfl) fun T _ => .of (spanOf T.size) rfl rfl

theorem tuple_from_span.done : Done (tuple_from_span.Goal .typed) tuple_from_span.Applies :=
  generic (fun T => .tupleFromSpan T.size) family (fun _ => rfl) fun T _ => .of (tupleOf T.size) rfl rfl

theorem match_nullable.done : Done (match_nullable.Goal .typed) match_nullable.Applies :=
  generic (fun _ => .feltIsZero) family (fun _ => rfl) fun _ _ => .of nullable rfl rfl

theorem null.done : Done (null.Goal .typed) null.Applies :=
  generic (fun _ => .const 0) family (fun _ => rfl) fun _ _ => .of (Safe.null 0) rfl rfl

theorem unbox.done : Done (unbox.Goal .sized) unbox.Applies :=
  generic (fun T => .unbox T.size) family (fun _ => rfl) fun T _ => .eq (unboxed T.size) rfl rfl

theorem box_forward_snapshot.done : Done (box_forward_snapshot.Goal .typed) box_forward_snapshot.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun _ _ => .of (same [.cells 1]) rfl rfl

theorem nullable_forward_snapshot.done : Done (nullable_forward_snapshot.Goal .typed) nullable_forward_snapshot.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun _ _ => .of (same [.cells 1]) rfl rfl

theorem nullable_from_box.done : Done (nullable_from_box.Goal .typed) nullable_from_box.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun _ _ => .of (same [.cells 1]) rfl rfl

theorem squashed_felt252_dict_entries.done : Done (squashed_felt252_dict_entries.Goal .typed) squashed_felt252_dict_entries.Applies :=
  generic (fun _ => .passthrough) family (fun _ => rfl) fun _ _ => .of (same [.cells 2]) rfl rfl

theorem into_box.done : Done (into_box.Goal .typed) into_box.Applies :=
  generic (fun T => .intoBox T.size) family (fun _ => rfl) fun T u =>
    .of (boxed T.size) (subsCons (toCells u) rfl) rfl

theorem local_into_box.done : Done (local_into_box.Goal .typed) local_into_box.Applies :=
  ⟨fun T u => meets family fun _ ⟨_, _, e⟩ => e ▸ .of (boxed T.size) (subsCons (toCells u) rfl) rfl,
    felt, rfl, means (i := .localBox 0 1) family ⟨by decide, 0, rfl⟩⟩

theorem const_as_box.done : Done (const_as_box.Goal .typed) const_as_box.Applies :=
  ⟨fun _ _ _ _ => meets family fun _ ⟨_, _, cs, e⟩ => e ▸ .of (constant cs) rfl rfl,
    felt, 0, rfl, by decide, means (i := .staticBox 0 0 []) family ⟨0, 0, [], rfl⟩⟩

/-! ## Dictionaries -/

theorem felt252_dict_new.done : Done (felt252_dict_new.Goal .typed) felt252_dict_new.Applies :=
  unit family fun _ _ _ => .of newDict rfl rfl

theorem felt252_dict_entry_get.done : Done (felt252_dict_entry_get.Goal .sized) felt252_dict_entry_get.Applies :=
  unit family fun T size _ => .of entry rfl (by
    change within _ [[.cells 1, .cells T.size]] = true
    rw [size]; rfl)

theorem felt252_dict_entry_finalize.done : Done (felt252_dict_entry_finalize.Goal .typed) felt252_dict_entry_finalize.Applies :=
  unit family fun _ size u =>
    .of finalizeEntry (subsCons rfl (subsCons (size ▸ toCells u) rfl)) rfl

theorem felt252_dict_squash.done : Done (felt252_dict_squash.Goal .sized) felt252_dict_squash.Applies :=
  unit family fun _ _ _ => .of squash rfl rfl

/-! ## Gas -/

theorem get_available_gas.done : Done (get_available_gas.Goal .typed) get_available_gas.Applies :=
  only .dup family rfl (.of (available 0) rfl rfl)

theorem get_builtin_costs.done : Done (get_builtin_costs.Goal .typed) get_builtin_costs.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of costs rfl rfl, means (i := .getBuiltinCosts 0) family ⟨0, rfl⟩⟩

theorem gas_reserve_create.done : Done (gas_reserve_create.Goal .typed) gas_reserve_create.Applies :=
  only .gasReserveCreate family rfl (.of reserveGas rfl rfl)

theorem gas_reserve_utilize.done : Done (gas_reserve_utilize.Goal .sized) gas_reserve_utilize.Applies :=
  only (.feltBinOp .add) family rfl (.of addCells rfl rfl)

theorem redeposit_gas.done : Done (redeposit_gas.Goal .sized) redeposit_gas.Applies :=
  ⟨meets family fun _ ⟨k, h⟩ => match h with
      | .inl e => e ▸ .of (refunded k) rfl rfl
      | .inr ⟨_, counts, e⟩ => e ▸ .of (pricedRefunded false k counts) rfl rfl,
    means (i := .redepositGas 0) family ⟨0, .inl rfl⟩⟩

theorem get_unspent_gas.done : Done (get_unspent_gas.Goal .sized) get_unspent_gas.Applies :=
  ⟨meets family fun _ ⟨k, h⟩ => match h with
      | .inl e => e ▸ .of (queried k) rfl rfl
      | .inr ⟨_, counts, e⟩ => e ▸ .of (pricedRefunded true k counts) rfl rfl,
    means (i := .unspentGas 0) family ⟨0, .inl rfl⟩⟩

/-- Part of the goal of `withdraw_gas`: a statement that charges no builtin. With a charge the
relation reads a price from memory, and nothing here bounds it. -/
theorem withdraw_gas.unpriced (k d : Nat) (counts : List Nat) (none : Price.terms counts = [])
    (small : k < 2 ^ 128) : withdraw_gas.Holds (Impl.withdrawGas k).sem ∧
      withdraw_gas.Holds (Impl.pricedWithdrawal d k counts).sem :=
  ⟨.of (withdraw k 0) rfl (within_gas k), .of (pricedWithdraw k 0 counts none small) rfl (within_gas k)⟩

/-- The same part of the goal of `withdraw_gas_all`. -/
theorem withdraw_gas_all.unpriced (k : Nat) (counts : List Nat) (none : Price.terms counts = [])
    (small : k < 2 ^ 128) : withdraw_gas_all.Holds (Impl.withdrawGasAll k counts).sem :=
  .of (withdrawAll k 0 counts none small) rfl (within_gas k)

/-! ## Field elements -/

theorem felt252_add.done : Done (felt252_add.Goal .typed) felt252_add.Applies :=
  only (.feltBinOp .add) family rfl (.of (det (binary .add)) rfl rfl)

theorem felt252_sub.done : Done (felt252_sub.Goal .typed) felt252_sub.Applies :=
  only (.feltBinOp .sub) family rfl (.of (det (binary .sub)) rfl rfl)

theorem felt252_mul.done : Done (felt252_mul.Goal .typed) felt252_mul.Applies :=
  only (.feltBinOp .mul) family rfl (.of (det (binary .mul)) rfl rfl)

theorem felt252_div.done : Done (felt252_div.Goal .typed) felt252_div.Applies :=
  only .feltDiv family rfl (.of (det fieldDivision) rfl rfl)

theorem felt252_add_const.done : Done (felt252_add_const.Goal .typed) felt252_add_const.Applies :=
  ⟨fun c => meets family fun _ ⟨_, e⟩ => e ▸ .of (det (fieldImmediate .add c nofun)) rfl rfl,
    0, means (i := .feltOpConst .add 0) family ⟨nofun, rfl⟩⟩

theorem felt252_sub_const.done : Done (felt252_sub_const.Goal .typed) felt252_sub_const.Applies :=
  ⟨fun c => meets family fun _ ⟨_, e⟩ => e ▸ .of (det (fieldImmediate .sub c nofun)) rfl rfl,
    0, means (i := .feltOpConst .sub 0) family ⟨nofun, rfl⟩⟩

theorem felt252_mul_const.done : Done (felt252_mul_const.Goal .typed) felt252_mul_const.Applies :=
  ⟨fun c => meets family fun _ ⟨_, e⟩ => e ▸ .of (det (fieldImmediate .mul c nofun)) rfl rfl,
    0, means (i := .feltOpConst .mul 0) family ⟨nofun, rfl⟩⟩

theorem felt252_div_const.done : Done (felt252_div_const.Goal .typed) felt252_div_const.Applies :=
  ⟨fun c _ => meets family fun _ ⟨h, e⟩ => e ▸ .of (det (fieldImmediate .div c h)) rfl rfl,
    1, by decide, means (i := .feltOpConst .div 1) family ⟨by decide, rfl⟩⟩

theorem felt252_const.done : Done (felt252_const.Goal .typed) felt252_const.Applies :=
  free .const family (fun _ => rfl) fun c => .of (det (TypedFlow.literal (scalar .field) c (.cons trivial .nil))) rfl rfl

theorem felt252_is_zero.done : Done (felt252_is_zero.Goal .typed) felt252_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (zero .field .nonzero fun _ _ hx e => hx (congrArg Fin.val e))) rfl rfl)

/-! ## Unsigned integers -/

theorem u8_const.done : Done (u8_const.Goal .typed) u8_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 8)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem u8_eq.done : Done (u8_eq.Goal .typed) u8_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.word 8))) rfl rfl)

theorem u8_is_zero.done : Done (u8_is_zero.Goal .typed) u8_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (wordZero 8 (by decide))) rfl rfl)

theorem u8_to_felt252.done : Done (u8_to_felt252.Goal .typed) u8_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 8) .field fun _ _ => trivial)) rfl rfl)

theorem u8_overflowing_add.done : Done (u8_overflowing_add.Goal .typed) u8_overflowing_add.Applies :=
  only (.smallAdd (2 ^ 8)) family rfl (.of (det (add 8 (by decide))) rfl rfl)

theorem u8_overflowing_sub.done : Done (u8_overflowing_sub.Goal .typed) u8_overflowing_sub.Applies :=
  only (.sub (2 ^ 8)) family rfl (.of (det (sub 8 (by decide))) rfl rfl)

theorem u8_safe_divmod.done : Done (u8_safe_divmod.Goal .typed) u8_safe_divmod.Applies :=
  only (.divmod (2 ^ 8)) family rfl (.of (det (divide 8 (by decide))) rfl rfl)

theorem u8_sqrt.done : Done (u8_sqrt.Goal .typed) u8_sqrt.Applies :=
  only .uintSqrt family rfl (.of (det (squareRoot 8 (by decide))) rfl rfl)

theorem u8_wide_mul.done : Done (u8_wide_mul.Goal .typed) u8_wide_mul.Applies :=
  only (.wideMul (2 ^ 8)) family rfl (.of (det (wide 8 (by decide))) rfl rfl)

theorem u8_try_from_felt252.done : Done (u8_try_from_felt252.Goal .typed) u8_try_from_felt252.Applies :=
  only (.narrowInterval 0 (2 ^ 8)) family rfl (.of (det (checkedWord 8)) rfl rfl)

theorem u8_bitwise.done : Done (u8_bitwise.Goal .sized) u8_bitwise.Applies :=
  only (.builtin .bitwise) family rfl (.of (Safe.record .bitwise) rfl rfl)

theorem u16_const.done : Done (u16_const.Goal .typed) u16_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 16)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem u16_eq.done : Done (u16_eq.Goal .typed) u16_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.word 16))) rfl rfl)

theorem u16_is_zero.done : Done (u16_is_zero.Goal .typed) u16_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (wordZero 16 (by decide))) rfl rfl)

theorem u16_to_felt252.done : Done (u16_to_felt252.Goal .typed) u16_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 16) .field fun _ _ => trivial)) rfl rfl)

theorem u16_overflowing_add.done : Done (u16_overflowing_add.Goal .typed) u16_overflowing_add.Applies :=
  only (.smallAdd (2 ^ 16)) family rfl (.of (det (add 16 (by decide))) rfl rfl)

theorem u16_overflowing_sub.done : Done (u16_overflowing_sub.Goal .typed) u16_overflowing_sub.Applies :=
  only (.sub (2 ^ 16)) family rfl (.of (det (sub 16 (by decide))) rfl rfl)

theorem u16_safe_divmod.done : Done (u16_safe_divmod.Goal .typed) u16_safe_divmod.Applies :=
  only (.divmod (2 ^ 16)) family rfl (.of (det (divide 16 (by decide))) rfl rfl)

theorem u16_sqrt.done : Done (u16_sqrt.Goal .typed) u16_sqrt.Applies :=
  only .uintSqrt family rfl (.of (det (squareRoot 16 (by decide))) rfl rfl)

theorem u16_wide_mul.done : Done (u16_wide_mul.Goal .typed) u16_wide_mul.Applies :=
  only (.wideMul (2 ^ 16)) family rfl (.of (det (wide 16 (by decide))) rfl rfl)

theorem u16_try_from_felt252.done : Done (u16_try_from_felt252.Goal .typed) u16_try_from_felt252.Applies :=
  only (.narrowInterval 0 (2 ^ 16)) family rfl (.of (det (checkedWord 16)) rfl rfl)

theorem u16_bitwise.done : Done (u16_bitwise.Goal .sized) u16_bitwise.Applies :=
  only (.builtin .bitwise) family rfl (.of (Safe.record .bitwise) rfl rfl)

theorem u32_const.done : Done (u32_const.Goal .typed) u32_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 32)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem u32_eq.done : Done (u32_eq.Goal .typed) u32_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.word 32))) rfl rfl)

theorem u32_is_zero.done : Done (u32_is_zero.Goal .typed) u32_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (wordZero 32 (by decide))) rfl rfl)

theorem u32_to_felt252.done : Done (u32_to_felt252.Goal .typed) u32_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 32) .field fun _ _ => trivial)) rfl rfl)

theorem u32_overflowing_add.done : Done (u32_overflowing_add.Goal .typed) u32_overflowing_add.Applies :=
  only (.smallAdd (2 ^ 32)) family rfl (.of (det (add 32 (by decide))) rfl rfl)

theorem u32_overflowing_sub.done : Done (u32_overflowing_sub.Goal .typed) u32_overflowing_sub.Applies :=
  only (.sub (2 ^ 32)) family rfl (.of (det (sub 32 (by decide))) rfl rfl)

theorem u32_safe_divmod.done : Done (u32_safe_divmod.Goal .typed) u32_safe_divmod.Applies :=
  only (.divmod (2 ^ 32)) family rfl (.of (det (divide 32 (by decide))) rfl rfl)

theorem u32_sqrt.done : Done (u32_sqrt.Goal .typed) u32_sqrt.Applies :=
  only .uintSqrt family rfl (.of (det (squareRoot 32 (by decide))) rfl rfl)

theorem u32_wide_mul.done : Done (u32_wide_mul.Goal .typed) u32_wide_mul.Applies :=
  only (.wideMul (2 ^ 32)) family rfl (.of (det (wide 32 (by decide))) rfl rfl)

theorem u32_try_from_felt252.done : Done (u32_try_from_felt252.Goal .typed) u32_try_from_felt252.Applies :=
  only (.narrowInterval 0 (2 ^ 32)) family rfl (.of (det (checkedWord 32)) rfl rfl)

theorem u32_bitwise.done : Done (u32_bitwise.Goal .sized) u32_bitwise.Applies :=
  only (.builtin .bitwise) family rfl (.of (Safe.record .bitwise) rfl rfl)

theorem u64_const.done : Done (u64_const.Goal .typed) u64_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 64)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem u64_eq.done : Done (u64_eq.Goal .typed) u64_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.word 64))) rfl rfl)

theorem u64_is_zero.done : Done (u64_is_zero.Goal .typed) u64_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (wordZero 64 (by decide))) rfl rfl)

theorem u64_to_felt252.done : Done (u64_to_felt252.Goal .typed) u64_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 64) .field fun _ _ => trivial)) rfl rfl)

theorem u64_overflowing_add.done : Done (u64_overflowing_add.Goal .typed) u64_overflowing_add.Applies :=
  only (.smallAdd (2 ^ 64)) family rfl (.of (det (add 64 (by decide))) rfl rfl)

theorem u64_overflowing_sub.done : Done (u64_overflowing_sub.Goal .typed) u64_overflowing_sub.Applies :=
  only (.sub (2 ^ 64)) family rfl (.of (det (sub 64 (by decide))) rfl rfl)

theorem u64_safe_divmod.done : Done (u64_safe_divmod.Goal .typed) u64_safe_divmod.Applies :=
  only (.divmod (2 ^ 64)) family rfl (.of (det (divide 64 (by decide))) rfl rfl)

theorem u64_sqrt.done : Done (u64_sqrt.Goal .typed) u64_sqrt.Applies :=
  only .uintSqrt family rfl (.of (det (squareRoot 64 (by decide))) rfl rfl)

theorem u64_wide_mul.done : Done (u64_wide_mul.Goal .typed) u64_wide_mul.Applies :=
  only (.wideMul (2 ^ 64)) family rfl (.of (det (wide 64 (by decide))) rfl rfl)

theorem u64_try_from_felt252.done : Done (u64_try_from_felt252.Goal .typed) u64_try_from_felt252.Applies :=
  only (.narrowInterval 0 (2 ^ 64)) family rfl (.of (det (checkedWord 64)) rfl rfl)

theorem u64_bitwise.done : Done (u64_bitwise.Goal .sized) u64_bitwise.Applies :=
  only (.builtin .bitwise) family rfl (.of (Safe.record .bitwise) rfl rfl)

theorem u128_const.done : Done (u128_const.Goal .typed) u128_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 128)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem u128_eq.done : Done (u128_eq.Goal .typed) u128_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.word 128))) rfl rfl)

theorem u128_is_zero.done : Done (u128_is_zero.Goal .typed) u128_is_zero.Applies :=
  only .feltIsZero family rfl (.of (det (wordZero 128 (by decide))) rfl rfl)

theorem u128_to_felt252.done : Done (u128_to_felt252.Goal .typed) u128_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 128) .field fun _ _ => trivial)) rfl rfl)

theorem u128_overflowing_add.done : Done (u128_overflowing_add.Goal .typed) u128_overflowing_add.Applies :=
  only .u128Add family rfl (.of (det (add 128 (by decide))) rfl rfl)

theorem u128_overflowing_sub.done : Done (u128_overflowing_sub.Goal .typed) u128_overflowing_sub.Applies :=
  only (.sub (2 ^ 128)) family rfl (.of (det (sub 128 (by decide))) rfl rfl)

theorem u128_safe_divmod.done : Done (u128_safe_divmod.Goal .typed) u128_safe_divmod.Applies :=
  only .uint128Divmod family rfl (.of (det divide128) rfl rfl)

theorem u128_sqrt.done : Done (u128_sqrt.Goal .typed) u128_sqrt.Applies :=
  only .uintSqrt family rfl (.of (det (squareRoot 128 (by decide))) rfl rfl)

theorem bitwise.done : Done (bitwise.Goal .sized) bitwise.Applies :=
  only (.builtin .bitwise) family rfl (.of (Safe.record .bitwise) rfl rfl)

theorem u128s_from_felt252.done : Done (u128s_from_felt252.Goal .typed) u128s_from_felt252.Applies :=
  only .uint128sFromFelt family rfl (.of (det splitWords) rfl rfl)

theorem u128_byte_reverse.done : Done (u128_byte_reverse.Goal .sized) u128_byte_reverse.Applies :=
  only .byteReverse family rfl (.of reversed rfl rfl)

/-! ## Products and 256-bit integers -/

theorem u128_guarantee_mul.done : Done (u128_guarantee_mul.Goal .sized) u128_guarantee_mul.Applies :=
  named .mulWitness family rfl fun _ => .of productWitness rfl rfl

theorem u128_mul_guarantee_verify.done : Done (u128_mul_guarantee_verify.Goal .typed) u128_mul_guarantee_verify.Applies :=
  named .verifyMul family rfl fun id => .eq (det (consumeProduct (id "U128MulGuarantee"))) rfl rfl

theorem u128_to_u32_guarantees.done : Done (u128_to_u32_guarantees.Goal .typed) u128_to_u32_guarantees.Applies :=
  only .wordWitness family rfl (.of splitWitness rfl rfl)

theorem bounded_int_guarantee_verify.done : Done (bounded_int_guarantee_verify.Goal .typed) bounded_int_guarantee_verify.Applies :=
  ⟨fun _ _ _ => meets family fun _ ⟨_, _, e⟩ => e ▸ .of verifyLimb rfl rfl,
    0, 4294967295, by decide, means (i := .verifyU32) family ⟨rfl, rfl, rfl⟩⟩

theorem u256_is_zero.done : Done (u256_is_zero.Goal .typed) u256_is_zero.Applies :=
  named .doubleIsZero family rfl fun id =>
    .eq (det (zeroPair (id "u256<uint 128, uint 128>") (id "u256<uint 128, uint 128>"))) rfl rfl

theorem u256_sqrt.done : Done (u256_sqrt.Goal .typed) u256_sqrt.Applies :=
  named .doubleRoot family rfl fun id => .eq (det (rootPair (id "u256<uint 128, uint 128>"))) rfl rfl

theorem u256_safe_divmod.done : Done (u256_safe_divmod.Goal .sized) u256_safe_divmod.Applies :=
  named .doubleDiv family rfl fun id => .eq (dividedPair (id "u256<uint 128, uint 128>")) rfl rfl

theorem u512_safe_divmod_by_u256.done : Done (u512_safe_divmod_by_u256.Goal .sized) u512_safe_divmod_by_u256.Applies :=
  named .quadDiv family rfl fun id =>
    .eq (dividedQuad (id "u512<uint 128, uint 128, uint 128, uint 128>") (id "u256<uint 128, uint 128>")) rfl rfl

/-! ## Signed integers -/

theorem i8_const.done : Done (i8_const.Goal .typed) i8_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.signed 8)) c (signedLiteral h.1 h.2 (by decide)))) rfl rfl

theorem i8_eq.done : Done (i8_eq.Goal .typed) i8_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.signed 8))) rfl rfl)

theorem i8_to_felt252.done : Done (i8_to_felt252.Goal .typed) i8_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.signed 8) .field fun _ _ => trivial)) rfl rfl)

theorem i8_diff.done : Done (i8_diff.Goal .typed) i8_diff.Applies :=
  only (.intDiff (2 ^ 8)) family rfl (.of (det (signedDifference 8 (by decide))) rfl rfl)

theorem i8_overflowing_add_impl.done : Done (i8_overflowing_add_impl.Goal .typed) i8_overflowing_add_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 8 false (by decide))) rfl rfl,
    means (i := .signedOverflow false (2 ^ 7) 0) family ⟨0, rfl⟩⟩

theorem i8_overflowing_sub_impl.done : Done (i8_overflowing_sub_impl.Goal .typed) i8_overflowing_sub_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 8 true (by decide))) rfl rfl,
    means (i := .signedOverflow true (2 ^ 7) 0) family ⟨0, rfl⟩⟩

theorem i8_try_from_felt252.done : Done (i8_try_from_felt252.Goal .typed) i8_try_from_felt252.Applies :=
  only (.narrowInterval (2 ^ 7) (2 ^ 8)) family rfl (.of (det (checkedSigned 8 2 (by decide))) rfl rfl)

theorem i8_wide_mul.done : Done (i8_wide_mul.Goal .typed) i8_wide_mul.Applies :=
  only .intWideMul family rfl (.of (det (signedWide 8 (by decide))) rfl rfl)

theorem i16_const.done : Done (i16_const.Goal .typed) i16_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.signed 16)) c (signedLiteral h.1 h.2 (by decide)))) rfl rfl

theorem i16_eq.done : Done (i16_eq.Goal .typed) i16_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.signed 16))) rfl rfl)

theorem i16_to_felt252.done : Done (i16_to_felt252.Goal .typed) i16_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.signed 16) .field fun _ _ => trivial)) rfl rfl)

theorem i16_diff.done : Done (i16_diff.Goal .typed) i16_diff.Applies :=
  only (.intDiff (2 ^ 16)) family rfl (.of (det (signedDifference 16 (by decide))) rfl rfl)

theorem i16_overflowing_add_impl.done : Done (i16_overflowing_add_impl.Goal .typed) i16_overflowing_add_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 16 false (by decide))) rfl rfl,
    means (i := .signedOverflow false (2 ^ 15) 0) family ⟨0, rfl⟩⟩

theorem i16_overflowing_sub_impl.done : Done (i16_overflowing_sub_impl.Goal .typed) i16_overflowing_sub_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 16 true (by decide))) rfl rfl,
    means (i := .signedOverflow true (2 ^ 15) 0) family ⟨0, rfl⟩⟩

theorem i16_try_from_felt252.done : Done (i16_try_from_felt252.Goal .typed) i16_try_from_felt252.Applies :=
  only (.narrowInterval (2 ^ 15) (2 ^ 16)) family rfl (.of (det (checkedSigned 16 2 (by decide))) rfl rfl)

theorem i16_wide_mul.done : Done (i16_wide_mul.Goal .typed) i16_wide_mul.Applies :=
  only .intWideMul family rfl (.of (det (signedWide 16 (by decide))) rfl rfl)

theorem i32_const.done : Done (i32_const.Goal .typed) i32_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.signed 32)) c (signedLiteral h.1 h.2 (by decide)))) rfl rfl

theorem i32_eq.done : Done (i32_eq.Goal .typed) i32_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.signed 32))) rfl rfl)

theorem i32_to_felt252.done : Done (i32_to_felt252.Goal .typed) i32_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.signed 32) .field fun _ _ => trivial)) rfl rfl)

theorem i32_diff.done : Done (i32_diff.Goal .typed) i32_diff.Applies :=
  only (.intDiff (2 ^ 32)) family rfl (.of (det (signedDifference 32 (by decide))) rfl rfl)

theorem i32_overflowing_add_impl.done : Done (i32_overflowing_add_impl.Goal .typed) i32_overflowing_add_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 32 false (by decide))) rfl rfl,
    means (i := .signedOverflow false (2 ^ 31) 0) family ⟨0, rfl⟩⟩

theorem i32_overflowing_sub_impl.done : Done (i32_overflowing_sub_impl.Goal .typed) i32_overflowing_sub_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 32 true (by decide))) rfl rfl,
    means (i := .signedOverflow true (2 ^ 31) 0) family ⟨0, rfl⟩⟩

theorem i32_try_from_felt252.done : Done (i32_try_from_felt252.Goal .typed) i32_try_from_felt252.Applies :=
  only (.narrowInterval (2 ^ 31) (2 ^ 32)) family rfl (.of (det (checkedSigned 32 2 (by decide))) rfl rfl)

theorem i32_wide_mul.done : Done (i32_wide_mul.Goal .typed) i32_wide_mul.Applies :=
  only .intWideMul family rfl (.of (det (signedWide 32 (by decide))) rfl rfl)

theorem i64_const.done : Done (i64_const.Goal .typed) i64_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.signed 64)) c (signedLiteral h.1 h.2 (by decide)))) rfl rfl

theorem i64_eq.done : Done (i64_eq.Goal .typed) i64_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.signed 64))) rfl rfl)

theorem i64_to_felt252.done : Done (i64_to_felt252.Goal .typed) i64_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.signed 64) .field fun _ _ => trivial)) rfl rfl)

theorem i64_diff.done : Done (i64_diff.Goal .typed) i64_diff.Applies :=
  only (.intDiff (2 ^ 64)) family rfl (.of (det (signedDifference 64 (by decide))) rfl rfl)

theorem i64_overflowing_add_impl.done : Done (i64_overflowing_add_impl.Goal .typed) i64_overflowing_add_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 64 false (by decide))) rfl rfl,
    means (i := .signedOverflow false (2 ^ 63) 0) family ⟨0, rfl⟩⟩

theorem i64_overflowing_sub_impl.done : Done (i64_overflowing_sub_impl.Goal .typed) i64_overflowing_sub_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 64 true (by decide))) rfl rfl,
    means (i := .signedOverflow true (2 ^ 63) 0) family ⟨0, rfl⟩⟩

theorem i64_try_from_felt252.done : Done (i64_try_from_felt252.Goal .typed) i64_try_from_felt252.Applies :=
  only (.narrowInterval (2 ^ 63) (2 ^ 64)) family rfl (.of (det (checkedSigned 64 2 (by decide))) rfl rfl)

theorem i64_wide_mul.done : Done (i64_wide_mul.Goal .typed) i64_wide_mul.Applies :=
  only .intWideMul family rfl (.of (det (signedWide 64 (by decide))) rfl rfl)

theorem i128_const.done : Done (i128_const.Goal .typed) i128_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.signed 128)) c (signedLiteral h.1 h.2 (by decide)))) rfl rfl

theorem i128_eq.done : Done (i128_eq.Goal .typed) i128_eq.Applies :=
  only .eq family rfl (.of (det (TypedFlow.same (.signed 128))) rfl rfl)

theorem i128_to_felt252.done : Done (i128_to_felt252.Goal .typed) i128_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.signed 128) .field fun _ _ => trivial)) rfl rfl)

theorem i128_diff.done : Done (i128_diff.Goal .typed) i128_diff.Applies :=
  only (.intDiff (2 ^ 128)) family rfl (.of (det (signedDifference 128 (by decide))) rfl rfl)

theorem i128_overflowing_add_impl.done : Done (i128_overflowing_add_impl.Goal .typed) i128_overflowing_add_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 128 false (by decide))) rfl rfl,
    means (i := .signedOverflow false (2 ^ 127) 0) family ⟨0, rfl⟩⟩

theorem i128_overflowing_sub_impl.done : Done (i128_overflowing_sub_impl.Goal .typed) i128_overflowing_sub_impl.Applies :=
  ⟨meets family fun _ ⟨_, e⟩ => e ▸ .of (det (signedArith 128 true (by decide))) rfl rfl,
    means (i := .signedOverflow true (2 ^ 127) 0) family ⟨0, rfl⟩⟩

theorem i128_try_from_felt252.done : Done (i128_try_from_felt252.Goal .typed) i128_try_from_felt252.Applies :=
  only (.narrowInterval (2 ^ 127) (2 ^ 128)) family rfl (.of (det (checkedSigned 128 (narrowUses (2 ^ 128)) (by decide))) rfl rfl)

/-! ## Booleans -/

theorem bool_not_impl.done : Done (bool_not_impl.Goal .typed) bool_not_impl.Applies :=
  named .boolNot family rfl fun id => .eq (det (negate (id "bool<tuple, tuple>"))) rfl rfl

theorem bool_and_impl.done : Done (bool_and_impl.Goal .typed) bool_and_impl.Applies :=
  named (.boolBinary .conj) family rfl fun id => .eq (det (combine (id "bool<tuple, tuple>") .conj)) rfl rfl

theorem bool_or_impl.done : Done (bool_or_impl.Goal .typed) bool_or_impl.Applies :=
  named (.boolBinary .disj) family rfl fun id => .eq (det (combine (id "bool<tuple, tuple>") .disj)) rfl rfl

theorem bool_xor_impl.done : Done (bool_xor_impl.Goal .typed) bool_xor_impl.Applies :=
  named (.boolBinary .xor) family rfl fun id => .eq (det (combine (id "bool<tuple, tuple>") .xor)) rfl rfl

theorem bool_to_felt252.done : Done (bool_to_felt252.Goal .typed) bool_to_felt252.Applies :=
  named .passthrough family rfl fun id => .eq (det (bitToField (id "bool<tuple, tuple>"))) rfl rfl

/-! ## Addresses and hashes -/

theorem contract_address_const.done : Done (contract_address_const.Goal .typed) contract_address_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h =>
    .of (det (TypedFlow.literal (scalar (.address .contract)) c (addressLiteral h.1 h.2 (by decide)))) rfl rfl

theorem contract_address_to_felt252.done : Done (contract_address_to_felt252.Goal .typed) contract_address_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.address .contract) .field fun _ _ => trivial)) rfl rfl)

theorem contract_address_try_from_felt252.done : Done (contract_address_try_from_felt252.Goal .typed) contract_address_try_from_felt252.Applies :=
  only (.wideInterval (2 ^ 251)) family rfl (.of (det (checkedAddress .contract)) rfl rfl)

theorem class_hash_const.done : Done (class_hash_const.Goal .typed) class_hash_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h =>
    .of (det (TypedFlow.literal (scalar (.address .classHash)) c (addressLiteral h.1 h.2 (by decide)))) rfl rfl

theorem class_hash_to_felt252.done : Done (class_hash_to_felt252.Goal .typed) class_hash_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.address .classHash) .field fun _ _ => trivial)) rfl rfl)

theorem class_hash_try_from_felt252.done : Done (class_hash_try_from_felt252.Goal .typed) class_hash_try_from_felt252.Applies :=
  only (.wideInterval (2 ^ 251)) family rfl (.of (det (checkedAddress .classHash)) rfl rfl)

theorem storage_address_to_felt252.done : Done (storage_address_to_felt252.Goal .typed) storage_address_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.address .storage) .field fun _ _ => trivial)) rfl rfl)

theorem storage_address_try_from_felt252.done : Done (storage_address_try_from_felt252.Goal .typed) storage_address_try_from_felt252.Applies :=
  only (.wideInterval (2 ^ 251)) family rfl (.of (det (checkedAddress .storage)) rfl rfl)

theorem bytes31_const.done : Done (bytes31_const.Goal .typed) bytes31_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c h => .of (det (TypedFlow.literal (scalar (.word 248)) c (wordLiteral h.1 h.2 (by decide)))) rfl rfl

theorem bytes31_to_felt252.done : Done (bytes31_to_felt252.Goal .typed) bytes31_to_felt252.Applies :=
  only .passthrough family rfl (.of (det (coerce (.word 248) .field fun _ _ => trivial)) rfl rfl)

theorem bytes31_try_from_felt252.done : Done (bytes31_try_from_felt252.Goal .typed) bytes31_try_from_felt252.Applies :=
  only (.wideInterval (2 ^ 248)) family rfl (.of (det (checkedWord 248 3)) rfl rfl)

theorem storage_base_address_const.done : Done (storage_base_address_const.Goal .typed) storage_base_address_const.Applies :=
  valued .const 0 (by decide) family (fun _ => rfl) fun c _ => .of (Safe.null c) rfl rfl

theorem storage_base_address_from_felt252.done : Done (storage_base_address_from_felt252.Goal .typed) storage_base_address_from_felt252.Applies :=
  only .storageBase family rfl (.of storageBase rfl rfl)

theorem storage_address_from_base.done : Done (storage_address_from_base.Goal .sized) storage_address_from_base.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

theorem storage_address_from_base_and_offset.done : Done (storage_address_from_base_and_offset.Goal .sized) storage_address_from_base_and_offset.Applies :=
  only (.feltBinOp .add) family rfl (.of addCells rfl rfl)

theorem pedersen.done : Done (pedersen.Goal .typed) pedersen.Applies :=
  only (.builtin .pedersen) family rfl (.of (Safe.record .pedersen) rfl rfl)

theorem hades_permutation.done : Done (hades_permutation.Goal .typed) hades_permutation.Applies :=
  only (.builtin .poseidon) family rfl (.of (Safe.record .poseidon) rfl rfl)

theorem blake2s_compress.done : Done (blake2s_compress.Goal .typed) blake2s_compress.Applies :=
  only (.blake false) family rfl (.of (Safe.blake false) rfl rfl)

theorem blake2s_compress_guarantees.done : Done (blake2s_compress_guarantees.Goal .typed) blake2s_compress_guarantees.Applies :=
  only (.blake false) family rfl (.of (Safe.blake false) rfl rfl)

theorem blake2s_finalize.done : Done (blake2s_finalize.Goal .typed) blake2s_finalize.Applies :=
  only (.blake true) family rfl (.of (Safe.blake true) rfl rfl)

theorem blake2s_finalize_guarantees.done : Done (blake2s_finalize_guarantees.Goal .typed) blake2s_finalize_guarantees.Applies :=
  only (.blake true) family rfl (.of (Safe.blake true) rfl rfl)

theorem sha256_state_handle_init.done : Done (sha256_state_handle_init.Goal .typed) sha256_state_handle_init.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

theorem sha256_state_handle_digest.done : Done (sha256_state_handle_digest.Goal .typed) sha256_state_handle_digest.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

theorem sha512_state_handle_init.done : Done (sha512_state_handle_init.Goal .typed) sha512_state_handle_init.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

theorem sha512_state_handle_digest.done : Done (sha512_state_handle_digest.Goal .typed) sha512_state_handle_digest.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

/-! ## Curve points -/

theorem ec_neg.done : Done (ec_neg.Goal .typed) ec_neg.Applies :=
  only .ecNeg family rfl (.of negatePoint rfl rfl)

theorem ec_neg_nz.done : Done (ec_neg_nz.Goal .typed) ec_neg_nz.Applies :=
  only .ecNeg family rfl (.of negatePoint rfl rfl)

theorem ec_point_zero.done : Done (ec_point_zero.Goal .typed) ec_point_zero.Applies :=
  only (.constCells [0, 0]) family rfl (.of (Safe.literal [0, 0] (.cells 2) rfl) rfl rfl)

theorem ec_point_unwrap.done : Done (ec_point_unwrap.Goal .typed) ec_point_unwrap.Applies :=
  only (.structDeconstruct [1, 1]) family rfl (.of pointCells rfl rfl)

theorem ec_point_try_new_nz.done : Done (ec_point_try_new_nz.Goal .typed) ec_point_try_new_nz.Applies :=
  only .ecTryNew family rfl (.of tryPoint rfl rfl)

theorem ec_point_from_x_nz.done : Done (ec_point_from_x_nz.Goal .typed) ec_point_from_x_nz.Applies :=
  only .ecFromX family rfl (.of pointFromX rfl rfl)

theorem ec_state_init.done : Done (ec_state_init.Goal .typed) ec_state_init.Applies :=
  only .ecInit family rfl (.of newState rfl rfl)

theorem ec_state_add_mul.done : Done (ec_state_add_mul.Goal .typed) ec_state_add_mul.Applies :=
  only .ecAddMul family rfl (.of addMul rfl rfl)

/-! ## System calls -/

theorem call_contract_syscall.done : Done (call_contract_syscall.Goal .sized) call_contract_syscall.Applies :=
  named (.syscallFrame ⟨"CallContract", [1, 1, 2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"CallContract", [1, 1, 2], [2]⟩) rfl rfl

theorem deploy_syscall.done : Done (deploy_syscall.Goal .sized) deploy_syscall.Applies :=
  named (.syscallFrame ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Deploy", [1, 1, 2, 1], [1, 2]⟩) rfl rfl

theorem emit_event_syscall.done : Done (emit_event_syscall.Goal .sized) emit_event_syscall.Applies :=
  named (.syscallFrame ⟨"EmitEvent", [2, 2], []⟩)
    family rfl fun _ => .of (Safe.call ⟨"EmitEvent", [2, 2], []⟩) rfl rfl

theorem get_block_hash_syscall.done : Done (get_block_hash_syscall.Goal .sized) get_block_hash_syscall.Applies :=
  only (.syscallFrame ⟨"GetBlockHash", [1], [1]⟩)
    family rfl (.of (Safe.call ⟨"GetBlockHash", [1], [1]⟩) rfl rfl)

theorem get_class_hash_at_syscall.done : Done (get_class_hash_at_syscall.Goal .sized) get_class_hash_at_syscall.Applies :=
  only (.syscallFrame ⟨"GetClassHashAt", [1], [1]⟩)
    family rfl (.of (Safe.call ⟨"GetClassHashAt", [1], [1]⟩) rfl rfl)

theorem get_execution_info_syscall.done : Done (get_execution_info_syscall.Goal .sized) get_execution_info_syscall.Applies :=
  only (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)
    family rfl (.of (Safe.call ⟨"GetExecutionInfo", [], [1]⟩) rfl rfl)

theorem get_execution_info_v2_syscall.done : Done (get_execution_info_v2_syscall.Goal .sized) get_execution_info_v2_syscall.Applies :=
  only (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)
    family rfl (.of (Safe.call ⟨"GetExecutionInfo", [], [1]⟩) rfl rfl)

theorem get_execution_info_v3_syscall.done : Done (get_execution_info_v3_syscall.Goal .sized) get_execution_info_v3_syscall.Applies :=
  only (.syscallFrame ⟨"GetExecutionInfo", [], [1]⟩)
    family rfl (.of (Safe.call ⟨"GetExecutionInfo", [], [1]⟩) rfl rfl)

theorem keccak_syscall.done : Done (keccak_syscall.Goal .sized) keccak_syscall.Applies :=
  named (.syscallFrame ⟨"Keccak", [2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Keccak", [2], [2]⟩) rfl rfl

theorem library_call_syscall.done : Done (library_call_syscall.Goal .sized) library_call_syscall.Applies :=
  named (.syscallFrame ⟨"LibraryCall", [1, 1, 2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"LibraryCall", [1, 1, 2], [2]⟩) rfl rfl

theorem meta_tx_v0_syscall.done : Done (meta_tx_v0_syscall.Goal .sized) meta_tx_v0_syscall.Applies :=
  named (.syscallFrame ⟨"MetaTxV0", [1, 1, 2, 2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"MetaTxV0", [1, 1, 2, 2], [2]⟩) rfl rfl

theorem replace_class_syscall.done : Done (replace_class_syscall.Goal .sized) replace_class_syscall.Applies :=
  only (.syscallFrame ⟨"ReplaceClass", [1], []⟩)
    family rfl (.of (Safe.call ⟨"ReplaceClass", [1], []⟩) rfl rfl)

theorem secp256k1_add_syscall.done : Done (secp256k1_add_syscall.Goal .sized) secp256k1_add_syscall.Applies :=
  only (.syscallFrame ⟨"Secp256k1Add", [1, 1], [1]⟩)
    family rfl (.of (Safe.call ⟨"Secp256k1Add", [1, 1], [1]⟩) rfl rfl)

theorem secp256k1_get_point_from_x_syscall.done : Done (secp256k1_get_point_from_x_syscall.Goal .sized) secp256k1_get_point_from_x_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256k1GetPointFromX", [2, 1], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256k1GetPointFromX", [2, 1], [2]⟩) rfl rfl

theorem secp256k1_get_xy_syscall.done : Done (secp256k1_get_xy_syscall.Goal .sized) secp256k1_get_xy_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256k1GetXy", [1], [2, 2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256k1GetXy", [1], [2, 2]⟩) rfl rfl

theorem secp256k1_mul_syscall.done : Done (secp256k1_mul_syscall.Goal .sized) secp256k1_mul_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256k1Mul", [1, 2], [1]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256k1Mul", [1, 2], [1]⟩) rfl rfl

theorem secp256k1_new_syscall.done : Done (secp256k1_new_syscall.Goal .sized) secp256k1_new_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256k1New", [2, 2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256k1New", [2, 2], [2]⟩) rfl rfl

theorem secp256r1_add_syscall.done : Done (secp256r1_add_syscall.Goal .sized) secp256r1_add_syscall.Applies :=
  only (.syscallFrame ⟨"Secp256r1Add", [1, 1], [1]⟩)
    family rfl (.of (Safe.call ⟨"Secp256r1Add", [1, 1], [1]⟩) rfl rfl)

theorem secp256r1_get_point_from_x_syscall.done : Done (secp256r1_get_point_from_x_syscall.Goal .sized) secp256r1_get_point_from_x_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256r1GetPointFromX", [2, 1], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256r1GetPointFromX", [2, 1], [2]⟩) rfl rfl

theorem secp256r1_get_xy_syscall.done : Done (secp256r1_get_xy_syscall.Goal .sized) secp256r1_get_xy_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256r1GetXy", [1], [2, 2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256r1GetXy", [1], [2, 2]⟩) rfl rfl

theorem secp256r1_mul_syscall.done : Done (secp256r1_mul_syscall.Goal .sized) secp256r1_mul_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256r1Mul", [1, 2], [1]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256r1Mul", [1, 2], [1]⟩) rfl rfl

theorem secp256r1_new_syscall.done : Done (secp256r1_new_syscall.Goal .sized) secp256r1_new_syscall.Applies :=
  named (.syscallFrame ⟨"Secp256r1New", [2, 2], [2]⟩)
    family rfl fun _ => .of (Safe.call ⟨"Secp256r1New", [2, 2], [2]⟩) rfl rfl

theorem send_message_to_l1_syscall.done : Done (send_message_to_l1_syscall.Goal .sized) send_message_to_l1_syscall.Applies :=
  named (.syscallFrame ⟨"SendMessageToL1", [1, 2], []⟩)
    family rfl fun _ => .of (Safe.call ⟨"SendMessageToL1", [1, 2], []⟩) rfl rfl

theorem sha256_process_block_syscall.done : Done (sha256_process_block_syscall.Goal .sized) sha256_process_block_syscall.Applies :=
  only (.syscallFrame ⟨"Sha256ProcessBlock", [1, 1], [1]⟩)
    family rfl (.of (Safe.call ⟨"Sha256ProcessBlock", [1, 1], [1]⟩) rfl rfl)

theorem sha512_process_block_syscall.done : Done (sha512_process_block_syscall.Goal .sized) sha512_process_block_syscall.Applies :=
  only (.syscallFrame ⟨"Sha512ProcessBlock", [1, 1], [1]⟩)
    family rfl (.of (Safe.call ⟨"Sha512ProcessBlock", [1, 1], [1]⟩) rfl rfl)

theorem storage_read_syscall.done : Done (storage_read_syscall.Goal .sized) storage_read_syscall.Applies :=
  only (.syscallFrame ⟨"StorageRead", [1, 1], [1]⟩)
    family rfl (.of (Safe.call ⟨"StorageRead", [1, 1], [1]⟩) rfl rfl)

theorem storage_write_syscall.done : Done (storage_write_syscall.Goal .sized) storage_write_syscall.Applies :=
  only (.syscallFrame ⟨"StorageWrite", [1, 1, 1], []⟩)
    family rfl (.of (Safe.call ⟨"StorageWrite", [1, 1, 1], []⟩) rfl rfl)

/-! ## Circuits -/

theorem init_circuit_data.done : Done (init_circuit_data.Goal .typed) init_circuit_data.Applies :=
  ⟨fun _ _ => meets family fun _ ⟨l, e⟩ => e ▸ .of (openCircuit l) rfl rfl,
    felt, rfl, means (i := .circuitInit ⟨0, [], [], []⟩) family ⟨⟨0, [], [], []⟩, rfl⟩⟩

theorem add_circuit_input.done : Done (add_circuit_input.Goal .typed) add_circuit_input.Applies :=
  ⟨fun _ _ _ => (only .circuitInput family rfl (.of input rfl rfl)).holds,
    felt, rfl, means (i := .circuitInput) family rfl⟩

theorem get_circuit_descriptor.done : Done (get_circuit_descriptor.Goal .typed) get_circuit_descriptor.Applies :=
  ⟨fun _ _ => meets family fun _ ⟨_, l, e⟩ => e ▸ .of (descriptor l) rfl rfl,
    felt, rfl, means (i := .circuitDesc 0 ⟨0, [], [], []⟩) family ⟨0, ⟨0, [], [], []⟩, rfl⟩⟩

theorem get_circuit_output.done : Done (get_circuit_output.Goal .sized) get_circuit_output.Applies :=
  ⟨fun _ _ _ _ _ => meets family fun _ ⟨k, e⟩ => e ▸ .of (output k) rfl rfl,
    felt, felt, rfl, rfl, means (i := .circuitOutput 0) family ⟨0, rfl⟩⟩

theorem eval_circuit.done : Done (eval_circuit.Goal .typed) eval_circuit.Applies :=
  ⟨fun _ _ => meets family fun _ ⟨l, e⟩ =>
      e ▸ .of (evalCircuit l (bounded 0 0) (bounded 1 1) zeroOnly oneOnly) rfl rfl,
    felt, rfl, means (i := .circuitEval ⟨0, [], [], []⟩) family ⟨⟨0, [], [], []⟩, rfl⟩⟩

theorem circuit_failure_guarantee_verify.done : Done (circuit_failure_guarantee_verify.Goal .typed) circuit_failure_guarantee_verify.Applies :=
  only .circuitFailure family rfl (.of (failCircuit (bounded 0 0) (bounded 1 1) zeroOnly oneOnly) rfl rfl)

theorem try_into_circuit_modulus.done : Done (try_into_circuit_modulus.Goal .typed) try_into_circuit_modulus.Applies :=
  named .circuitModulus family rfl fun _ => .of modulus rfl rfl

theorem u96_guarantee_verify.done : Done (u96_guarantee_verify.Goal .typed) u96_guarantee_verify.Applies :=
  only .u96Verify family rfl (.of verify96 rfl rfl)

theorem u96_single_limb_less_than_guarantee_verify.done : Done (u96_single_limb_less_than_guarantee_verify.Goal .typed) u96_single_limb_less_than_guarantee_verify.Applies :=
  only .u96Single family rfl (.of single96 rfl rfl)

theorem u96_limbs_less_than_guarantee_verify.done : Done (u96_limbs_less_than_guarantee_verify.Goal .typed) u96_limbs_less_than_guarantee_verify.Applies :=
  ⟨fun n => meets family fun _ ⟨low, _, e⟩ => e ▸ peeled n low,
    2, means (i := .u96Peel 2) family ⟨by decide, by decide, rfl⟩⟩

theorem u96_limbs_less_than_guarantee_verify_v2.done : Done (u96_limbs_less_than_guarantee_verify_v2.Goal .typed) u96_limbs_less_than_guarantee_verify_v2.Applies :=
  ⟨fun n => meets family fun _ ⟨_, _, e⟩ => e ▸ .of (compare96 n.toNat) (subsCons rfl (subsCons (toCells rfl) rfl)) rfl,
    1, means (i := .u96All 1) family ⟨by decide, by decide, rfl⟩⟩

/-! ## Host, diagnostics and the rest -/

theorem print.done : Done (print.Goal .typed) print.Applies :=
  only (.diagnostic .print) family rfl (.of Safe.print rfl rfl)

theorem trace.done : Done (trace.Goal .typed) trace.Applies :=
  free (fun c => .diagnostic (.trace c)) family (fun _ => rfl) fun c => .of (Safe.trace c) rfl rfl

theorem cheatcode.done : Done (cheatcode.Goal .typed) cheatcode.Applies :=
  ⟨fun _ c => (only (.cheatcode c) family rfl (.of (cheat c) rfl rfl)).holds,
    0, means (i := .cheatcode 0) family rfl⟩

theorem unsafe_panic.done : Done (unsafe_panic.Goal .typed) unsafe_panic.Applies :=
  only .unsafePanic family rfl (.of Safe.panic rfl rfl)

theorem qm31_const.done : Done (qm31_const.Goal .typed) qm31_const.Applies :=
  ⟨fun a b c d => meets family fun _ ⟨_, e⟩ => e ▸ .of (Safe.null _) rfl rfl,
    0, 0, 0, 0, means (i := .const 0) family ⟨by decide, rfl⟩⟩

theorem qm31_is_zero.done : Done (qm31_is_zero.Goal .typed) qm31_is_zero.Applies :=
  only .feltIsZero family rfl (.of nullable rfl rfl)

theorem qm31_from_m31.done : Done (qm31_from_m31.Goal .typed) qm31_from_m31.Applies :=
  only .passthrough family rfl (.of (same [.cells 1]) rfl rfl)

/-! ## What is open -/

/-- Goals without a theorem, with what is missing. `tools/check_described.lean` requires that
this list and the theorems above cover every goal exactly once. -/
def unproved : List (String × String) := [
  ("array_snapshot_multi_pop_back", "needs ordered addresses below 2^64"),
  ("array_snapshot_multi_pop_front", "needs ordered addresses below 2^64"),
  ("bounded_int_is_zero", "the goal leaves out that the type is one integer"),
  ("coupon_buy", "the goal leaves out that a coupon has no cells"),
  ("downcast", "the meaning depends on the ranges of both types"),
  ("ec_point_is_zero", "needs a point on the curve"),
  ("ec_state_add", "needs points on the curve"),
  ("ec_state_try_finalize_nz", "needs points on the curve and cells from memory"),
  ("enum_boxed_match", "needs the selector from memory"),
  ("int_range_pop_front", "the goal leaves out that the type is one integer"),
  ("int_range_try_new", "the goal leaves out that the type is one integer"),
  ("into_u96_guarantee", "the goal leaves out that the type is one integer"),
  ("m31_add", "no rule for packed field elements yet"),
  ("m31_div", "no rule for packed field elements yet"),
  ("m31_mul", "no rule for packed field elements yet"),
  ("m31_sub", "no rule for packed field elements yet"),
  ("qm31_add", "no shape for packed field elements"),
  ("qm31_div", "no shape for packed field elements"),
  ("qm31_mul", "no shape for packed field elements"),
  ("qm31_pack", "no rule for packed field elements yet"),
  ("qm31_sub", "no shape for packed field elements"),
  ("qm31_unpack", "no shape for packed field elements"),
  ("u256_guarantee_inv_mod_n", "the relation gives no sizes before its products are verified"),
  ("upcast", "the goal leaves out that one range contains the other"),
  ("withdraw_gas", "proved without a builtin charge; a charge needs a bound on prices"),
  ("withdraw_gas_all", "proved without a builtin charge; a charge needs a bound on prices")]

end HairyCairoChecker.V1.Described
