import HairyCairoSpec.Sierra.Libfunc

/-! # Reference-only libfuncs, structs and locals

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/{ap_tracking.rs, structure.rs,
mem.rs, casts.rs, non_zero.rs, snapshot.rs}` and the `ToFelt252` / `IsZero` members of the
integer, `bytes31` and Starknet address modules. Values are cell tuples; none of these libfuncs
changes a cell's value.

* `passthrough`: `(a₁, …, aₖ) -> (a₁, …, aₖ)`, any `k` (including `0`): `upcast`,
  `uN_to_felt252`, `iN_to_felt252`, `bool_to_felt252`, `bytes31_to_felt252`,
  `unwrap_non_zero`, `bounded_int_wrap_non_zero`, `contract_address_to_felt252`,
  `class_hash_to_felt252`, `storage_address_to_felt252`, `storage_address_from_base`,
  `into_u96_guarantee`, and with `k = 0` `revoke_ap_tracking`, `disable_ap_tracking`,
  `enable_ap_tracking`, `finalize_locals`.
* `struct_construct`: the members' cells, concatenated.
* `struct_deconstruct<S>`, `struct_snapshot_deconstruct<S>`: the struct's cells split by the
  members' sizes.
* `alloc_local<T>`: `() -> (uninitialised T)`. An uninitialised local has no value Sierra can
  read; it is any tuple of the type's size (it is the cells the later `store_local` writes).
* `store_local<T>`: `(uninitialised T, a) -> (a)`.
-/

namespace HairyCairoSpec.Sierra

/-- `(a₁, …, aₖ) -> (a₁, …, aₖ)`. -/
def passthrough : LibfuncSem where
  branches := 1
  pre _ := True
  rel b ins outs := b = 0 ∧ outs = ins

/-- `struct_construct`: the members' cells, in order. -/
def structConstruct : LibfuncSem where
  branches := 1
  pre _ := True
  rel b ins outs := b = 0 ∧ outs = [ins.flatten]

/-- Splits a list by sizes. -/
def splitBy {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | n :: ns, v => v.take n :: splitBy ns (v.drop n)

/-- `struct_deconstruct<S>` with member sizes `sizes`. -/
def structDeconstruct (sizes : List Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ v, ins = [v] ∧ v.length = sizes.sum
  rel b ins outs := b = 0 ∧ ∃ v, ins = [v] ∧ outs = splitBy sizes v

/-- `alloc_local<T>` for a type of `n` cells: an uninitialised value of that size. -/
def allocLocal (n : Nat) : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ ∃ v, outs = [v] ∧ v.length = n

/-- `store_local<T>`: the local now holds `a`. -/
def storeLocal : LibfuncSem where
  branches := 1
  pre ins := ∃ u a, ins = [u, a] ∧ u.length = a.length
  rel b ins outs := b = 0 ∧ ∃ u a, ins = [u, a] ∧ outs = [a]

theorem passthrough_det : passthrough.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem structConstruct_det : structConstruct.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem structDeconstruct_det (sizes : List Nat) : (structDeconstruct sizes).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, v, rfl, rfl⟩ ⟨rfl, v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, rfl⟩

theorem storeLocal_det : storeLocal.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, u, a, rfl, rfl⟩ ⟨rfl, u', a', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
