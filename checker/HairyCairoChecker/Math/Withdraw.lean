import HairyCairoChecker.Math.DirectRun

/-! # Constant-cost gas withdrawal, generic over its layout

`withdraw_gas` when the metadata supplies a constant charge `k < 2^128`
and no builtin token counts, so the registry selects `Impl.withdrawGas k`.
For a counter `g < 2^128` the first branch is taken exactly when `k ≤ g`
and leaves `g - k`; otherwise the counter is returned unchanged. Both
branches advance the range-check pointer by one. The pointer and counter
may sit at any reference, the pointer may carry any buffer offset and the
failure target may be any displacement (`withdrawGasImpl_sound`).

This is the operation rule only. That `k` is the right charge for the
statement (the `gas_metadata` obligation), runtime-priced withdrawals and
`withdraw_gas_all` are separate and remain open here.
-/

namespace HairyCairoChecker.Math.Withdraw

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/withdraw/v1"

/-- The constant charge selected by the registry from the metadata. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Nat :=
  match p.implFor d ctx with
  | some (.withdrawGas k) => some k
  | _ => none

/-- Branch and outputs as integers. -/
def Law (k : Nat) (xs : List Value) (b : Nat) (ys : List Value) : Prop :=
  ∀ rc g, xs = [[rc], [g]] → (b = 0 ↔ k ≤ g.val) ∧
    ∃ r : Felt, ys = [[rc + 1], [r]] ∧ r.val = if k ≤ g.val then g.val - k else g.val

private theorem run (R : RunContext) (fresh : Felt) (k : Nat) (p g : Felt) (bound : g.val < 2 ^ 128) :
    (Executable.run R fresh (.withdrawGas k) [[p], [g]]).isSome := by
  have code : Executable.step R fresh (.withdrawGas k) [[p], [g]] =
      if bound : g.val < 2 ^ 128 then
        if enough : k ≤ g.val then
          ((if small : g.val - k < PRIME then some ⟨⟨g.val - k, small⟩, rfl⟩ else none :
              Option {x : Felt // x.val = g.val - k}) >>= fun rest =>
            pure ⟨0, [[p + 1], [rest.val]], ⟨p, g, rfl, bound⟩,
              ⟨p, g, rest.val, rfl, rfl, .inl ⟨rfl, enough, rest.property⟩⟩⟩)
        else
          pure ⟨1, [[p + 1], [g]], ⟨p, g, rfl, bound⟩,
            ⟨p, g, g, rfl, rfl, .inr ⟨rfl, Nat.lt_of_not_ge enough, rfl⟩⟩⟩
      else none := rfl
  have small : g.val - k < PRIME := Nat.lt_of_le_of_lt (Nat.sub_le _ _) g.isLt
  rw [Executable.run, code, dite_eq_left_of_eq_true (eq_true bound)]
  split <;> rfl

/-- The family record. -/
def rule : Direct.Rule where
  key := "withdraw"
  names := ["withdraw_gas"]
  version := version
  L := Nat
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d _ => d.generic = "withdraw_gas" ∧ d.args = []
  nominal := fun _ _ _ => inferInstance
  Legal := fun k => k < 2 ^ 128
  legal := fun _ => inferInstance
  impl := fun k => .withdrawGas k
  sem := fun k => withdrawGas k
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  exact := true
  det := fun k _ _ => withdrawGas_det k
  Dom := fun _ xs => ∃ rc g, xs = [[rc], [g]] ∧ g.val < 2 ^ 128
  dom := fun _ _ _ _ _ pre _ => pre
  inhabited := fun _ _ => ⟨[[0], [0]], 0, 0, rfl, by decide⟩
  total := fun k _ R fresh _ ⟨rc, g, e, bound⟩ => by
    rw [e]
    exact run R fresh k rc g bound
  Law := Law
  law := fun k _ xs b ys _ rel rc g e => by
    obtain ⟨rc', g', r, e', rfl, h⟩ := rel
    rw [e] at e'
    simp only [List.cons.injEq, and_true] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases h with ⟨rfl, le, hr⟩ | ⟨rfl, lt, rfl⟩
    · exact ⟨⟨fun _ => le, fun _ => rfl⟩, r, rfl, by simp [le, hr]⟩
    · exact ⟨⟨nofun, fun le => absurd lt (Nat.not_lt.mpr le)⟩, _, rfl,
        by simp [Nat.not_le.mpr lt]⟩

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

private def code := withdrawGasCode 3 ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ 1000

/-- Standalone execution of a charge of 3 against a counter of 10, with the
hint flag and the range-checked remainder in explicit cells. -/
theorem witness : Direct.Realized rule (3 : Nat) [[100], [10]] := by
  refine Direct.realized (T := 1000) (rs := [[.deref ⟨.fp, 0⟩], [.deref ⟨.fp, 1⟩]]) (s := ⟨1, 60, 50⟩)
    (t := ⟨11, 62, 50⟩) (n := 3)
    (mem := Direct.image code [(50, 100), (51, 10), (60, 1), (61, 7), (100, 7)])
    (by change 3 < 2 ^ 128; decide) rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl, ⟨100, 10, rfl, by decide⟩, ?_,
      fun _ => rfl⟩ ?_ (by decide)
  · intro cell k h p hp j hj v hv
    cases h
    cases hp
    change j < 1 at hj
    change some _ = some v at hv
    cases hv
    revert hj
    revert j
    decide
  · derive_family code

end HairyCairoChecker.Math.Withdraw
