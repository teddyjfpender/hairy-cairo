import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Sierra.Libfuncs.Box

/-! # `unbox`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/boxing.rs`, `build_unbox`: no code;
for a box `[c]` of a type of `n` cells, the output reference is `[[c] + 0], .., [[c] + (n - 1)]`.
The reference reads the heap where it is used, and memory is write-once, so the value it has is
the `n` cells the box points to: exactly `Sierra.unbox n` at the run's memory.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A relation that may read the heap, implemented by no code. -/
theorem implementsH_of_noCode {outs : List RefExpr} {sem : HeapSem} {ins : List RefExpr}
    (h : ∀ mem s vals, (∀ a, (mem a).isSome) → evalRefs mem s ins = some vals →
      (sem mem).pre vals → ∃ ovs, evalRefs mem s outs = some ovs ∧ (sem mem).rel 0 vals ovs) :
    (Compiled.mk [] [⟨.fallthrough, 0, 0, outs⟩] 0 none).ImplementsH sem ins := by
  intro mem s t n vals hs hrun _
  have hout : ¬ InRange s.pc (Compiled.size ⟨[], [⟨.fallthrough, 0, 0, outs⟩], 0, none⟩) s.pc := by
    simp [InRange, Compiled.size, codeSize_nil]
  obtain ⟨ovs, hovs, hrel⟩ := h mem s vals hs.total hs.inputs hs.typed
  obtain ⟨rfl, rfl⟩ := hrun.stop hout
  exact ⟨0, ovs, _, rfl, by simp [Exit.pc, Compiled.size, codeSize_nil], by simp, rfl, rfl, hovs, hrel⟩

/-- The output reference of `unbox` for a box `[c]` of `n` cells. -/
def unboxRef (c : CellRef) (n : Nat) : RefExpr :=
  (List.range n).map fun (i : Nat) => .doubleDeref c (i : Int)

theorem mapM_map_option {α β γ : Type} (f : α → β) (g : β → Option γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (g ∘ f)
  | [] => rfl
  | x :: l => by simp [List.mapM_cons, mapM_map_option f g l]

theorem mapM_some_of_total {α β : Type} (g : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (g x).isSome) → ∃ v, l.mapM g = some v
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨v, hv⟩ := mapM_some_of_total g l (fun z hz => h z (by simp [hz]))
    exact ⟨y :: v, by simp [List.mapM_cons, hy, hv]⟩

theorem unboxRef_eval {mem : Memory} {s : Registers} {c : CellRef} {p : Felt} (n : Nat)
    (hp : c.read mem s = some p) : (unboxRef c n).eval mem s = Heap.read mem p n := by
  unfold unboxRef RefExpr.eval Heap.read
  rw [mapM_map_option]
  congr 1
  funext i
  simp only [Function.comp_def, CellExpr.eval, hp, Option.bind_some]
  rw [addr_eq (by omega)]
  simp only [Option.bind_some]
  congr 1

/-- `unbox<T>` for `T` of `n` cells, specialised: the box must be a cell `[c]`. -/
def unboxImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let c ← r.asDeref
    some ⟨[], [⟨.fallthrough, 0, 0, [unboxRef c n]⟩], 0, none⟩
  | _ => none

theorem unboxImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : unboxImpl n ins = some c) : c.ImplementsH (unbox n) ins := by
  unfold unboxImpl at h
  split at h
  case h_2 => cases h
  rename_i r
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨cell, hcell, rfl⟩ := h
  apply implementsH_of_noCode
  intro mem s vals htotal hins hpre
  obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hins
  cases hvs
  rw [RefExpr.eval_asDeref hcell] at hv
  obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp hv
  subst hxv
  obtain ⟨w, hw⟩ := mapM_some_of_total (fun i => mem (x.val + i)) (List.range n)
    (fun i _ => htotal _)
  have hread : Heap.read mem x n = some w := hw
  refine ⟨[w], ?_, rfl, x, w, rfl, hread, rfl⟩
  simp [evalRefs, unboxRef_eval n hx, hread]

end HairyCairoSpec.Refine
