import HairyCairoSpec.Refine.AutomaticSafeRules
import HairyCairoChecker.SierraCasm.Kernel

/-! # Match on an enum with variants that cannot exist

A component without events has an empty enum of events, and the event type of a contract has a variant for
it. No value has this variant. Its shape is `none`, whose size is zero, while Sierra declares one cell, so
the rule `Safe.choose` does not apply. The rules here compare sizes only for variants that can exist. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (LibfuncSem)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-- As `Safe.agrees`, but a variant that cannot exist has no size to compare. -/
def agreesOrNone (size : Nat) (sizes : List Nat) (xs : List (Felt × Nat × Shape)) : Bool :=
  xs.length == sizes.length && (List.range xs.length).all fun k =>
    ((xs[k]?).any fun (s, pad, x) => x == .none || (s == tag sizes.length k && x.uniform &&
      x.size == sizes.getD k 0 && pad + x.size == size)) &&
    (List.range xs.length).all fun j => tag sizes.length k != tag sizes.length j || k == j

/-- Match on such an enum. The branch of an impossible variant gets an impossible value. -/
def chooseOrNone {sem : LibfuncSem} {size : Nat} {sizes : List Nat} (sel : Selects sem size sizes)
    (e : Shape) (xs : List (Felt × Nat × Shape)) (he : e.variants = some xs)
    (ok : agreesOrNone size sizes xs) : SRule (fun _ => sem) where
  inputs := [e]
  outputs := xs.map fun x => [x.2.2]
  valid _ _ _ _ h := by
    obtain ⟨v, rfl, hv⟩ := Safe.one h
    obtain ⟨k, s, pad, x, q, w, hk, hq, rfl, hw⟩ := Shape.variants_valid he hv
    simp only [agreesOrNone, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨len, ok⟩ := ok
    have lt : k < xs.length := (List.getElem?_eq_some_iff.mp hk).1
    have at' := ok k lt
    simp only [hk, Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at at'
    obtain ⟨rfl | ⟨⟨⟨hs, u⟩, hx⟩, hp⟩, inj⟩ := at'
    · exact hw.elim
    have wl := hw.length u
    obtain ⟨pre, all⟩ := sel k s (q ++ w) (len ▸ lt) hs (by rw [List.length_append]; omega)
    refine ⟨pre, fun b ys rel => ?_⟩
    obtain ⟨hb, eq, rfl⟩ := all b ys rel
    have kb := (inj b (len ▸ hb)).resolve_left (fun ne => ne (hs ▸ eq))
    subst b
    refine ⟨[x], by rw [List.getElem?_map, hk]; rfl, ?_⟩
    rw [← hx, show size - x.size = q.length by omega, List.drop_left]
    exact .cons hw .nil

private def matching {sem : LibfuncSem} {size : Nat} {sizes : List Nat} (sel : Selects sem size sizes) :
    List Shape → List (SRule (fun _ => sem))
  | [e] =>
    match h : e.variants with
    | some xs => if ok : agreesOrNone size sizes xs then [chooseOrNone sel e xs h ok] else []
    | none => []
  | _ => []

/-- Rules for a match on these shapes. -/
def choices : (op : Impl) → List Shape → List (SRule op.sem)
  | .enumMatch _ a b, ss => matching (two_selects a b) ss
  | .enumMatchN n sizes _, ss => if h : 2 < sizes.length then matching (many_selects n sizes h) ss else []
  | .enumV2 false [a, b] _, ss => matching (two_selects a b) ss
  | .enumV2 false (a :: b :: c :: rest) _, ss =>
    matching (many_selects ((a :: b :: c :: rest).foldl max 0) (a :: b :: c :: rest) (by simp)) ss
  | _, _ => []

end HairyCairoChecker.V1.Starknet
