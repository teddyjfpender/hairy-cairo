/-! # Returning an unspent constant to the gas counter

A refund transfers prepaid units to the caller. The wallet and the
caller counter move in opposite directions. This contract uses ordinary
integers and the 64-bit counter of the available-gas ABI. There is no
runtime price table in this specialization.
-/

namespace HairyCairoSpec.Math.Redeposit

/-- Constant credit, under an explicit headroom requirement. -/
def version := "hc-math/redeposit/v1"

/-- The operation has a single input and returns one updated counter. -/
def name := "redeposit_gas"

/-- The caller must be able to accept this credit without overflow. -/
abbrev Admits (k g : Nat) := g + k < 2^64

/-- Independent balance law. The entire increase is the indexed refund. -/
def Balance (k g z : Nat) : Prop := g < 2^64 ∧ z < 2^64 ∧ (z : Int) - g = k

/-- No clipping, subtraction, wrapping or replacement by the credit. -/
def credit (k g : Nat) := g + k

theorem exact_credit {k g z : Nat} :
    Balance k g z ↔ Admits k g ∧ z = credit k g := by
  unfold Balance Admits credit
  omega

theorem inhabited (k : Nat) : (∃ g, Admits k g) ↔ k < 2^64 := by
  unfold Admits
  constructor
  · rintro ⟨_,h⟩
    omega
  · exact fun h => ⟨0, by omega⟩

/-- This is the largest safe input domain for this counter type and amount. -/
theorem headroom (k g : Nat) : (∃ z, Balance k g z) ↔ Admits k g := by
  simp [exact_credit]

/-- A uniform gas-to-gas rule must also work on the largest legal counter. -/
theorem uniform (k : Nat) : (∀ g, g < 2^64 → Admits k g) ↔ k = 0 := by
  unfold Admits
  constructor
  · intro h
    have := h (2^64-1) (by decide)
    omega
  · intro h g hg
    omega

/-- Exact conservation, including the solver's own fee on this edge. -/
theorem conservation {k g z : Nat} {before after fee : Int}
    (balanced : Balance k g z) (refund : (k : Int) = before - (after + fee)) :
    (g : Int) + before = (z : Int) + after + fee := by
  unfold Balance at balanced
  omega

/-- Project a branch to the nominal gas variables only. A silent edge
keeps the owner. A consuming edge hands off exactly one token. -/
inductive Handoff : Nat → List Nat → List Nat → Nat → Prop where
  /-- Keep the unique live variable. -/
  | keep (x : Nat) : Handoff x [] [] x
  /-- Consume the live variable once and replace it with the only result. -/
  | move (x y : Nat) : Handoff x [x] [y] y

/-- A finite path of gas-variable uses and definitions. -/
inductive Lineage : Nat → List (List Nat × List Nat) → Nat → Prop where
  /-- Stop with this variable still live. -/
  | stop (x : Nat) : Lineage x [] x
  /-- Follow the selected branch with its exact argument and result multiplicities. -/
  | step {x y z : Nat} {xs ys : List Nat} {rest : List (List Nat × List Nat)}
      (first : Handoff x xs ys y) (tail : Lineage y rest z) :
      Lineage x ((xs,ys)::rest) z

variable {x y z : Nat} {xs ys : List Nat} {events : List (List Nat × List Nat)}

theorem Handoff.unique (a : Handoff x xs ys y) (b : Handoff x xs ys z) : y = z := by
  cases a <;> cases b <;> rfl

theorem Lineage.unique (a : Lineage x events y) (b : Lineage x events z) : y = z := by
  induction a with
  | stop => cases b; rfl
  | step first _ ih =>
    cases b with
    | step next tail =>
      cases first.unique next
      exact ih tail

/-- No transition can drop or duplicate the token, including at joins.
Summed uses equal summed results along every prefix, without a loop bound. -/
theorem Lineage.conserved (line : Lineage x events y) :
    (∀ event ∈ events, event.1.length = event.2.length ∧ event.1.length ≤ 1) ∧
    (events.map (fun e => e.1.length)).sum = (events.map (fun e => e.2.length)).sum := by
  induction line with
  | stop => simp
  | step first _ ih =>
    rw [List.forall_mem_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih.2]
    exact ⟨⟨by cases first <;> simp, ih.1⟩,by cases first <;> rfl⟩

end HairyCairoSpec.Math.Redeposit
