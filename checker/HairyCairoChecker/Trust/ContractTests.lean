import HairyCairoChecker.Trust.Provenance

/-! # Non-vacuity and refusal tests for the AIR contracts

Kernel-checked regression tests, built with the library and covered by the
axiom audit.

* **Satisfiable, with an actual record.** For the builtin-record family
  (Bitwise here) and for RangeCheck96 a concrete heap holds a real record at
  the segment base and satisfies the instance contract. So the contracts are
  not contradictory, and a discharge under them is not vacuous.
* **Refutable.** A heap whose record has the wrong output violates the
  contract. So the contracts are not trivially true either.
* **Scoped.** The contract for the first instance says nothing about a
  pointer off the chain: a heap satisfies `AirContract` for instance 0 but
  violates the per-pointer premise one cell further.
* **Refusal.** The provenance check refuses a pointer consumed by a libfunc
  that is not a listed move, and a builtin site whose pointer argument is
  not the tracked segment pointer.
-/

namespace HairyCairoChecker.V1.ContractTests

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Sierra
open HairyCairoChecker.V1 HairyCairoChecker.V1.Provenance

/-- Any fixed functions; the tests do not depend on them. -/
def fns : AirFns := ⟨id, id, id⟩

/-- A heap holding a list of cells from address zero. -/
def cells (xs : List Felt) : Heap := fun a => xs[a]?

theorem cells_lt {xs : List Felt} {a : Nat} {x : Felt} (h : cells xs a = some x) : a < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- A record addressed at felt zero, in a heap below the prime, starts at address zero. -/
theorem zero_address {base : Felt} {k : Nat} (hk : k < 2 ^ 15) (hp : (0 : Felt) = base + Felt.ofInt k)
    (small : base.val + k < PRIME) : base.val + k = 0 := by
  have v := congrArg Fin.val hp
  rw [Felt.val_add, Felt.ofInt_natCast, Felt.val_ofNat',
    Nat.mod_eq_of_lt (show k < PRIME by rw [PRIME_eq]; omega)] at v
  rw [Nat.mod_eq_of_lt small] at v
  exact v.symm

/-- Bitwise inputs `1, 1` and the correct outputs `1 & 1, 1 ^ 1, 1 | 1`. -/
def goodBitwise : Heap := cells [1, 1, 1, 0, 1]

/-- The same inputs with a wrong output lane. -/
def badBitwise : Heap := cells [1, 1, 0, 0, 0]

theorem bitwise_record_exists : Builtin.bitwise.Record goodBitwise 0 [1, 1] [1, 0, 1] :=
  ⟨rfl, rfl, 0, 0, by decide, by decide,
    by simp [Heap.Cells, goodBitwise, cells], by simp [Heap.Cells, goodBitwise, cells, Builtin.inputs]⟩

/-- **Satisfiable.** -/
theorem bitwise_satisfiable : Kind.Instance fns .bitwise goodBitwise 0 := by
  intro xs ys ⟨lx, ly, base, k, hk, hp, cx, cy⟩
  match xs, lx, cx with
  | [x₀, x₁], _, cx =>
    have lt := cells_lt cx.1
    have z := zero_address (by simp [Builtin.width, Builtin.inputs, Builtin.outputs] at hk; omega) hp
      (Nat.lt_trans lt (by decide : (5 : Nat) < PRIME))
    rw [z] at cx cy
    match ys, ly, cy with
    | [y₀, y₁, y₂], _, cy =>
      simp only [Heap.Cells, goodBitwise, cells] at cx cy
      obtain ⟨h₀, h₁, -⟩ := cx
      obtain ⟨g₀, g₁, g₂, -⟩ := cy
      simp only [Builtin.inputs, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h₀ h₁ g₀ g₁ g₂
      subst h₀ h₁ g₀ g₁ g₂
      decide

/-- **Refutable.** -/
theorem bitwise_refutable : ¬ Kind.Instance fns .bitwise badBitwise 0 := by
  intro c
  have := c [1, 1] [0, 0, 0] ⟨rfl, rfl, 0, 0, by decide, by decide,
    by simp [Heap.Cells, badBitwise, cells], by simp [Heap.Cells, badBitwise, cells, Builtin.inputs]⟩
  revert this
  decide

/-- One RangeCheck96 cell holding five. -/
def goodRc : Heap := cells [5]

/-- One RangeCheck96 cell holding `2^100`. -/
def badRc : Heap := cells [Felt.ofNat' (2 ^ 100)]

theorem rc96_record_exists : Circuit.Record96 goodRc 0 5 := ⟨0, 0, by decide, by decide, rfl⟩

/-- **Satisfiable.** -/
theorem rc96_satisfiable : Kind.Instance fns .rc96 goodRc 0 := by
  intro x ⟨base, k, hk, hp, hx⟩
  have lt := cells_lt hx
  have z := zero_address hk hp (Nat.lt_trans lt (by decide : (1 : Nat) < PRIME))
  rw [z] at hx
  simp only [goodRc, cells, List.getElem?_cons_zero, Option.some.injEq] at hx
  subst hx
  decide

/-- **Refutable.** -/
theorem rc96_refutable : ¬ Kind.Instance fns .rc96 badRc 0 := by
  intro c
  have := c _ ⟨0, 0, by decide, by decide, rfl⟩
  revert this
  decide

/-- A good instance at the base, and a bad cell right after it. -/
def scopedRc : Heap := cells [5, Felt.ofNat' (2 ^ 100)]

/-- **Scoped.** The contract on the first instance of a segment does not
reach a pointer outside the instances it names. -/
theorem contract_is_scoped :
    AirContract fns .rc96 scopedRc 0 1 ∧ ¬ Kind.Instance fns .rc96 scopedRc 1 := by
  constructor
  · intro j lt
    have : j = 0 := by omega
    subst this
    intro x ⟨base, k, hk, hp, hx⟩
    have lt := cells_lt hx
    have hp' : (0 : Felt) = base + Felt.ofInt k := by
      rw [← hp, Lift.chain_zero]
    have z := zero_address hk hp' (Nat.lt_trans lt (by decide : (2 : Nat) < PRIME))
    rw [z] at hx
    simp only [scopedRc, cells, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    decide
  · intro c
    have := c _ ⟨0, 1, by decide, by decide, rfl⟩
    revert this
    decide

/-- A table tracking one Pedersen pointer in variable 7 at statement 0. -/
def oneTable : Lift.Table := fun K i =>
  if K = .pedersen ∧ i = 0 then some (7, 0) else if K = .pedersen ∧ i = 1 then some (8, 0) else none

/-- **Refusal.** The tracked pointer consumed by field addition is refused. -/
theorem refuse_unlisted_move :
    okBranch oneTable (.feltBinOp .add) [7, 3] 0 0 1 [8] .pedersen = false := by
  decide

/-- **Refusal.** A Pedersen site whose pointer argument is another variable is refused. -/
theorem refuse_untracked_pointer : needsOk oneTable (.builtin .pedersen) [9, 3, 4] 0 = false := by
  decide

/-- **Acceptance.** The same site on the tracked pointer passes. -/
theorem accept_tracked_pointer : needsOk oneTable (.builtin .pedersen) [7, 3, 4] 0 = true := by
  decide

end HairyCairoChecker.V1.ContractTests
