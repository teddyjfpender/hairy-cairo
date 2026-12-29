import HairyCairoSpec.Trust.OsChain
import HairyCairoSpec.Refine.Field

/-! # Restrict a bootloader's builtin facts to one task

The simple bootloader checks its own range-check prefix by a bit decomposition, unlike
the first-cell check of the OS. The following hypotheses describe equations in one
memory. They do not identify a deployed program, prove that it enforces those equations,
or match a task's actual entry and return slots to the supplied endpoints.
See `docs/spec/os-assumptions.md` for those obligations. -/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The field equations of the recursive check in `verify_non_negative`. The quotient
is a witness. There is no premise about the hint that supplies it. -/
def BitSteps : Nat → Felt → Prop
  | 0, x => x = 0
  | n + 1, x => ∃ q : Felt, (x - (q + q)) = (x - (q + q)) * (x - (q + q)) ∧ BitSteps n q

/-- The equations alone bound the additional checks, before using any range checks. -/
theorem BitSteps.small {n : Nat} {x : Felt} (h : BitSteps n x) (limit : n ≤ 64) : x.val < 2 ^ n := by
  induction n generalizing x with
  | zero => change x = 0 at h; subst x; decide
  | succ n ih =>
    obtain ⟨q, bit, rest⟩ := h
    have less := ih rest (by omega)
    have room := Nat.pow_le_pow_right (n := 2) (by decide) (show n ≤ 64 by omega)
    have := two_pow_251_lt_PRIME
    have tiny : (x - (q + q)).val < 2 := by
      rcases CairoPrime.idempotent bit with e | e <;> rw [e] <;> decide
    have eq : x = q + q + (x - (q + q)) := by grind
    have sum := congrArg Fin.val eq
    have dbl : (q + q).val = q.val + q.val := Felt.val_add_of_lt (by omega)
    rw [Felt.val_add_of_lt (by omega), dbl] at sum
    rw [Nat.pow_succ]
    omega

/-- Hypotheses for a simple bootloader run. We assume range validity for the
received and returned endpoints directly. Matching these to public input is a separate
obligation. Here `i` indexes tasks.
The first cell of the bootloader is never assumed to be a length. -/
structure TaskChecks (mem : Memory) (n : Nat) (r : OsRange) : Prop where
  /-- Order, address bound and range checks for the outer interval. -/
  publicRange : RcSegment mem r.received.val r.returned.val
  /-- The loader's own net use is small. -/
  forward : ∃ k, k < 2 ^ 64 ∧ r.split = r.received + Felt.ofNat' k
  /-- 64 steps of the check after relocation. -/
  additional : BitSteps 64 (r.returned - r.split)
  /-- The first task starts after the loader's checks. -/
  first : r.before 0 = r.split
  /-- Successive tasks use consecutive parts. -/
  next : ∀ i, i < n → r.before (i + 1) = r.after i
  /-- The loader returns the last pointer. -/
  last : r.returned = r.before n
  /-- A check for every task, in the loader's own part. -/
  counted : ∀ i, i < n → r.received.val ≤ r.cell i ∧ r.cell i < r.split.val ∧
    mem (r.cell i) = some (r.after i - r.before i)
  /-- The total number of tasks is bounded. -/
  tasks : n ≤ 2 ^ 64

namespace TaskChecks

variable {mem : Memory} {n : Nat} {r : OsRange}

/-- The split is inside the outer segment. In particular the count cells are checked. -/
theorem own (h : TaskChecks mem n r) : RcSegment mem r.received.val r.split.val := by
  have len := h.additional.small (Nat.le_refl _)
  have := h.publicRange.le
  have := h.publicRange.bound
  have := two_pow_251_lt_PRIME
  obtain ⟨k, small, forward⟩ := h.forward
  have split : r.split.val = r.received.val + k := by
    rw [forward, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]
  have eq : r.returned = r.split + (r.returned - r.split) := by grind
  have sum := congrArg Fin.val eq
  rw [Felt.val_add_of_lt (by omega)] at sum
  exact h.publicRange.sub (Nat.le_refl _) (by omega) (by omega)

/-- The order and both whole-range premises for an OS at task `i`. Its start and stop
must be identified with these two pointers, even when neither endpoint is public. -/
theorem task_range (h : TaskChecks mem n r) {i : Nat} (lt : i < n) :
    RcSegment mem (r.before i).val (r.after i).val := by
  have bound : ∀ j, j < n → OsChain.advance r j ≤ 2 ^ 128 := by
    intro j hj
    obtain ⟨lo, hi, at_⟩ := h.counted j hj
    exact Nat.le_of_lt (h.own.valid _ lo hi _ at_)
  have sum := total_le bound n (Nat.le_refl _)
  have := Nat.mul_le_mul_right (2 ^ 128) h.tasks
  have := h.own.bound
  have := two_pow_251_lt_PRIME
  have before : ∀ j, j ≤ n → (r.before j).val = r.split.val + total (OsChain.advance r) j := by
    intro j hj
    have step : ∀ k, k < n → r.before (k + 1) = r.before k + Felt.ofNat' (OsChain.advance r k) := by
      intro k hk
      rw [h.next k hk, OsChain.advance, Felt.ofNat'_val]
      grind
    have eq := walk (b := r.split.val) (by rw [h.first, Felt.ofNat'_val]) step j hj
    have le := total_mono (d := OsChain.advance r) hj
    rw [eq, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have p := before i (Nat.le_of_lt lt)
  have q := before (i + 1) lt
  rw [h.next i lt] at q
  have end_ := before n (Nat.le_refl _)
  rw [← h.last] at end_
  have : total (OsChain.advance r) i ≤ total (OsChain.advance r) (i + 1) := total_mono (Nat.le_succ i)
  have := total_mono (d := OsChain.advance r) (i := i + 1) lt
  have := h.own.le
  exact h.publicRange.sub (by omega) (by omega) (by omega)

/-- The corresponding task base bound and whole-prefix facts for another builtin.
The loader's own uses, task advances and outer segment semantics remain explicit. -/
theorem task_builtin (h : TaskChecks mem n r) {F : AirFns} {K : Kind} {s : OsSegment} {call : Nat → OsCall}
    (chain : OsSegmentChain F K mem n call r s) (stop : s.stop.val < 2 ^ 64) {i : Nat} (lt : i < n) :
    (s.before i).val < 2 ^ 64 ∧
    ∀ c, (s.before i).val + c * K.width ≤ (s.after i).val → AirContract F K mem (s.before i) c :=
  chain.task_segment h.own h.tasks stop lt

end TaskChecks

end HairyCairoSpec.Trust
