import HairyCairoSpec.Felt

/-! # Binary iteration over a canonical Cairo field element

The number of remaining lower digits is r. The comparison flag records
whether the already consumed digits exceed the same low digits of P - 1.
The general bound is q + flag ≤ floor ((P - 1) / 2^(251-r)).
The terminal bit has its own rule. The proof below uses neither primality
nor any semantics for the division hint.
-/

namespace HairyCairoSpec.Opt.Power

open HairyCairoSpec

/-- Read a bit as a natural number. -/
def digit (b : Bool) : Nat := if b then 1 else 0

/-- Non-top one bits of P - 1, numbered from the top. -/
def oneAt (r : Nat) : Bool := r == 59 || r == 55

/-- Compare after extending the low parts by one bit at the high end. -/
def nextFlag (r : Nat) (bad bit : Bool) : Bool :=
  if oneAt r then bit && bad else bit || bad

/-- Prefix of P - 1 through the next r lower digits. -/
def cap : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * cap n + digit (oneAt (n + 1))

/-- The 252-digit cap is precisely the largest canonical field element. -/
theorem cap_eq : cap 251 + 1 = PRIME := by decide +kernel

/-- Iterated application counted in original loop steps. -/
def steps {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => steps f n (f x)

/-- Squaring the transition doubles the distance. -/
theorem doubled {α : Type} (f : α → α) (n : Nat) (x : α) :
    steps (fun y => f (f y)) n x = steps f (2 * n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [steps, ih, Nat.mul_succ]
    rfl

/-- One bit update, for any state space and any transition. -/
theorem binaryStep {α : Type} (f : α → α) (n : Nat) (x : α) (b : Bool) :
    steps (fun y => f (f y)) n (if b then f x else x) = steps f (2 * n + digit b) x := by
  rw [doubled]
  cases b <;> rfl

/-- All quotient and remainder cells in order, determined by the count. -/
def canonical : Nat → Nat → List (Felt × Bool)
  | 0, n => if n = 0 then [] else [(0, true)]
  | r + 1, n => if n = 0 then [] else (Felt.ofNat' (n / 2), n % 2 == 1) :: canonical r (n / 2)

/-- Successful execution of the binary loop. q' and b are arbitrary prover
outputs subject only to the field assertions. No property of a hint is used. -/
inductive Trace {α : Type} : Nat → Bool → Felt → (α → α) → α → α → List (Felt × Bool) → Prop
  /-- No remaining work. -/
  | done (r bad f x) : Trace r bad 0 f x x []
  /-- The last digit must be one and the quotient zero. The earlier digits fit. -/
  | top (f x) : Trace 0 false 1 f x (f x) [(0, true)]
  /-- Consume one low bit, conditionally apply the transition, and square. -/
  | more {r bad q q' b f x z hints}
      (hn : q ≠ 0) (he : q = q' + q' + Felt.ofNat' (digit b))
      (rest : Trace r (nextFlag (r + 1) bad b) q' (fun y => f (f y)) (if b then f x else x) z hints) :
      Trace (r + 1) bad q f x z ((q', b) :: hints)

private theorem cap_step {r n : Nat} {bad b : Bool}
    (h : n + digit (nextFlag (r + 1) bad b) ≤ cap r) :
    2 * n + digit b + digit bad ≤ cap (r + 1) := by
  rw [cap]
  cases hb : oneAt (r + 1) <;> cases bad <;> cases b <;>
    simp [nextFlag, hb, digit] at * <;> omega

private theorem unwrapped {q q' : Felt} {b : Bool}
    (eq : q = q' + q' + Felt.ofNat' (digit b)) (bound : 2 * q'.val + digit b < PRIME) :
    q.val = 2 * q'.val + digit b := by
  have hb : digit b < PRIME := by cases b <;> decide
  have dbl : q'.val + q'.val < PRIME := by omega
  rw [eq, Felt.val_add, Felt.val_add_of_lt dbl, Felt.val_ofNat', Nat.mod_eq_of_lt hb,
      ← Nat.two_mul, Nat.mod_eq_of_lt bound]

/-- Strong invariant at each digit. In particular, field division constraints
cannot describe an extra wrap around the modulus, even on the last digit. -/
theorem trace_induction {α : Type} {r : Nat} {bad : Bool} {q : Felt} {f : α → α}
    {x z : α} {hints : List (Felt × Bool)} (t : Trace r bad q f x z hints)
    (hc : cap r < PRIME) :
    q.val + digit bad ≤ cap r ∧ z = steps f q.val x ∧ hints = canonical r q.val := by
  induction t with
  | done r bad f x =>
    have pos : 0 < cap r := by
      induction r with
      | zero => decide
      | succ r ih => rw [cap]; omega
    have small : digit bad ≤ 1 := by cases bad <;> decide
    have zero : (0 : Felt).val = 0 := rfl
    rw [zero]
    exact ⟨by omega, rfl, by cases r <;> rfl⟩
  | top f x => exact ⟨by decide, rfl, rfl⟩
  | @more r bad q q' b f x z hints hn he _ ih =>
    have smaller : cap r < PRIME := by rw [cap] at hc; omega
    obtain ⟨bound, hz, witness⟩ := ih smaller
    have h := cap_step bound
    have hv := unwrapped he (by omega)
    have hn' : q.val ≠ 0 := fun h0 => hn (Fin.ext h0)
    refine ⟨by omega, ?_, ?_⟩
    · rw [hz, binaryStep, hv]
    · have half : q.val / 2 = q'.val := by cases b <;> simp [digit] at hv <;> omega
      have odd : (q.val % 2 == 1) = b := by cases b <;> simp [digit] at hv ⊢ <;> omega
      have same : Felt.ofNat' q'.val = q' := by
        apply Fin.ext
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt q'.isLt]
      rw [canonical, ite_eq_right hn', half, odd, same, witness]

/-- A successful run computes exactly the requested number of applications
and the entire sequence of hint outputs is uniquely determined. -/
theorem power_sound {α : Type} {n : Felt} {f : α → α} {x z : α}
    {hints : List (Felt × Bool)} (t : Trace 251 false n f x z hints) :
    z = steps f n.val x ∧ hints = canonical 251 n.val :=
  (trace_induction t (by have := cap_eq; omega)).2

private theorem next_cap {r n : Nat} {bad b : Bool}
    (h : 2 * n + digit b + digit bad ≤ cap (r + 1)) :
    n + digit (nextFlag (r + 1) bad b) ≤ cap r := by
  rw [cap] at h
  cases hb : oneAt (r + 1) <;> cases bad <;> cases b <;>
    simp [nextFlag, hb, digit] at * <;> omega

/-- There are witnesses for every allowed input, not merely a uniqueness
property of successful executions. -/
theorem trace_total {α : Type} (r : Nat) (bad : Bool) (q : Felt) (f : α → α) (x : α)
    (h : q.val + digit bad ≤ cap r) :
    Trace r bad q f x (steps f q.val x) (canonical r q.val) := by
  induction r generalizing q bad f x with
  | zero =>
    by_cases hz : q.val = 0
    · have heq : q = 0 := Fin.ext hz
      subst q
      exact .done _ _ _ _
    · rw [cap] at h
      have heq : q = 1 := Fin.ext (show q.val = 1 by omega)
      have hbad : bad = false := by cases bad <;> simp [digit] at * <;> omega
      subst q bad
      exact .top _ _
  | succ r ih =>
    by_cases hz : q.val = 0
    · have heq : q = 0 := Fin.ext hz
      subst q
      exact .done _ _ _ _
    let b := q.val % 2 == 1
    let u := Felt.ofNat' (q.val / 2)
    have hu : u.val = q.val / 2 := by
      have := q.isLt
      exact (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (by omega))
    have hv : q.val = 2 * u.val + digit b := by
      rw [hu]
      simp only [digit, b, beq_iff_eq]
      split <;> omega
    have he : q = u + u + Felt.ofNat' (digit b) := by
      have := q.isLt
      have hb : digit b < PRIME := by cases b <;> decide
      apply Fin.ext
      rw [Felt.val_add, Felt.val_add_of_lt (by omega : u.val + u.val < PRIME), Felt.val_ofNat' (digit b),
          Nat.mod_eq_of_lt hb, ← Nat.two_mul, ← hv, Nat.mod_eq_of_lt this]
    rw [canonical, ite_eq_right hz, ← hu, hv, ← binaryStep]
    have hq : Felt.ofNat' u.val = u := by
      apply Fin.ext
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt u.isLt]
    rw [hq, ← hv]
    exact .more (fun e => hz (e ▸ rfl)) he (ih _ _ _ _ (next_cap (b := b) (by omega)))

/-- Honest division always completes the powered path. -/
theorem power_total {α : Type} (n : Felt) (f : α → α) (x : α) :
    Trace 251 false n f x (steps f n.val x) (canonical 251 n.val) := by
  apply trace_total
  have := cap_eq
  have := n.isLt
  simp only [digit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

/-- The test emitted for the two exceptional lower bits. This finite check
does not assume that every nonzero residue has an inverse. -/
theorem test_oneAt : ∀ r : Fin 252,
    (Felt.ofInt (-(r.val : Int)) + Felt.ofInt 59) *
        (Felt.ofInt (-(r.val : Int)) + Felt.ofInt 55) = 0 ↔ oneAt r.val = true := by
  decide +kernel

/-- Ordinary pre-tested loop semantics, including the zero-trip case. -/
inductive Countdown {α : Type} (f : α → α) (count : α → Felt) : α → α → Prop
  /-- The zero test exits. -/
  | stop {x} (h : count x = 0) : Countdown f count x x
  /-- The nonzero test takes one original step. -/
  | advance {x z} (h : count x ≠ 0) (tail : Countdown f count (f x) z) : Countdown f count x z

/-- The old unit-stride loop ends after exactly the canonical count. -/
theorem countdown_steps {α : Type} {f : α → α} {count : α → Felt}
    (stride : ∀ y, count (f y) = count y - 1) (x : α) :
    Countdown f count x (steps f (count x).val x) := by
  generalize hn : (count x).val = n
  induction n generalizing x with
  | zero => exact .stop (Fin.ext hn)
  | succ n ih =>
    refine .advance (fun h => ?_) (ih (f x) ?_)
    · rw [h] at hn
      exact Nat.zero_ne_add_one n hn
    · have hlt := (count x).isLt
      rw [stride, Felt.val_sub]
      have one : (1 : Felt).val = 1 := rfl
      rw [one, hn, show PRIME - 1 + (n + 1) = n + PRIME by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]

/-- Refinement of the original pre-tested loop, for every successful bit trace. -/
theorem refine_countdown {α : Type} {f : α → α} {count : α → Felt}
    (stride : ∀ y, count (f y) = count y - 1) {x z : α} {hints : List (Felt × Bool)}
    (t : Trace 251 false (count x) f x z hints) :
    Countdown f count x z ∧ hints = canonical 251 (count x).val := by
  obtain ⟨hz, unique⟩ := power_sound t
  exact ⟨hz.symm ▸ countdown_steps stride x, unique⟩

end HairyCairoSpec.Opt.Power
