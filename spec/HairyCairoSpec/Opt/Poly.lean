import HairyCairoSpec.Felt

/-! # Symbolic field values for loop translation validation (O1/O2)

The O2 checker (`HairyCairoChecker/Opt`) runs a loop function of the old and of the new CASM
symbolically and compares what they compute. Values are polynomials over `felt252` in three
kinds of atoms:

* `var k`: the loop-carried cell at offset `k` below `ap` at the loop's cut point (the state of
  one iteration);
* `arg c`: the function's argument cell `[fp + c]` (`c ≤ -3`), fixed for the whole run;
* `ev s`: a value the iteration obtains from outside the loop function's own arithmetic (a call's
  result, a hint's output, a memory cell read through a pointer), named by its position `s` on
  the path. It is fixed for one iteration only.

A polynomial is a list of terms `(coefficient, monomial)`, a monomial a list of atoms (their
product). Nothing here is canonical: `HairyCairoChecker.Opt` normalises; this file only fixes the
meaning (`Poly.eval`) and the operations the symbolic executor and the proofs use.
-/

namespace HairyCairoSpec.Opt

open HairyCairoSpec

/-- An atom of a symbolic value. -/
inductive Atom where
  /-- The state cell `[ap + k]` (`k < 0`) at the cut point of the current iteration. -/
  | var (k : Int)
  /-- The argument cell `[fp + c]`, fixed for the whole run. -/
  | arg (c : Int)
  /-- A value from outside the function's arithmetic, fixed for one iteration. -/
  | ev (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A product of atoms. -/
abbrev Mono := List Atom

/-- A sum of `coefficient * monomial` terms. -/
abbrev Poly := List (Felt × Mono)

/-- An interpretation of the atoms. -/
abbrev Val := Atom → Felt

/-- The value of a monomial. -/
def Mono.eval (ρ : Val) : Mono → Felt
  | [] => 1
  | a :: m => ρ a * Mono.eval ρ m

/-- The value of a polynomial. -/
def Poly.eval (ρ : Val) : Poly → Felt
  | [] => 0
  | (c, m) :: p => c * Mono.eval ρ m + Poly.eval ρ p

/-- A constant. -/
def Poly.const (c : Felt) : Poly := [(c, [])]

/-- One atom. -/
def Poly.atom (a : Atom) : Poly := [(1, [a])]

/-- Sum. -/
def Poly.add (p q : Poly) : Poly := p ++ q

/-- Multiplication by a constant. -/
def Poly.scale (c : Felt) (p : Poly) : Poly := p.map fun t => (c * t.1, t.2)

/-- Negation. -/
def Poly.neg (p : Poly) : Poly := Poly.scale (-1) p

/-- Difference. -/
def Poly.sub (p q : Poly) : Poly := Poly.add p (Poly.neg q)

/-- Product. -/
def Poly.mul (p q : Poly) : Poly :=
  p.flatMap fun t => q.map fun u => (t.1 * u.1, t.2 ++ u.2)

/-- Replaces every atom of a monomial by a polynomial. -/
def Mono.subst (f : Atom → Poly) : Mono → Poly
  | [] => Poly.const 1
  | a :: m => Poly.mul (f a) (Mono.subst f m)

/-- Replaces every atom of a polynomial by a polynomial. -/
def Poly.subst (f : Atom → Poly) : Poly → Poly
  | [] => []
  | (c, m) :: p => Poly.add (Poly.scale c (Mono.subst f m)) (Poly.subst f p)

/-- No atom of the monomial is an `ev`. -/
def Mono.noEv : Mono → Bool
  | [] => true
  | .ev _ :: _ => false
  | _ :: m => Mono.noEv m

/-- No atom of the polynomial is an `ev`: its value does not depend on the iteration's
external values. -/
def Poly.noEv : Poly → Bool
  | [] => true
  | (_, m) :: p => Mono.noEv m && Poly.noEv p

/-! ## Evaluation lemmas -/

theorem Mono.eval_append (ρ : Val) (m n : Mono) :
    Mono.eval ρ (m ++ n) = Mono.eval ρ m * Mono.eval ρ n := by
  induction m with
  | nil => simp [Mono.eval] <;> grind
  | cons a m ih => simp [Mono.eval, ih] <;> grind

theorem Poly.eval_append (ρ : Val) (p q : Poly) :
    Poly.eval ρ (p ++ q) = Poly.eval ρ p + Poly.eval ρ q := by
  induction p with
  | nil => simp [Poly.eval] <;> grind
  | cons t p ih => obtain ⟨c, m⟩ := t; simp [Poly.eval, ih]; grind

theorem Poly.eval_add (ρ : Val) (p q : Poly) :
    Poly.eval ρ (Poly.add p q) = Poly.eval ρ p + Poly.eval ρ q := Poly.eval_append ρ p q

theorem Poly.eval_const (ρ : Val) (c : Felt) : Poly.eval ρ (Poly.const c) = c := by
  simp [Poly.const, Poly.eval, Mono.eval]; grind

theorem Poly.eval_atom (ρ : Val) (a : Atom) : Poly.eval ρ (Poly.atom a) = ρ a := by
  simp [Poly.atom, Poly.eval, Mono.eval]; grind

theorem Poly.eval_scale (ρ : Val) (c : Felt) (p : Poly) :
    Poly.eval ρ (Poly.scale c p) = c * Poly.eval ρ p := by
  induction p with
  | nil => simp [Poly.scale, Poly.eval] <;> grind
  | cons t p ih =>
    obtain ⟨d, m⟩ := t
    simp only [Poly.scale, List.map_cons, Poly.eval] at ih ⊢
    rw [ih]; grind

theorem Poly.eval_neg (ρ : Val) (p : Poly) : Poly.eval ρ (Poly.neg p) = -Poly.eval ρ p := by
  rw [Poly.neg, Poly.eval_scale]; grind

theorem Poly.eval_sub (ρ : Val) (p q : Poly) :
    Poly.eval ρ (Poly.sub p q) = Poly.eval ρ p - Poly.eval ρ q := by
  rw [Poly.sub, Poly.eval_add, Poly.eval_neg]; grind

/-- One term times a polynomial. -/
theorem Poly.eval_map_mul (ρ : Val) (c : Felt) (m : Mono) (q : Poly) :
    Poly.eval ρ (q.map fun u => (c * u.1, m ++ u.2)) = c * Mono.eval ρ m * Poly.eval ρ q := by
  induction q with
  | nil => simp [Poly.eval] <;> grind
  | cons u q ih =>
    obtain ⟨d, n⟩ := u
    simp only [List.map_cons, Poly.eval] at ih ⊢
    rw [ih, Mono.eval_append]; grind

theorem Poly.eval_mul (ρ : Val) (p q : Poly) :
    Poly.eval ρ (Poly.mul p q) = Poly.eval ρ p * Poly.eval ρ q := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval] <;> grind
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    simp only [Poly.mul, List.flatMap_cons] at ih ⊢
    rw [Poly.eval_append, Poly.eval_map_mul, ih]
    simp only [Poly.eval]; grind

theorem Mono.eval_subst (ρ : Val) (f : Atom → Poly) (m : Mono) :
    Poly.eval ρ (Mono.subst f m) = Mono.eval (fun a => Poly.eval ρ (f a)) m := by
  induction m with
  | nil => simp [Mono.subst, Mono.eval, Poly.eval_const]
  | cons a m ih => simp only [Mono.subst, Mono.eval]; rw [Poly.eval_mul, ih]

/-- Substitution is composition of interpretations. -/
theorem Poly.eval_subst (ρ : Val) (f : Atom → Poly) (p : Poly) :
    Poly.eval ρ (Poly.subst f p) = Poly.eval (fun a => Poly.eval ρ (f a)) p := by
  induction p with
  | nil => simp [Poly.subst, Poly.eval]
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    simp only [Poly.subst, Poly.eval]
    rw [Poly.eval_add, Poly.eval_scale, Mono.eval_subst, ih]

theorem Mono.eval_noEv (ρ ρ' : Val) (m : Mono) (hm : Mono.noEv m = true)
    (h : ∀ a, (∀ s, a ≠ .ev s) → ρ a = ρ' a) : Mono.eval ρ m = Mono.eval ρ' m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    cases a with
    | ev s => simp [Mono.noEv] at hm
    | var k =>
      simp only [Mono.noEv] at hm
      simp only [Mono.eval]; rw [h _ (by intro s hs; cases hs), ih hm]
    | arg c =>
      simp only [Mono.noEv] at hm
      simp only [Mono.eval]; rw [h _ (by intro s hs; cases hs), ih hm]

/-- A polynomial without `ev` atoms does not see the iteration's external values. -/
theorem Poly.eval_noEv (ρ ρ' : Val) (p : Poly) (hp : Poly.noEv p = true)
    (h : ∀ a, (∀ s, a ≠ .ev s) → ρ a = ρ' a) : Poly.eval ρ p = Poly.eval ρ' p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    simp only [Poly.noEv, Bool.and_eq_true] at hp
    simp only [Poly.eval]; rw [Mono.eval_noEv ρ ρ' m hp.1 h, ih hp.2]

end HairyCairoSpec.Opt
