import HairyCairoSpec.Opt.Poly

/-! # Normal forms of symbolic values

`canon p` sorts each monomial's atoms and merges equal monomials, dropping zero terms. The
checker compares two values by normalising their difference: `isZero (p - q)`. Only soundness is
proved (`eval_canon`: normalising keeps the value), which is all the O2 rules need: a missed
equality makes the checker reject, never accept.
-/

namespace HairyCairoChecker.Opt

open HairyCairoSpec HairyCairoSpec.Opt

/-- A sort key for an atom. -/
def atomKey : Atom → String
  | .var k => "v" ++ toString k
  | .arg c => "a" ++ toString c
  | .ev s => "e" ++ s

/-- Inserts an atom into a monomial sorted by key. -/
def monoIns (a : Atom) : Mono → Mono
  | [] => [a]
  | b :: m => if (compare (atomKey a) (atomKey b)).isLE then a :: b :: m else b :: monoIns a m

/-- Sorts a monomial's atoms. -/
def monoSort : Mono → Mono
  | [] => []
  | a :: m => monoIns a (monoSort m)

/-- A sort key for a monomial. -/
def monoKey (m : Mono) : String := ",".intercalate (m.map atomKey)

/-- Adds the term `c * m` to a polynomial sorted by monomial key, merging an equal monomial. -/
def polyIns (c : Felt) (m : Mono) : Poly → Poly
  | [] => if c = 0 then [] else [(c, m)]
  | (d, n) :: p =>
    if m = n then (if c + d = 0 then p else (c + d, n) :: p)
    else if (compare (monoKey m) (monoKey n)).isLT then
      (if c = 0 then (d, n) :: p else (c, m) :: (d, n) :: p)
    else (d, n) :: polyIns c m p

/-- The normal form. -/
def canon (p : Poly) : Poly := p.foldr (fun t acc => polyIns t.1 (monoSort t.2) acc) []

/-- The value is zero in every interpretation (sound, not complete). -/
def isZero (p : Poly) : Bool := canon p == []

/-- Equal in every interpretation. -/
def eqP (p q : Poly) : Bool := isZero (Poly.sub p q)

/-- Equal or opposite in every interpretation (so one is zero iff the other is). -/
def eqPM (p q : Poly) : Bool := eqP p q || isZero (Poly.add p q)

/-- The constant a value normalises to, if any. -/
def asConst (p : Poly) : Option Felt :=
  match canon p with
  | [] => some 0
  | [(c, [])] => some c
  | _ => none

/-- A printable form of a value (normal form), for messages and keys. -/
def showPoly (p : Poly) : String :=
  match canon p with
  | [] => "0"
  | ts => " + ".intercalate (ts.map fun (c, m) =>
      if m.isEmpty then toString c.val else s!"{c.val}*{monoKey m}")

/-! ## Soundness -/

theorem eval_monoIns (ρ : Val) (a : Atom) (m : Mono) :
    Mono.eval ρ (monoIns a m) = ρ a * Mono.eval ρ m := by
  induction m with
  | nil => simp [monoIns, Mono.eval]
  | cons b m ih =>
    simp only [monoIns]
    split
    · rfl
    · simp only [Mono.eval]; rw [ih]; grind

theorem eval_monoSort (ρ : Val) (m : Mono) : Mono.eval ρ (monoSort m) = Mono.eval ρ m := by
  induction m with
  | nil => rfl
  | cons a m ih => simp only [monoSort, Mono.eval]; rw [eval_monoIns, ih]

theorem eval_polyIns (ρ : Val) (c : Felt) (m : Mono) (p : Poly) :
    Poly.eval ρ (polyIns c m p) = c * Mono.eval ρ m + Poly.eval ρ p := by
  induction p with
  | nil =>
    simp only [polyIns]
    split
    · next h => subst h; simp [Poly.eval]; grind
    · simp [Poly.eval]
  | cons t p ih =>
    obtain ⟨d, n⟩ := t
    simp only [polyIns]
    split
    · next h =>
      subst h
      split
      · next h2 => simp only [Poly.eval]; grind
      · simp only [Poly.eval]; grind
    · split
      · split
        · next h3 => subst h3; simp only [Poly.eval]; grind
        · simp only [Poly.eval]
      · simp only [Poly.eval]; rw [ih]; grind

/-- Normalising keeps the value. -/
theorem eval_canon (ρ : Val) (p : Poly) : Poly.eval ρ (canon p) = Poly.eval ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c, m⟩ := t
    simp only [canon, List.foldr_cons] at ih ⊢
    rw [eval_polyIns, eval_monoSort, ih]; rfl

theorem isZero_sound (ρ : Val) (p : Poly) (h : isZero p = true) : Poly.eval ρ p = 0 := by
  simp only [isZero, beq_iff_eq] at h
  rw [← eval_canon, h]; rfl

theorem eqP_sound (ρ : Val) (p q : Poly) (h : eqP p q = true) :
    Poly.eval ρ p = Poly.eval ρ q := by
  have := isZero_sound ρ _ h
  rw [Poly.eval_sub] at this; grind

theorem eqPM_sound (ρ : Val) (p q : Poly) (h : eqPM p q = true) :
    (Poly.eval ρ p = 0 ↔ Poly.eval ρ q = 0) := by
  simp only [eqPM, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [eqP_sound ρ p q h]
  · have := isZero_sound ρ _ h
    rw [Poly.eval_add] at this
    constructor <;> intro h' <;> grind

end HairyCairoChecker.Opt
