import HairyCairoSpec.Cairo.Meaning

/-!
# Endings as lists of cells

A runner or verifier sees felts, not typed values. `Ty.cells` writes a value the way Sierra 2.22.0
stores it, and `Ending.fold` turns an ending into any type that keeps such lists. This is the one
place where `outOfGas` is erased: a failed automatic withdrawal panics with `'Out of gas'`, and
the machine cannot show more than that. `Ending.fold_injective` proves that nothing else is lost.

The layout covers types without arrays, because an array is stored as two addresses. The tag of
an enum follows `get_variant_selector` in `invocations/enm.rs` of `cairo-lang-sierra-to-casm`
2.22.0. Trusted specification, except for the theorems; see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-! ## Layout -/

mutual
/-- The number of cells of each value of the type. -/
def Ty.width : Ty → Nat
  | .felt | .int _ => 1
  | .nonzero t => t.width
  | .tup ts => Ty.widthSum ts
  | .enm ts => 1 + Ty.widthMax ts
  | .arr _ => 2
/-- The cells of a tuple. -/
def Ty.widthSum : List Ty → Nat
  | [] => 0
  | t :: ts => t.width + Ty.widthSum ts
/-- The cells of the longest payload. -/
def Ty.widthMax : List Ty → Nat
  | [] => 0
  | t :: ts => max t.width (Ty.widthMax ts)
end

/-- The first cell of variant `k` of `n`. With more than two variants it is a jump distance. -/
def variantTag (n k : Nat) : Nat := if n ≤ 2 then k else 2 * (n - k) - 1

mutual
/-- The cells of a value. A payload stands at the end, after zeros. An array has no cells here,
and `Ty.flat` excludes it. -/
def Ty.cells : Ty → Val → List Felt
  | .felt, .felt x => [x]
  | .int _, .int _ z => [Felt.ofInt z]
  | .nonzero t, v => t.cells v
  | .tup ts, .tup vs => Ty.cellsAll ts vs
  | .enm ts, .enm k v =>
      let payload := Ty.cellsAt ts k v
      Felt.ofNat' (variantTag ts.length k) ::
        (List.replicate (Ty.widthMax ts - payload.length) 0 ++ payload)
  | _, _ => []
/-- The cells of several values in order. -/
def Ty.cellsAll : List Ty → List Val → List Felt
  | t :: ts, v :: vs => t.cells v ++ Ty.cellsAll ts vs
  | _, _ => []
/-- The cells of a payload of variant `k`. -/
def Ty.cellsAt : List Ty → Nat → Val → List Felt
  | t :: _, 0, v => t.cells v
  | _ :: ts, k + 1, v => Ty.cellsAt ts k v
  | [], _, _ => []
end

mutual
/-- The type has no array, and its tags are below the prime. -/
def Ty.flat : Ty → Bool
  | .felt | .int _ => true
  | .nonzero t => t.flat
  | .tup ts => Ty.allFlat ts
  | .enm ts => decide (ts.length < 2 ^ 64) && Ty.allFlat ts
  | .arr _ => false
/-- `Ty.flat` for each member. -/
def Ty.allFlat : List Ty → Bool
  | [] => true
  | t :: ts => t.flat && Ty.allFlat ts
end

/-! ## Each value has its own cells -/

mutual
theorem Ty.cells_length : ∀ {t : Ty} {v : Val}, t.flat = true → t.has v = true →
    (t.cells v).length = t.width
  | .felt, v, _, h | .int _, v, _, h => by
    cases v <;> simp [Ty.has] at h
    simp [Ty.cells, Ty.width]
  | .nonzero t, v, f, h => by
    simp only [Ty.has, Bool.and_eq_true] at h
    simpa only [Ty.cells, Ty.width] using Ty.cells_length (by simpa only [Ty.flat] using f) h.1
  | .tup ts, v, f, h => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
    simpa [Ty.cells, Ty.width] using Ty.cellsAll_length (by simpa [Ty.flat] using f) h
  | .enm ts, v, f, h => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at f
    have := Ty.cellsAt_length f.2 h
    simp [Ty.cells, Ty.width]; omega
  | .arr _, _, f, _ => by simp [Ty.flat] at f
theorem Ty.cellsAll_length : ∀ {ts : List Ty} {vs : List Val}, Ty.allFlat ts = true →
    Ty.hasAll ts vs = true → (Ty.cellsAll ts vs).length = Ty.widthSum ts
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Ty.hasAll] at h
  | t :: ts, v :: vs, f, h => by
    simp only [Ty.allFlat, Ty.hasAll, Bool.and_eq_true] at f h
    simp [Ty.cellsAll, Ty.widthSum, Ty.cells_length f.1 h.1, Ty.cellsAll_length f.2 h.2]
theorem Ty.cellsAt_length : ∀ {ts : List Ty} {k : Nat} {v : Val}, Ty.allFlat ts = true →
    Ty.hasAt ts k v = true → (Ty.cellsAt ts k v).length ≤ Ty.widthMax ts
  | [], _, _, _, h => by simp [Ty.hasAt] at h
  | t :: ts, 0, v, f, h => by
    simp only [Ty.allFlat, Bool.and_eq_true, Ty.hasAt] at f h
    simp [Ty.cellsAt, Ty.widthMax, Ty.cells_length f.1 h]; omega
  | t :: ts, k + 1, v, f, h => by
    simp only [Ty.allFlat, Bool.and_eq_true, Ty.hasAt] at f h
    have := Ty.cellsAt_length f.2 h
    simp [Ty.cellsAt, Ty.widthMax]; omega
end

theorem IntTy.bounds {t : IntTy} {z : Int} (h : t.has z = true) :
    -(2 ^ 127) ≤ z ∧ z < 2 ^ 128 := by
  rw [IntTy.has_iff] at h
  obtain ⟨s, w⟩ := t
  cases s <;> cases w <;> simp [IntTy.lo, IntTy.hi, Width.bits] at h <;> omega

/-- Two integers of one type have different residues. -/
theorem Felt.ofInt_inj {t : IntTy} {x y : Int} (hx : t.has x = true) (hy : t.has y = true)
    (e : Felt.ofInt x = Felt.ofInt y) : x = y := by
  have a := IntTy.bounds hx
  have b := IntTy.bounds hy
  have e := congrArg Fin.val e
  simp only [Felt.val_ofInt, PRIME_eq] at e
  omega

theorem variantTag_inj {n k l : Nat} (small : n < 2 ^ 64) (hk : k < n) (hl : l < n)
    (e : Felt.ofNat' (variantTag n k) = Felt.ofNat' (variantTag n l)) : k = l := by
  have low : ∀ {j}, j < n → variantTag n j < PRIME := by
    intro j hj
    have : variantTag n j < 2 ^ 65 := by unfold variantTag; split <;> omega
    exact Nat.lt_trans this (by rw [PRIME_eq]; decide)
  have e := congrArg Fin.val e
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (low hk), Nat.mod_eq_of_lt (low hl)] at e
  unfold variantTag at e
  split at e <;> omega

mutual
/-- **Two values of one type with the same cells are equal.** -/
theorem Ty.cells_inj : ∀ {t : Ty} {v w : Val}, t.flat = true → t.has v = true →
    t.has w = true → t.cells v = t.cells w → v = w
  | .felt, v, w, _, hv, hw, e => by
    obtain ⟨x, rfl⟩ := Ty.has_felt hv
    obtain ⟨y, rfl⟩ := Ty.has_felt hw
    simpa [Ty.cells] using e
  | .int t, v, w, _, hv, hw, e => by
    obtain ⟨x, rfl, hx⟩ := Ty.has_int hv
    obtain ⟨y, rfl, hy⟩ := Ty.has_int hw
    rw [Felt.ofInt_inj hx hy (by simpa [Ty.cells] using e)]
  | .nonzero t, v, w, f, hv, hw, e => by
    simp only [Ty.has, Bool.and_eq_true] at hv hw
    exact Ty.cells_inj (by simpa only [Ty.flat] using f) hv.1 hw.1 (by simpa only [Ty.cells] using e)
  | .tup ts, v, w, f, hv, hw, e => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at hv
    cases w <;> simp only [Ty.has, Bool.false_eq_true] at hw
    rw [Ty.cellsAll_inj (by simpa [Ty.flat] using f) hv hw (by simpa [Ty.cells] using e)]
  | .enm ts, v, w, f, hv, hw, e => by
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at hv
    cases w <;> simp only [Ty.has, Bool.false_eq_true] at hw
    case enm.enm k x l y =>
    simp only [Ty.flat, Bool.and_eq_true, decide_eq_true_eq] at f
    simp only [Ty.cells, List.cons.injEq] at e
    have low : ∀ {k v}, Ty.hasAt ts k v = true → k < ts.length := fun h => by
      obtain ⟨_, at', _⟩ := Ty.hasAt_iff.mp h
      exact (List.getElem?_eq_some_iff.mp at').1
    obtain rfl := variantTag_inj f.1 (low hv) (low hw) e.1
    rw [Ty.cellsAt_inj f.2 hv hw (List.append_inj_right' e.2 (Ty.cellsAt_same f.2 hv hw))]
  | .arr _, _, _, f, _, _, _ => by simp [Ty.flat] at f
/-- `Ty.cells_inj` for tuples. -/
theorem Ty.cellsAll_inj : ∀ {ts : List Ty} {vs ws : List Val}, Ty.allFlat ts = true →
    Ty.hasAll ts vs = true → Ty.hasAll ts ws = true →
      Ty.cellsAll ts vs = Ty.cellsAll ts ws → vs = ws
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ | [], _, _ :: _, _, _, h, _
  | _ :: _, [], _, _, h, _, _ | _ :: _, _, [], _, _, h, _ => by simp [Ty.hasAll] at h
  | t :: ts, v :: vs, w :: ws, f, hv, hw, e => by
    simp only [Ty.allFlat, Ty.hasAll, Bool.and_eq_true] at f hv hw
    simp only [Ty.cellsAll] at e
    have same := (Ty.cells_length f.1 hv.1).trans (Ty.cells_length f.1 hw.1).symm
    obtain ⟨a, b⟩ := List.append_inj e same
    rw [Ty.cells_inj f.1 hv.1 hw.1 a, Ty.cellsAll_inj f.2 hv.2 hw.2 b]
/-- `Ty.cells_inj` for payloads. -/
theorem Ty.cellsAt_inj : ∀ {ts : List Ty} {k : Nat} {v w : Val}, Ty.allFlat ts = true →
    Ty.hasAt ts k v = true → Ty.hasAt ts k w = true →
      Ty.cellsAt ts k v = Ty.cellsAt ts k w → v = w
  | [], _, _, _, _, h, _, _ => by simp [Ty.hasAt] at h
  | t :: ts, 0, v, w, f, hv, hw, e => by
    simp only [Ty.allFlat, Bool.and_eq_true] at f
    exact Ty.cells_inj f.1 (by simpa [Ty.hasAt] using hv) (by simpa [Ty.hasAt] using hw)
      (by simpa [Ty.cellsAt] using e)
  | t :: ts, k + 1, v, w, f, hv, hw, e => by
    simp only [Ty.allFlat, Bool.and_eq_true] at f
    exact Ty.cellsAt_inj f.2 (by simpa [Ty.hasAt] using hv) (by simpa [Ty.hasAt] using hw)
      (by simpa [Ty.cellsAt] using e)
/-- Payloads of one variant have the same number of cells. -/
theorem Ty.cellsAt_same : ∀ {ts : List Ty} {k : Nat} {v w : Val}, Ty.allFlat ts = true →
    Ty.hasAt ts k v = true → Ty.hasAt ts k w = true →
      (Ty.cellsAt ts k v).length = (Ty.cellsAt ts k w).length
  | [], _, _, _, _, h, _ => by simp [Ty.hasAt] at h
  | t :: ts, 0, v, w, f, hv, hw => by
    simp only [Ty.allFlat, Bool.and_eq_true, Ty.hasAt] at f hv hw
    simp [Ty.cellsAt, Ty.cells_length f.1 hv, Ty.cells_length f.1 hw]
  | t :: ts, k + 1, v, w, f, hv, hw => by
    simp only [Ty.allFlat, Bool.and_eq_true, Ty.hasAt] at f hv hw
    simpa [Ty.cellsAt] using Ty.cellsAt_same f.2 hv hw
end

/-! ## Endings -/

/-- The panic data of a failed automatic withdrawal. -/
def gasMessage : List Felt := [short "Out of gas"]

/-- An ending of a function, in a type `E` that keeps lists of cells. The final `ref` values come
before the result, as in the Sierra signature. -/
def Ending.fold {E : Type} (d : Decl) (returned panicked : List Felt → E) (refused diverged : E) :
    Ending → E
  | .returned v rs => returned (Ty.cellsAll d.refs rs ++ d.out.cells v)
  | .panicked data => panicked data
  | .outOfGas => panicked gasMessage
  | .refused => refused
  | .diverged => diverged

/-- The cases of `E` are different and keep their data. -/
structure Apart {E : Type} (returned panicked : List Felt → E) (refused diverged : E) : Prop where
  /-- Returned cells are kept. -/
  returned_inj : ∀ {a b}, returned a = returned b → a = b
  /-- Panic data is kept. -/
  panicked_inj : ∀ {a b}, panicked a = panicked b → a = b
  /-- A return is not a panic. -/
  returned_panicked : ∀ {a b}, returned a ≠ panicked b
  /-- A return is not a refusal. -/
  returned_refused : ∀ {a}, returned a ≠ refused
  /-- A return is not divergence. -/
  returned_diverged : ∀ {a}, returned a ≠ diverged
  /-- A panic is not a refusal. -/
  panicked_refused : ∀ {a}, panicked a ≠ refused
  /-- A panic is not divergence. -/
  panicked_diverged : ∀ {a}, panicked a ≠ diverged
  /-- A refusal is not divergence. -/
  refused_diverged : refused ≠ diverged

/-- The values in an ending have the types that the function declares. `Behaves.typed` gives this
for every run. -/
def Ending.Typed (d : Decl) : Ending → Prop
  | .returned v rs => d.out.has v = true ∧ Ty.hasAll d.refs rs = true
  | _ => True

/-- The cause of a panic with the gas message is not visible to a runner. -/
def Ending.erase : Ending → Ending
  | .outOfGas => .panicked gasMessage
  | e => e

/-- **The cells of an ending determine it**, except that a failed withdrawal looks like a panic
with the same data. -/
theorem Ending.fold_injective {E : Type} {d : Decl} {returned panicked : List Felt → E}
    {refused diverged : E} (apart : Apart returned panicked refused diverged)
    (out : d.out.flat = true) (refs : Ty.allFlat d.refs = true) {a b : Ending}
    (ha : a.Typed d) (hb : b.Typed d)
    (e : a.fold d returned panicked refused diverged =
      b.fold d returned panicked refused diverged) :
    a.erase = b.erase := by
  have ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := apart
  cases a <;> cases b <;> simp only [Ending.fold] at e <;> simp only [Ending.erase]
  case returned.returned v rs w ss =>
    have same := (Ty.cellsAll_length refs ha.2).trans (Ty.cellsAll_length refs hb.2).symm
    obtain ⟨x, y⟩ := List.append_inj (a1 e) same
    rw [Ty.cells_inj out ha.1 hb.1 y, Ty.cellsAll_inj refs ha.2 hb.2 x]
  case panicked.panicked => rw [a2 e]
  case panicked.outOfGas => rw [a2 e]
  case outOfGas.panicked => rw [a2 e]
  all_goals first
    | exact absurd e a3 | exact absurd e.symm a3 | exact absurd e a4 | exact absurd e.symm a4
    | exact absurd e a5 | exact absurd e.symm a5 | exact absurd e a6 | exact absurd e.symm a6
    | exact absurd e a7 | exact absurd e.symm a7 | exact absurd e a8 | exact absurd e.symm a8

/-! ## Controls -/

/-- Such a type exists. -/
example : Apart (E := List Felt ⊕ List Felt ⊕ Bool) .inl (.inr ∘ .inl) (.inr (.inr true))
    (.inr (.inr false)) := by constructor <;> intros <;> simp_all

/-- A payload stands behind its padding, and a third variant changes the tags. -/
example : (Ty.enm [.felt, .tup [.felt, .felt]]).cells (.enm 0 (.felt 9)) = [0, 0, 9] ∧
    (Ty.enm [.felt, .unit, .unit]).cells (.enm 0 (.felt 9)) = [5, 9] ∧
    (Ty.enm [.felt, .unit, .unit]).cells (.enm 2 .unit) = [1, 0] := by decide +kernel

/-- The type is needed to read cells: `false` and `0` look alike. An array is not covered. -/
example : Ty.bool.cells (.bool false) = Ty.felt.cells (.felt 0) ∧ (Ty.arr .felt).flat = false := by
  decide +kernel

end HairyCairoSpec.Cairo
