/-! # A deferred little-endian decomposition

One modular equation permits three arbitrary residues. An unsigned split is
recovered only when every cell is in range. The model uses ordinary naturals
and an explicit modulus, with no imports from the compiler or the VM.
-/

namespace HairyCairoSpec.Math.WordWitness

/-- Coverage counts the producing equation only. -/
def version := "hc-math/word-witness/v1"

/-- Four ordered residues, least significant first. -/
structure Words (p : Nat) where
  /-- Weight one. -/
  a : Fin p
  /-- Weight 2^32. -/
  b : Fin p
  /-- Weight 2^64. -/
  c : Fin p
  /-- Weight 2^96. -/
  d : Fin p
  deriving DecidableEq, Repr

variable {p : Nat} {x : Fin p} {w : Words p}

/-- The unreduced contribution of the three higher cells. -/
def upper (b c d : Fin p) := ((d.val * 2^32 + c.val) * 2^32 + b.val) * 2^32

/-- The entire raw constraint. None of the four residues is assumed narrow. -/
def Raw (x : Fin p) (w : Words p) : Prop :=
  x.val = (upper w.b w.c w.d + w.a.val) % p

instance (x : Fin p) (w : Words p) : Decidable (Raw x w) := by unfold Raw; infer_instance

/-- Free choice of the three high cells determines the low cell. -/
def generate (x b c d : Fin p) : Words p :=
  ⟨⟨(p - upper b c d % p + x.val) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩, b, c, d⟩

private theorem reduce {z : Nat} (h : z < 2*p) :
    z % p = if z < p then z else z - p := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The parameterization is both exhaustive and injective. There is no
restriction on the high cells besides being residues. -/
theorem raw_iff (x a b c d : Fin p) : Raw x ⟨a,b,c,d⟩ ↔ a = (generate x b c d).a := by
  have less := Nat.mod_lt (upper b c d) (Nat.zero_lt_of_lt x.isLt)
  change x.val = (upper b c d + a.val) % p ↔ _
  rw [← Nat.mod_add_mod, reduce (by omega), Fin.ext_iff]
  unfold generate
  dsimp only
  rw [reduce (z := p - upper b c d % p + x.val) (by omega)]
  split <;> split <;> omega

theorem generated (x b c d : Fin p) : Raw x (generate x b c d) :=
  (raw_iff ..).mpr rfl

/-- Each of the four obligations, in original order. -/
def Narrow (w : Words p) : Prop :=
  w.a.val < 2^32 ∧ w.b.val < 2^32 ∧ w.c.val < 2^32 ∧ w.d.val < 2^32

instance (w : Words p) : Decidable (Narrow w) := by unfold Narrow; infer_instance

private def digit (large : 2^128 ≤ p) (x : Fin p) (j : Nat) : Fin p :=
  ⟨x.val / 2^(32*j) % 2^32, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by omega)⟩

/-- Independent closed formula for the unique checked result. -/
def split (large : 2^128 ≤ p) (x : Fin p) : Words p :=
  ⟨digit large x 0, digit large x 1, digit large x 2, digit large x 3⟩

theorem split_spec (large : 2^128 ≤ p) (hx : x.val < 2^128) :
    Narrow (split large x) ∧
    let z := split large x
    x.val = upper z.b z.c z.d + z.a.val := by
  simp only [Narrow, upper, split, digit]
  omega

theorem split_raw (large : 2^128 ≤ p) (hx : x.val < 2^128) : Raw x (split large x) := by
  unfold Raw
  rw [← (split_spec large hx).2, Nat.mod_eq_of_lt x.isLt]

/-- No multiple of the modulus can fit inside a checked four-word value. -/
theorem canonical_iff (large : 2^128 ≤ p) (hx : x.val < 2^128) (eq : Raw x w) :
    Narrow w ↔ w = split large x := by
  constructor
  · intro small
    have other := split_spec large hx
    have noWrap : upper w.b w.c w.d + w.a.val < p := by
      unfold Narrow at small
      unfold upper
      omega
    unfold Raw at eq
    rw [Nat.mod_eq_of_lt noWrap] at eq
    obtain ⟨a,b,c,d⟩ := w
    generalize split large x = z at other ⊢
    obtain ⟨a',b',c',d'⟩ := z
    simp only [Narrow,upper] at small eq other
    congr 1 <;> apply Fin.ext <;> omega
  · rintro rfl
    exact (split_spec large hx).1

end HairyCairoSpec.Math.WordWitness
