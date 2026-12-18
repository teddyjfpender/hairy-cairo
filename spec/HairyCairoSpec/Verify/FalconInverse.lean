import HairyCairoSpec.Verify.FalconTransform

/-! # Field arithmetic in the public Falcon-512 inverse

The inverse engine computes on Cairo felts between reduction passes.
We compare those field operations with the bounded natural-number model,
including the pre-scaled multiplier, the positive offset in the odd output
and the conversion to u128 before division. The tree includes the last
adjacent-pair split and the final reduction.

The comparison assumes the reference root order and coefficient wiring.
It leaves extraction of those operations from the release, and agreement
of compiled instructions with the source, as separate obligations.
-/

namespace HairyCairoSpec.Verify.Falcon.RadixTwo.Cairo

private theorem embed_add (a b : Nat) :
    Felt.ofNat' a + Felt.ofNat' b = Felt.ofNat' (a+b) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.add_mod]

private theorem embed_mul (a b : Nat) :
    Felt.ofNat' a * Felt.ofNat' b = Felt.ofNat' (a*b) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', ← Nat.mul_mod]

private theorem add_sub (a b : Felt) : a + b - b = a := by
  have hb := b.isLt
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add, Nat.add_mod_mod,
      show PRIME - b.val + (a.val + b.val) = a.val + PRIME by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem embed_sub {a b : Nat} (h : b ≤ a) :
    Felt.ofNat' a - Felt.ofNat' b = Felt.ofNat' (a-b) := by
  calc
    _ = Felt.ofNat' (a-b) + Felt.ofNat' b - Felt.ofNat' b := by
      rw [embed_add, Nat.sub_add_cancel h]
    _ = _ := add_sub _ _

/-- The even and odd expressions in one instance of `split_level`.
The same formulas are used at the last, size-two split. -/
def butterfly (d bound j : Nat) (x : Nat × Nat) : Felt × Felt :=
  let t := Felt.ofNat' (scaled d j).val
  let off := Felt.ofNat' bound * Felt.ofNat' q
  let a := Felt.ofNat' x.1
  let b := Felt.ofNat' x.2
  (Felt.ofNat' half.val * (a + b), t * a + off - t * b)

/-- For any valid bound, the offset covers the subtraction. Therefore
the two outputs represent the same integers modulo the Cairo prime. -/
theorem butterfly_eq (d bound j a b : Nat) (ha : a < bound) (hb : b < bound) :
    butterfly d bound j (a,b) =
      (Felt.ofNat' (rawSplit d bound j (a,b)).1, Felt.ofNat' (rawSplit d bound j (a,b)).2) := by
  have h := (rawSplit_bounds d bound j a b ha hb).2.2
  simp only [butterfly, rawSplit, embed_mul, embed_add, Nat.mul_comm half.val (a+b),
             Nat.mul_comm (scaled d j).val a, Nat.mul_comm (scaled d j).val b, embed_sub h]

/-- Integer representatives of the two output felts, kept between levels. -/
def words (d bound j : Nat) (x : Nat × Nat) : Nat × Nat :=
  let y := butterfly d bound j x
  (y.1.val, y.2.val)

/-- Under the actual bit guard, neither field output wraps. Both satisfy
the exclusive bound passed to the next level. -/
theorem words_spec {bits : Nat} (d bound j a b : Nat) (ha : a < bound) (hb : b < bound)
    (small : bound ≤ 2^bits) (guard : bits + 15 ≤ 126) :
    words d bound j (a,b) = rawSplit d bound j (a,b) ∧
    (words d bound j (a,b)).1 < bound * 24578 ∧
    (words d bound j (a,b)).2 < bound * 24578 := by
  obtain ⟨even, odd, _⟩ := rawSplit_bounds d bound j a b ha hb
  have l : (rawSplit d bound j (a,b)).1 < bound * 24578 := even
  have r : (rawSplit d bound j (a,b)).2 < bound * 24578 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) odd
  obtain ⟨next, limit, _, field, _⟩ := growth small guard
  have noWrap := Nat.lt_of_le_of_lt (Nat.le_trans next limit) field
  have h : words d bound j (a,b) = rawSplit d bound j (a,b) := by
    simp only [words, butterfly_eq d bound j a b ha hb, Felt.val_ofNat',
               Nat.mod_eq_of_lt (Nat.lt_trans l noWrap),
               Nat.mod_eq_of_lt (Nat.lt_trans r noWrap)]
  rw [h]
  exact ⟨rfl, l, r⟩

/-- Reduction of the representative at a pass boundary. -/
def reduceWord (x : Nat) : Coeff := reduce (Felt.ofNat' x).val

/-- The checked conversion to u128 succeeds before the division, including
at the leaves. The remainder is the intended natural-number residue. -/
theorem reduceWord_spec {bound bits x : Nat} (small : bound ≤ 2^bits)
    (safe : bits ≤ 126) (hx : x < bound) :
    (Felt.ofNat' x).val < 2^128 ∧ reduceWord x = reduce x := by
  have h := Nat.lt_of_lt_of_le hx
    (Nat.le_trans small (Nat.pow_le_pow_right (by decide : 0 < 2) safe))
  unfold reduceWord
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2^126 < PRIME))]
  exact ⟨Nat.lt_trans h (by decide), rfl⟩

/-- The field-valued split tree, including the release reduction guard. -/
def fieldDown : (d : Nat) → Nat → Nat → Vec d Nat → Vec d Coeff
  | 0, _, _, v => fun i => reduceWord (v i)
  | d+1, bits, bound, v =>
    if bits + 15 > 126 then
      columns (fieldDown d 29 (q * 24578)) (layer (words d q) (fun i => (reduceWord (v i)).val))
    else
      columns (fieldDown d (bits+15) (bound * 24578)) (layer (words d bound) v)

private theorem field_step {d bits bound : Nat}
    (small : bound ≤ 2^bits) (guard : bits + 15 ≤ 126)
    (ih : ∀ x : Vec d Nat, (∀ i, x i < bound * 24578) →
      fieldDown d (bits+15) (bound * 24578) x = lazyDown d (bits+15) (bound * 24578) x)
    (v : Vec (d+1) Nat) (hv : ∀ i, v i < bound) :
    columns (fieldDown d (bits+15) (bound * 24578)) (layer (words d bound) v) =
      columns (lazyDown d (bits+15) (bound * 24578)) (layer (rawSplit d bound) v) := by
  let y := layer (words d bound) v
  let z := layer (rawSplit d bound) v
  have each (j : Fin (2^d)) :
      pairs y j = pairs z j ∧
      (pairs y j).1 < bound * 24578 ∧ (pairs y j).2 < bound * 24578 := by
    simp only [y, z, layer, pairs_interleave]
    exact words_spec d bound j.val _ _ (hv (evenIndex j)) (hv (oddIndex j)) small guard
  have eq : y = z := by
    calc
      y = interleave (pairs y) := (interleave_pairs _).symm
      _ = interleave (pairs z) := congrArg interleave (funext fun j => (each j).1)
      _ = z := interleave_pairs _
  change columns _ y = columns _ z
  rw [← eq]
  unfold columns
  rw [ih (fun j => (pairs y j).1) (fun j => (each j).2.1),
      ih (fun j => (pairs y j).2) (fun j => (each j).2.2)]

/-- The two implementations agree on bounded inputs for every depth, with
the same initial bound, the same reset decisions and the same final residues. -/
theorem field_eq (d : Nat) :
    ∀ bits bound, bound ≤ 2^bits → bits ≤ 126 →
    ∀ v : Vec d Nat, (∀ i, v i < bound) →
      fieldDown d bits bound v = lazyDown d bits bound v := by
  induction d with
  | zero =>
    intro bits bound small safe v hv
    funext i
    exact (reduceWord_spec small safe (hv i)).2
  | succ d ih =>
    intro bits bound small safe v hv
    rw [fieldDown, lazyDown]
    split
    · have same : (fun i => (reduceWord (v i)).val) = (fun i => v i % q) :=
        funext fun i => congrArg Fin.val (reduceWord_spec small safe (hv i)).2
      rw [same]
      exact field_step (d := d) (bits := 14) (bound := q) (by decide) (by decide)
        (ih 29 (q * 24578) (by decide) (by decide)) (fun i => v i % q)
        (fun i => Nat.mod_lt _ (by decide : 0 < q))
    · rename_i keep
      have guard : bits + 15 ≤ 126 := Nat.le_of_not_gt keep
      exact field_step small guard (ih (bits+15) (bound * 24578) (growth small guard).1 guard) v hv

/-- Public inverse, configured for canonical coefficients. -/
def onCoefficients (a : Poly) : Poly := fieldDown 9 14 q (fun i => (a i).val)

/-- Public inverse, configured for unreduced pointwise products. -/
def onProducts (p : RawProducts) : Poly := fieldDown 9 28 151019521 (fun i => (p i).val)

/-- The reduced input configuration agrees with the delayed arithmetic model. -/
theorem coefficients_eq (a : Poly) : onCoefficients a = inverseDeferred a :=
  field_eq 9 14 q (by decide) (by decide) (fun i => (a i).val) (fun i => (a i).isLt)

/-- The product input configuration agrees with the delayed arithmetic model. -/
theorem products_eq (p : RawProducts) : onProducts p = inverseRaw p :=
  field_eq 9 28 151019521 (by decide) (by decide) (fun i => (p i).val) (fun i => (p i).isLt)

/-- Only forward coordinate agreement remains for a checked linear graph
using the public field-valued split networks. -/
theorem field_graph_laws (g : Packing.Graph) (ok : Packing.checkGraph g = true)
    (nodes : ∀ a i, (Packing.singleWord (g i) a).val % q = (forward a i).val) :
    Laws (Packing.fromGraph g ok onCoefficients onProducts) := by
  rw [funext coefficients_eq, funext products_eq]
  exact graph_laws g ok nodes

end HairyCairoSpec.Verify.Falcon.RadixTwo.Cairo
