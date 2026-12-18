import HairyCairoSpec.Verify.FalconPacking

/-! # Reference transforms for public Falcon-512 verification

The reference in `bench/contracts/falcon_reference.py` uses bit reversal
followed by nine merge levels. Recursively selecting the even and odd
coefficients visits the leaves in that order. Each merge interleaves
its two outputs. The split network follows the same tree backwards.

The standard root convention is checked algebraically, starting from
a 1024th root and choosing the smaller square root at every node. Each
root carries a checked reciprocal. No primality assumption is required.

The release engine can enter the split network with unreduced products.
The separate natural-number calculation below follows the release's
offsets and intermediate reduction schedule. Its results are compared
with the canonical calculation for every bounded vector.

The final interface records what remains to connect a particular release
to this model. It does not check the generated code or the compiler.
-/

namespace HairyCairoSpec.Verify.Falcon.RadixTwo

local instance : NeZero q := ⟨by decide⟩

/-! ## Residue arithmetic used by the two-point transform -/

private theorem subAdd (a b : Coeff) : a - b + b = a := by
  apply Fin.ext
  have hb := b.isLt
  rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod,
      show q - b.val + a.val + b.val = a.val + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem addSub (a b : Coeff) : a + b - b = a := by
  apply Fin.ext
  have hb := b.isLt
  rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod,
      show q - b.val + (a.val + b.val) = a.val + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem addMul (a b c : Coeff) : (a + b) * c = a * c + b * c := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_add, Nat.mod_mul_mod, Nat.add_mul]
  exact Nat.add_mod _ _ _

private theorem subMul (a b c : Coeff) : (a - b) * c = a * c - b * c := by
  calc
    _ = ((a - b) * c + b * c) - b * c := (addSub _ _).symm
    _ = _ := by rw [← addMul, subAdd]

private theorem sumDiff (a b : Coeff) : (a + b) + (a - b) = a + a := by
  apply Fin.ext
  have hb := b.isLt
  rw [Fin.val_add, Fin.val_add, Fin.val_sub, Nat.mod_add_mod, Nat.add_mod_mod,
      show a.val + b.val + (q - b.val + a.val) = a.val + a.val + q by omega,
      Nat.add_mod_right, Fin.val_add a a]

private theorem diffDiff (a b : Coeff) : (a + b) - (a - b) = b + b := by
  have h : a + b = b + b + (a - b) := by
    apply Fin.ext
    have hb := b.isLt
    rw [Fin.val_add (b + b), Fin.val_add b b, Fin.val_sub, Nat.mod_add_mod, Nat.add_mod_mod,
        show b.val + b.val + (q - b.val + a.val) = a.val + b.val + q by omega,
        Nat.add_mod_right, Fin.val_add a b]
  rw [h, addSub]

/-- The release constant `I2_FELT`. -/
def half : Coeff := 6145

private theorem halveDouble (a : Coeff) : (a + a) * half = a := by
  apply Fin.ext
  rw [Fin.val_mul, Fin.val_add, Nat.mod_mul_mod, show half.val = 6145 by decide,
      show (a.val + a.val) * 6145 = a.val + a.val * q by unfold q; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

private theorem shuffle (a b c d : Coeff) : a * b * (c * d) = a * c * (b * d) := by
  rw [Fin.mul_assoc a b, ← Fin.mul_assoc b c, Fin.mul_comm b c,
      Fin.mul_assoc c b, ← Fin.mul_assoc a c]

/-! ## Public roots in evaluation order -/

/-- A root and its validated reciprocal modulo 12289. -/
structure Twiddle where
  /-- Forward multiplier. -/
  root : Coeff
  /-- Multiplicative inverse, before the division by two. -/
  reciprocal : Coeff
  /-- Certificate for both multiplication orders, by commutativity. -/
  cancel : root * reciprocal = 1

private def combine (x y : Twiddle) : Twiddle :=
  ⟨x.root * y.root, x.reciprocal * y.reciprocal, by
    rw [shuffle, x.cancel, y.cancel, Fin.one_mul]⟩

-- Repeated squaring raises the multiplier and its reciprocal together.
private def raised (w : Twiddle) : Nat → Twiddle
  | 0 => w
  | n+1 => let t := raised w n; combine t t

private theorem raised_step (w : Twiddle) (n : Nat) :
    (raised w (n+1)).root = (raised w n).root * (raised w n).root := by
  rw [raised]
  rfl

private theorem raised_product (x y : Twiddle) (n : Nat) :
    (raised (combine x y) n).root = (raised x n).root * (raised y n).root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [raised_step, ih, raised_step x, raised_step y]
    exact shuffle _ _ _ _

private theorem raised_twice (w : Twiddle) (a b : Nat) :
    (raised (raised w a) b).root = (raised w (a+b)).root := by
  induction b with
  | zero => rfl
  | succ b ih => rw [raised_step, ih, Nat.add_succ, raised_step]

private def generator : Twiddle := ⟨49, 1254, by decide⟩

private theorem sign_root : (raised generator 9).root = 12288 := by decide

private theorem full_turn : (raised generator 10).root = 1 := by
  rw [raised_step generator 9, sign_root]
  decide

private theorem complement (x : Coeff) : x * 12288 = 0 - x := by
  rw [show (12288 : Coeff) = 0 - 1 by decide, Fin.mul_comm x, subMul, Fin.zero_mul, Fin.one_mul]

-- A lift has 9-d squarings left to reach the parent. Multiplying it
-- by g^(2^d) changes that parent's sign. Multiplying by g^(2^(d+1))
-- changes the child's sign without changing its square.
private def orient (u : Twiddle) (d : Nat) : Twiddle :=
  if (raised u (8-d)).root.val ≤ 6144 then u else combine u (raised generator (d+1))

private def lifted : Nat → Nat → Twiddle
  | 0, _ => generator
  | d+1, j =>
    let parent := lifted d (j/2)
    orient (if j % 2 = 0 then parent else combine parent (raised generator d)) d

/-- At level d = 0,…,8, a block of 2^(d+1) uses positions 0 ≤ j < 2^d. -/
def twiddle (d j : Nat) : Twiddle := raised (lifted (d+1) j) (8-d)

/-- Initial value −1 and the successive parent rows of the public root table. -/
def previous : Nat → Nat → Coeff
  | 0, _ => 12288
  | d+1, j => (twiddle d j).root

private theorem oriented_square (u : Twiddle) (d : Nat) (hd : d < 9) :
    (raised (orient u d) (9-d)).root = (raised u (9-d)).root := by
  unfold orient
  split
  · rfl
  · rw [raised_product, raised_twice, show d + 1 + (9-d) = 10 by omega,
        full_turn, Fin.mul_one]

/-- Squaring each root recovers the prescribed parent with alternating sign. -/
theorem twiddle_square (d j : Nat) (hd : d < 9) :
    (twiddle d j).root * (twiddle d j).root =
      if j % 2 = 0 then previous d (j/2) else 0 - previous d (j/2) := by
  have parent : (raised (lifted d (j/2)) (9-d)).root = previous d (j/2) := by
    cases d with
    | zero => exact sign_root
    | succ d =>
      rw [show 9 - (d+1) = 8-d by omega]
      rfl
  unfold twiddle
  rw [← raised_step, show 8-d+1 = 9-d by omega, lifted, oriented_square _ d hd]
  by_cases even : j % 2 = 0
  · simp only [ite_eq_left even, parent]
  · simp only [ite_eq_right even, raised_product, raised_twice, show d + (9-d) = 9 by omega,
               sign_root, parent, complement]

private theorem oriented_small (u : Twiddle) (d : Nat) (hd : d < 9) :
    (raised (orient u d) (8-d)).root.val ≤ 6144 := by
  unfold orient
  split
  · assumption
  · rename_i large
    have below : q - (raised u (8-d)).root.val < q := by omega
    rw [raised_product, raised_twice, show d + 1 + (8-d) = 9 by omega, sign_root,
        complement, Fin.val_sub, show (0 : Coeff).val = 0 by decide, Nat.add_zero,
        Nat.mod_eq_of_lt below]
    unfold q at *
    omega

/-- Every chosen multiplier is the smaller positive representative. -/
theorem twiddle_small (d j : Nat) (hd : d < 9) :
    0 < (twiddle d j).root.val ∧ (twiddle d j).root.val ≤ 6144 := by
  constructor
  · apply Nat.pos_of_ne_zero
    intro hz
    have h := congrArg Fin.val (twiddle d j).cancel
    rw [Fin.val_mul, hz, Nat.zero_mul, Nat.zero_mod] at h
    exact (by decide : (0 : Nat) ≠ (1 : Coeff).val) h
  · unfold twiddle
    rw [lifted]
    exact oriented_small _ _ hd

/-! ## The two butterflies -/

/-- Odd output multiplier in the prescaled split table. -/
def scaled (d j : Nat) : Coeff := half * (twiddle d j).reciprocal

/-- Interleaved output of one forward butterfly. -/
def mergePair (d j : Nat) (x : Coeff × Coeff) : Coeff × Coeff :=
  (x.1 + x.2 * (twiddle d j).root, x.1 - x.2 * (twiddle d j).root)

/-- Even and odd coefficients recovered by one split butterfly. -/
def splitPair (d j : Nat) (x : Coeff × Coeff) : Coeff × Coeff :=
  ((x.1 + x.2) * half, (x.1 - x.2) * scaled d j)

/-- A split undoes the merge at the same table position. -/
theorem split_merge (d j : Nat) (x : Coeff × Coeff) :
    splitPair d j (mergePair d j x) = x := by
  simp only [splitPair, mergePair, scaled, sumDiff, diffDiff]
  rw [← Fin.mul_assoc _ half, halveDouble, halveDouble,
      Fin.mul_assoc, (twiddle d j).cancel, Fin.mul_one]

/-- A merge undoes a split, including the reciprocal scaling on the odd side. -/
theorem merge_split (d j : Nat) (x : Coeff × Coeff) :
    mergePair d j (splitPair d j x) = x := by
  have cancel (z : Coeff) : z * scaled d j * (twiddle d j).root = z * half := by
    unfold scaled
    rw [Fin.mul_assoc z, Fin.mul_assoc half, Fin.mul_comm (twiddle d j).reciprocal,
        (twiddle d j).cancel, Fin.mul_one]
  simp only [mergePair, splitPair, cancel, ← addMul, ← subMul, sumDiff, diffDiff, halveDouble]

/-! ## Recursion on the public layout

The stride-two view uses each input exactly once. Recursing down its
two columns consumes index bits least significant first. Thus the
permutation is built into the input side of the merge tree and the
output side of the split tree. The pair view itself has both inverses.
-/

/-- One block of 2^d entries. -/
abbrev Vec (d : Nat) (α : Type) := Fin (2^d) → α

/-- Even position of adjacent pair j. -/
def evenIndex {d : Nat} (j : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2 * j.val, by rw [Nat.pow_succ]; have := j.isLt; omega⟩

/-- Odd position of adjacent pair j. -/
def oddIndex {d : Nat} (j : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2 * j.val + 1, by rw [Nat.pow_succ]; have := j.isLt; omega⟩

/-- Index of the adjacent pair containing a position. -/
def parentIndex {d : Nat} (i : Fin (2^(d+1))) : Fin (2^d) :=
  ⟨i.val/2, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    rw [← Nat.pow_succ]
    exact i.isLt⟩

/-- View a block as a sequence of adjacent pairs. -/
def pairs {d : Nat} {α : Type} (x : Vec (d+1) α) (j : Fin (2^d)) : α × α :=
  (x (evenIndex j), x (oddIndex j))

/-- Write a block from adjacent pairs. -/
def interleave {d : Nat} {α : Type} (v : Vec d (α × α)) : Vec (d+1) α :=
  fun i => if i.val % 2 = 0 then (v (parentIndex i)).1 else (v (parentIndex i)).2

/-- Reading back recovers every pair. -/
theorem pairs_interleave {d : Nat} {α : Type} (v : Vec d (α × α)) :
    pairs (interleave v) = v := by
  funext j
  have l : (evenIndex j).val % 2 = 0 := Nat.mul_mod_right _ _
  have r : (oddIndex j).val % 2 ≠ 0 := by change (2 * j.val + 1) % 2 ≠ 0; omega
  have il : parentIndex (evenIndex j) = j := by
    apply Fin.ext
    change (2 * j.val) / 2 = j.val
    omega
  have ir : parentIndex (oddIndex j) = j := by
    apply Fin.ext
    change (2 * j.val + 1) / 2 = j.val
    omega
  simp only [pairs, interleave, ite_eq_left l, ite_eq_right r, il, ir]

/-- Reassembly recovers every block. -/
theorem interleave_pairs {d : Nat} {α : Type} (x : Vec (d+1) α) :
    interleave (pairs x) = x := by
  funext i
  unfold interleave
  split
  · apply congrArg x
    apply Fin.ext
    change 2 * (i.val / 2) = i.val
    omega
  · apply congrArg x
    apply Fin.ext
    change 2 * (i.val / 2) + 1 = i.val
    omega

/-- Apply the same subnetwork separately to the even and odd subsequences. -/
def columns {d : Nat} {α β : Type} (f : Vec d α → Vec d β) (x : Vec (d+1) α) :
    Vec (d+1) β :=
  interleave fun j => (f (fun i => (pairs x i).1) j, f (fun i => (pairs x i).2) j)

private theorem columns_cancel {d : Nat} {α : Type} (f g : Vec d α → Vec d α)
    (h : ∀ x, g (f x) = x) (x : Vec (d+1) α) :
    columns g (columns f x) = x := by
  simp only [columns, pairs_interleave, h]
  exact interleave_pairs x

/-- Apply a butterfly to each pair indexed within the current block. -/
def layer {d : Nat} {α β : Type} (f : Nat → α × α → β × β) (x : Vec (d+1) α) :
    Vec (d+1) β :=
  interleave fun j => f j.val (pairs x j)

private theorem layer_cancel {d : Nat} {α : Type} (f g : Nat → α × α → α × α)
    (h : ∀ j x, g j (f j x) = x) (x : Vec (d+1) α) :
    layer g (layer f x) = x := by
  simp only [layer, pairs_interleave, h]
  exact interleave_pairs x

/-- Recursively merge the even and odd coefficient polynomials. -/
def up : (d : Nat) → Vec d Coeff → Vec d Coeff
  | 0, x => x
  | d+1, x => layer (mergePair d) (columns (up d) x)

private def down : (d : Nat) → Vec d Coeff → Vec d Coeff
  | 0, x => x
  | d+1, x => columns (down d) (layer (splitPair d) x)

private theorem down_up (d : Nat) : ∀ x, down d (up d x) = x := by
  induction d with
  | zero => intro x; rfl
  | succ d ih =>
    intro x
    rw [up, down, layer_cancel (mergePair d) (splitPair d) (split_merge d)]
    exact columns_cancel (up d) (down d) ih x

private theorem up_down (d : Nat) : ∀ x, up d (down d x) = x := by
  induction d with
  | zero => intro x; rfl
  | succ d ih =>
    intro x
    rw [down, up, columns_cancel (down d) (up d) ih]
    exact layer_cancel (splitPair d) (mergePair d) (merge_split d) x

/-- The nine-level, 512-coefficient forward transform. -/
def forward : Poly → Poly := up 9

/-- The corresponding canonical inverse, in natural coefficient order. -/
def inverse : Poly → Poly := down 9

/-- Both round trips apply to all 512 canonical coefficients. -/
theorem inverse_forward (p : Poly) : inverse (forward p) = p := down_up 9 p

/-- Recovery of every transform-domain vector. -/
theorem forward_inverse (p : Poly) : forward (inverse p) = p := up_down 9 p

/-! ## Deferred reduction of the direct verifier's product words

`engine.cairo` uses the nonnegative expression `t*a + bound*q - t*b`.
We model it with natural subtraction, prove the subtraction is exact,
and bound the pre-subtraction sum as well as the two outputs.
-/

/-- Reduction fixes an already canonical coefficient. -/
theorem reduce_val (a : Coeff) : reduce a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

/-- Natural addition commutes with reduction. -/
theorem reduce_add (a b : Nat) : reduce (a+b) = reduce a + reduce b :=
  Fin.ext (Nat.add_mod a b q)

/-- Natural multiplication commutes with reduction. -/
theorem reduce_mul (a b : Nat) : reduce (a*b) = reduce a * reduce b :=
  Fin.ext (Nat.mul_mod a b q)

/-- A nonnegative natural subtraction commutes with reduction. -/
theorem reduce_sub {a b : Nat} (h : b ≤ a) : reduce (a-b) = reduce a - reduce b := by
  calc
    _ = reduce (a-b) + reduce b - reduce b := (addSub _ _).symm
    _ = _ := by rw [← reduce_add, Nat.sub_add_cancel h]

/-- Split without first reducing either input. The offset is a multiple of q. -/
def rawSplit (d bound j : Nat) (x : Nat × Nat) : Nat × Nat :=
  ((x.1 + x.2) * half.val,
    x.1 * (scaled d j).val + bound * q - x.2 * (scaled d j).val)

/-- Release bounds on the even side and both operands of the odd subtraction. -/
theorem rawSplit_bounds (d bound j a b : Nat) (ha : a < bound) (hb : b < bound) :
    (a+b) * half.val < bound * 24578 ∧
    a * (scaled d j).val + bound * q < bound * 24578 ∧
    b * (scaled d j).val ≤ a * (scaled d j).val + bound * q := by
  have grow : bound * 24578 = bound * q + bound * q := by unfold q; omega
  rw [Nat.add_mul, grow]
  exact ⟨Nat.add_lt_add (Nat.mul_lt_mul_of_lt_of_lt ha half.isLt)
      (Nat.mul_lt_mul_of_lt_of_lt hb half.isLt),
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_lt_of_lt ha (scaled d j).isLt) _,
    Nat.le_trans (Nat.le_of_lt (Nat.mul_lt_mul_of_lt_of_lt hb (scaled d j).isLt))
      (Nat.le_add_left _ _)⟩

/-- Every permitted 15-bit growth step fits the engine's u128 conversions
and Cairo field. Resetting to reduced inputs restores a 14-bit bound. -/
theorem growth {bits bound : Nat} (small : bound ≤ 2^bits) (step : bits + 15 ≤ 126) :
    bound * 24578 ≤ 2^(bits+15) ∧ 2^(bits+15) ≤ 2^126 ∧
    2^126 < (2:Nat)^128 ∧ 2^126 < PRIME ∧ q ≤ 2^14 := by
  refine ⟨?_, Nat.pow_le_pow_right (by decide : 0 < 2) step, by decide, by decide, by decide⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul small (by decide)

private theorem rawSplit_spec (d bound j a b : Nat) (ha : a < bound) (hb : b < bound) :
    (rawSplit d bound j (a, b)).1 < bound * 24578 ∧
    (rawSplit d bound j (a, b)).2 < bound * 24578 ∧
    (reduce (rawSplit d bound j (a, b)).1, reduce (rawSplit d bound j (a, b)).2) =
      splitPair d j (reduce a, reduce b) := by
  obtain ⟨left, right, exactSub⟩ := rawSplit_bounds d bound j a b ha hb
  refine ⟨left, Nat.lt_of_le_of_lt (Nat.sub_le _ _) right, ?_⟩
  have zero : reduce q = 0 := by decide
  simp only [rawSplit, splitPair, reduce_sub exactSub, reduce_add, reduce_mul,
             reduce_val, zero, Fin.mul_zero, Fin.add_zero, subMul]

/-- The same bit-count decision and reset apply to every block at a
given depth. Thus reducing on entry to each subtree models the global
reduction pass. The leaf equation is the final conversion modulo q. -/
def lazyDown : (d : Nat) → Nat → Nat → Vec d Nat → Vec d Coeff
  | 0, _, _, v => fun i => reduce (v i)
  | d+1, bits, bound, v =>
    if bits + 15 > 126 then
      columns (lazyDown d 29 (q * 24578)) (layer (rawSplit d q) (fun i => v i % q))
    else
      columns (lazyDown d (bits+15) (bound * 24578)) (layer (rawSplit d bound) v)

private theorem lazy_step {d bound : Nat} (f : Vec d Nat → Vec d Coeff)
    (ih : ∀ x, (∀ j, x j < bound * 24578) → f x = down d (fun i => reduce (x i)))
    (v : Vec (d+1) Nat) (small : ∀ i, v i < bound) :
    columns f (layer (rawSplit d bound) v) =
      columns (down d) (layer (splitPair d) (fun i => reduce (v i))) := by
  let y := layer (rawSplit d bound) v
  let z : Vec (d+1) Coeff := layer (splitPair d) (fun i => reduce (v i))
  have atPair (j : Fin (2^d)) :
      (pairs y j).1 < bound * 24578 ∧ (pairs y j).2 < bound * 24578 ∧
      (reduce (pairs y j).1, reduce (pairs y j).2) = pairs z j := by
    simp only [y, z, layer, pairs_interleave]
    exact rawSplit_spec d bound j.val _ _ (small (evenIndex j)) (small (oddIndex j))
  have left : f (fun j => (pairs y j).1) = down d (fun j => (pairs z j).1) := by
    rw [ih (fun j => (pairs y j).1) (fun j => (atPair j).1)]
    exact congrArg (down d) (funext fun i => congrArg Prod.fst (atPair i).2.2)
  have right : f (fun j => (pairs y j).2) = down d (fun j => (pairs z j).2) := by
    rw [ih (fun j => (pairs y j).2) (fun j => (atPair j).2.1)]
    exact congrArg (down d) (funext fun i => congrArg Prod.snd (atPair i).2.2)
  change columns f y = columns (down d) z
  unfold columns
  rw [left, right]

private theorem lazy_correct (d : Nat) :
    ∀ bits bound (v : Vec d Nat), (∀ i, v i < bound) →
      lazyDown d bits bound v = down d (fun i => reduce (v i)) := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro bits bound v small
    rw [lazyDown, down]
    split
    · have h := lazy_step (d := d) (bound := q) _ (ih 29 (q * 24578))
        (fun i => v i % q) (fun i => Nat.mod_lt _ (by decide : 0 < q))
      have same : (fun i => reduce (v i % q)) = (fun i => reduce (v i)) := by
        funext i
        exact Fin.ext (Nat.mod_mod _ _)
      rw [same] at h
      exact h
    · exact lazy_step _ (ih (bits+15) (bound * 24578)) v small

/-- Inverse network with the release's 14-bit input configuration. -/
def inverseDeferred (p : Poly) : Poly := lazyDown 9 14 q (fun i => (p i).val)

/-- Inverse network starting with all 28 bits of each input product. -/
def inverseRaw (p : RawProducts) : Poly :=
  lazyDown 9 28 151019521 (fun i => (p i).val)

/-- Delayed reduction on ordinary inputs agrees with the canonical split tree. -/
theorem inverse_deferred (p : Poly) : inverseDeferred p = inverse p := by
  unfold inverseDeferred inverse
  rw [lazy_correct 9 14 q _ (fun i => (p i).isLt)]
  exact congrArg (down 9) (funext fun i => reduce_val (p i))

/-- The product path recovers exactly what the canonical inverse would
compute after a separate initial reduction of every product. -/
theorem inverse_raw (p : RawProducts) : inverseRaw p = inverse (residues p) :=
  lazy_correct 9 28 151019521 (fun i => (p i).val) (fun i => (p i).isLt)

/-! ## Instantiation and the release comparison boundary -/

/-- The reference operations with an arbitrary two-channel implementation. -/
def network (pack : Poly → Poly → Fin 512 → Packed) : Transform where
  forward := forward
  inverse := inverse
  inverseRaw := inverseRaw
  pair := pack

/-- All three inverse obligations hold independently of channel packing. -/
theorem inverseLaws (pack : Poly → Poly → Fin 512 → Packed) :
    Packing.InverseLaws (network pack) where
  inverse_forward := inverse_forward
  forward_inverse := forward_inverse
  inverse_raw := inverse_raw

/-- Pack the two reduced reference channels directly. The release uses
shifted words instead, so its channel laws are handled separately below. -/
def canonicalPair (a b : Poly) (i : Fin 512) : Packed :=
  ⟨(forward a i).val + radix * (forward b i).val, by
    have bound := Nat.add_le_add (Nat.le_sub_one_of_lt (forward a i).isLt)
      (Nat.mul_le_mul_left radix (Nat.le_sub_one_of_lt (forward b i).isLt))
    exact Nat.lt_succ_of_le (Nat.le_trans bound (by decide))⟩

/-- A concrete model of all four operations in the public-verification spec. -/
def reference : Transform := network canonicalPair

/-- Both public verification paths in the reference satisfy all five laws. -/
theorem reference_laws : Laws reference where
  inverse_forward := inverse_forward
  forward_inverse := forward_inverse
  inverse_raw := inverse_raw
  first := by
    intro a b i
    change ((forward a i).val + radix * (forward b i).val) % radix % q = (forward a i).val
    have small : (forward a i).val < radix := Nat.lt_trans (forward a i).isLt (by decide)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Nat.mod_eq_of_lt (forward a i).isLt]
  second := by
    intro a b i
    change ((forward a i).val + radix * (forward b i).val) / radix % q = (forward b i).val
    have small : (forward a i).val < radix := Nat.lt_trans (forward a i).isLt (by decide)
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt small,
        Nat.zero_add, Nat.mod_eq_of_lt (forward b i).isLt]

/-- Independent comparisons to make for a concrete public verifier.
The inverse comparisons use the same delayed-reduction schedules as
the release. No round trip or signature outcome is assumed. -/
structure ReleaseEquations (t : Transform) : Prop where
  /-- The generated forward network yields the reference residues in order. -/
  merge : ∀ a i, t.forward a i = forward a i
  /-- The inverse on 14-bit inputs computes the corresponding split network. -/
  reduced : ∀ a i, t.inverse a i = inverseDeferred a i
  /-- The inverse on 28-bit inputs computes the unreduced product network. -/
  products : ∀ p i, t.inverseRaw p i = inverseRaw p i

/-- Three single-network comparisons suffice to transfer the inverse laws. -/
theorem transfer {t : Transform} (eqs : ReleaseEquations t) : Packing.InverseLaws t := by
  have hf : t.forward = forward := funext fun a => funext (eqs.merge a)
  have hi : t.inverse = inverse := funext fun a =>
    (funext (eqs.reduced a)).trans (inverse_deferred a)
  have hr : t.inverseRaw = inverseRaw := funext fun a => funext (eqs.products a)
  refine ⟨?_, ?_, ?_⟩
  · intro a; rw [hf, hi, inverse_forward]
  · intro a; rw [hf, hi, forward_inverse]
  · intro p; rw [hr, hi, inverse_raw]

/-- The release channel comparison and the independent network equations
together discharge the complete transform interface. -/
theorem release_laws {t : Transform} {g : Packing.Graph}
    (code : Packing.Equations t g) (fit : Packing.Fits g) (eqs : ReleaseEquations t) :
    Laws t :=
  Packing.laws code fit (transfer eqs)

/-- For a checked linear graph and the two arithmetic split models, only
forward coordinate agreement remains. -/
theorem graph_laws (g : Packing.Graph) (ok : Packing.checkGraph g = true)
    (nodes : ∀ a i, (Packing.singleWord (g i) a).val % q = (forward a i).val) :
    Laws (Packing.fromGraph g ok inverseDeferred inverseRaw) :=
  release_laws (Packing.fromGraph_equations g ok inverseDeferred inverseRaw)
    (Packing.fits_of_check ok)
    ⟨fun a i => Fin.ext (nodes a i), fun _ _ => rfl, fun _ _ => rfl⟩

end HairyCairoSpec.Verify.Falcon.RadixTwo
