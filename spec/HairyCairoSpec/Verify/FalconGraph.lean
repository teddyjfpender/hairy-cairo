import HairyCairoSpec.Verify.FalconTransform

/-! # Agreement of the unrolled and radix-two Falcon-512 calculations

Build the linear graph from the same even/odd positions, roots and
interleaved signs as the canonical transform. Prove that its signed
integer values reduce to the transform, for every canonical input.
Then discharge the two-channel interface using the interval check.

The interval calculation shares subproblems by position. The even and
odd input columns have identical starting ranges. At every later level
their corresponding intervals still agree, although their coefficients
can be completely different. One pair of intervals per butterfly
position suffices to check the entire graph.

The scope is the mathematical model. Checking the generated Cairo source
layout and proving its lowering are separate tasks.
-/

namespace HairyCairoSpec.Verify.Falcon.LinearGraph

open Packing RadixTwo

local instance : NeZero q := ⟨by decide⟩

/-- A single forward butterfly in the unrestricted signed expression graph. -/
def merge (d j : Nat) (x : Expr × Expr) : Expr × Expr :=
  let z := Expr.scale (twiddle d j).root.val x.2
  (.plus x.1 z, .minus x.1 z)

/-- Recursively expand the unrolled transform over symbolic inputs. -/
def tree : (d : Nat) → Vec d Expr → Vec d Expr
  | 0, x => x
  | d+1, x => layer (merge d) (columns (tree d) x)

/-- The fixed 512-output linear graph, with the original coefficient order. -/
def graph : Graph := tree 9 Expr.input

private def mapPair {α β : Type} (f : α → β) (x : α × α) : β × β := (f x.1, f x.2)

private theorem map_pairs {α β : Type} {d : Nat} (f : α → β)
    (x : Vec (d+1) α) (j : Fin (2^d)) :
    pairs (fun i => f (x i)) j = mapPair f (pairs x j) := rfl

private theorem ext_pairs {α : Type} {d : Nat} {x y : Vec (d+1) α}
    (h : ∀ j, pairs x j = pairs y j) : x = y := by
  have same := congrArg (interleave (d := d)) (funext h)
  rw [interleave_pairs, interleave_pairs] at same
  exact same

private theorem tree_step {d : Nat} (x : Vec (d+1) Expr) (j : Fin (2^d)) :
    pairs (tree (d+1) x) j =
      merge d j.val (tree d (fun i => (pairs x i).1) j,
                     tree d (fun i => (pairs x i).2) j) := by
  rw [tree, layer, pairs_interleave, columns, pairs_interleave]

private theorem up_step {d : Nat} (x : Vec (d+1) Coeff) (j : Fin (2^d)) :
    pairs (up (d+1) x) j =
      mergePair d j.val (up d (fun i => (pairs x i).1) j,
                         up d (fun i => (pairs x i).2) j) := by
  rw [up, layer, pairs_interleave, columns, pairs_interleave]

/-! ## Signed values reduced modulo q -/

/-- Canonical reduction of a possibly negative intermediate result. -/
def residue (x : Int) : Coeff :=
  ⟨(x % (q : Int)).toNat, by
    have h := Int.emod_lt_of_pos x (by decide : 0 < (q : Int))
    have hq : 0 < q := by decide
    omega⟩

private theorem val_residue (x : Int) : ((residue x).val : Int) = x % (q : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (q : Int) ≠ 0))

private theorem residue_nat (n : Nat) : residue (n : Int) = reduce n := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_residue]
  exact (Int.natCast_emod n q).symm

private theorem residue_coeff (x : Coeff) : residue (x.val : Int) = x := by
  rw [residue_nat, reduce_val]

private theorem residue_add (a b : Int) : residue (a+b) = residue a + residue b := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_residue, Fin.val_add, Int.natCast_emod, Int.natCast_add, val_residue,
      val_residue, Int.add_emod]

private theorem residue_mul (a b : Int) : residue (a*b) = residue a * residue b := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_residue, Fin.val_mul, Int.natCast_emod, Int.natCast_mul, val_residue,
      val_residue, Int.mul_emod]

private theorem residue_sub (a b : Int) : residue (a-b) = residue a - residue b := by
  have add : residue (a-b) + residue b = residue a := by
    rw [← residue_add, Int.sub_add_cancel]
  have h := (residue b).isLt
  apply Fin.ext
  rw [← add, Fin.val_sub, Fin.val_add, Nat.add_mod_mod,
      show q - (residue b).val + ((residue (a-b)).val + (residue b).val) =
        (residue (a-b)).val + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (residue (a-b)).isLt]

/-- Reduce the final integer evaluation of an expression. -/
def value (a : Poly) (e : Expr) : Coeff := residue (e.eval (signed a))

private theorem value_merge (a : Poly) (d j : Nat) (x y : Expr) :
    mapPair (value a) (merge d j (x, y)) = mergePair d j (value a x, value a y) := by
  simp only [merge, mapPair, value, Expr.eval, residue_add, residue_sub, residue_mul,
    residue_coeff, mergePair]
  rw [Fin.mul_comm (twiddle d j).root]

/-- Evaluating all expressions followed by one reduction at each output
is equivalent to reducing within every butterfly. -/
theorem tree_reduces (a : Poly) (d : Nat) (x : Vec d Expr) :
    (fun i => value a (tree d x i)) = up d (fun i => value a (x i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    apply ext_pairs
    intro j
    rw [map_pairs, tree_step, value_merge, up_step]
    apply congrArg (mergePair d j.val)
    exact Prod.ext (congrFun (ih (fun i => (pairs x i).1)) j)
                   (congrFun (ih (fun i => (pairs x i).2)) j)

/-- Equality for every coordinate of the full 512-entry transform. -/
theorem graph_reduces (a : Poly) : (fun i => value a (graph i)) = forward a := by
  have inputs : (fun i => value a (Expr.input i)) = a := by
    funext i
    exact residue_coeff (a i)
  have h := tree_reduces a 9 Expr.input
  rw [inputs] at h
  exact h

/-- Under the signed range check the actual field word becomes the
integer evaluation plus a multiple of q. -/
theorem word_reduces (a : Poly) {e : Expr} (ok : e.check = true) :
    reduce (singleWord e a).val = value a e := by
  have exactWord := (Expr.check_sound ok a).1
  have lower := (e.interval_sound a).1
  unfold Expr.check at ok
  have low := (of_decide_eq_true ok).1
  have nonneg : 0 ≤ e.eval (signed a) + (shift : Int) := by omega
  have neutral : reduce shift = 0 := Fin.ext constants.1
  unfold value
  rw [exactWord, ← residue_nat, Int.toNat_of_nonneg nonneg,
      residue_add, residue_nat, neutral, Fin.add_zero]

private theorem val_reduced {z : Nat} {c : Coeff} (h : reduce z = c) :
    z % q = c.val := congrArg Fin.val h

/-- Coordinate equality required by RadixTwo.graph_laws. -/
theorem nodes (ok : checkGraph graph = true) (a : Poly) (i : Fin 512) :
    (singleWord (graph i) a).val % q = (forward a i).val := by
  have checked : (graph i).check = true := List.all_eq_true.mp ok i (List.mem_finRange i)
  have agree := (word_reduces a checked).trans (congrFun (graph_reduces a) i)
  exact val_reduced agree

/-! ## Compressed interval calculation

Each interval contains zero. Represent [−l, h] by the pair (l, h) of
natural numbers. The sum of the two columns uses matching endpoints.
The difference uses the opposite endpoints. -/

/-- Signed endpoints associated with the nonnegative lower magnitude
and upper bound. -/
def endpoints (r : Nat × Nat) : Int × Int := (- (r.1 : Int), (r.2 : Int))

/-- Bounds at the even and odd children of output j at depth d. -/
def children (d j : Nat) (r : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let k := (twiddle d j).root.val
  ((r.1 + k * r.1, r.2 + k * r.2), (r.1 + k * r.2, r.2 + k * r.1))

/-- Bounds follow a single path through the nine levels. -/
def limits : Nat → Nat → Nat × Nat
  | 0, _ => (0, 12288)
  | d+1, i =>
    let out := children d (i/2) (limits d (i/2))
    if i % 2 = 0 then out.1 else out.2

private theorem limits_even (d j : Nat) :
    limits (d+1) (2*j) = (children d j (limits d j)).1 := by
  have even : 2*j % 2 = 0 := Nat.mul_mod_right _ _
  simp only [limits, show 2*j / 2 = j by omega, ite_eq_left even]

private theorem limits_odd (d j : Nat) :
    limits (d+1) (2*j+1) = (children d j (limits d j)).2 := by
  have odd : (2*j+1) % 2 ≠ 0 := by omega
  simp only [limits, show (2*j+1) / 2 = j by omega, ite_eq_right odd]

private theorem interval_merge (d j : Nat) (x y : Expr) (r : Nat × Nat)
    (hx : x.interval = endpoints r) (hy : y.interval = endpoints r) :
    mapPair Expr.interval (merge d j (x, y)) = mapPair endpoints (children d j r) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [mapPair, merge, Expr.interval, hx, hy, endpoints, children, Int.natCast_add,
      Int.natCast_mul, Int.mul_neg] <;> omega

/-- The compressed calculation agrees with both endpoints computed on
each expanded expression. No independence assumption about the input
values is required. -/
theorem tree_intervals (d : Nat) (x : Vec d Expr)
    (initial : ∀ i, (x i).interval = (0, 12288)) :
    (fun i => (tree d x i).interval) = fun i => endpoints (limits d i.val) := by
  induction d with
  | zero =>
    funext i
    exact initial i
  | succ d ih =>
    apply ext_pairs
    intro j
    rw [map_pairs, tree_step]
    have left := ih (fun i => (pairs x i).1) (fun i => initial (evenIndex i))
    have right := ih (fun i => (pairs x i).2) (fun i => initial (oddIndex i))
    rw [interval_merge d j.val _ _ (limits d j.val) (congrFun left j) (congrFun right j)]
    change _ = (endpoints (limits (d+1) (2*j.val)), endpoints (limits (d+1) (2*j.val+1)))
    rw [limits_even, limits_odd]
    rfl

/-- Endpoints at each of the 512 released outputs. -/
theorem graph_intervals (i : Fin 512) :
    (graph i).interval = endpoints (limits 9 i.val) :=
  congrFun (tree_intervals 9 Expr.input (fun _ => rfl)) i

/-- The shifted interval lies inside the exact release channel bound. -/
def within (r : Nat × Nat) : Bool :=
  decide (r.1 ≤ shift ∧ r.2 + shift ≤ channelMax)

/-- Traverse the binary tree of distinct output positions once, carrying
the common interval into the two children. Only leaves are tested.
The calculation visits 511 internal nodes and 512 leaves. -/
def checkFrom : Nat → Nat → Nat → Nat × Nat → Bool
  | 0, _, _, r => within r
  | n+1, d, j, r =>
    let next := children d j r
    checkFrom n (d+1) (2*j) next.1 && checkFrom n (d+1) (2*j+1) next.2

/-- Fixed-size interval check for the full Falcon forward calculation. -/
def checkIntervals : Bool := checkFrom 9 0 0 (0, 12288)

private def Active (d n : Nat) : Prop :=
  ∀ j, j < 2^d → checkFrom n d j (limits d j) = true

private theorem descend {d n : Nat} (ok : Active d (n+1)) : Active (d+1) n := by
  intro i hi
  have hj : i/2 < 2^d := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    rw [← Nat.pow_succ]
    exact hi
  have both := ok (i/2) hj
  rw [checkFrom, Bool.and_eq_true_iff] at both
  by_cases parity : i % 2 = 0
  · have takeLeft (j : Nat) (h : i = 2*j) :
        checkFrom n (d+1) (2*j) (children d j (limits d j)).1 = true →
        checkFrom n (d+1) i (limits (d+1) i) = true := by
      rw [h, limits_even]
      exact id
    exact takeLeft (i/2) (by omega) both.1
  · have takeRight (j : Nat) (h : i = 2*j+1) :
        checkFrom n (d+1) (2*j+1) (children d j (limits d j)).2 = true →
        checkFrom n (d+1) i (limits (d+1) i) = true := by
      rw [h, limits_odd]
      exact id
    exact takeRight (i/2) (by omega) both.2

private theorem leaves (n d : Nat) (ok : Active d n) :
    ∀ i, i < 2^(d+n) → within (limits (d+n) i) = true := by
  induction n generalizing d with
  | zero => exact ok
  | succ n ih =>
    rw [show d + (n+1) = d+1+n by omega]
    exact ih (d+1) (descend ok)

/-- Passing the compressed test suffices for the original per-expression
check, including all 512 outputs. -/
theorem checked (ok : checkIntervals = true) : checkGraph graph = true := by
  have start : Active 0 9 := by
    intro j hj
    have eq : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst j
    exact ok
  apply List.all_eq_true.mpr
  intro i _
  have valid := leaves 9 0 start i.val i.isLt
  change within (limits 9 i.val) = true at valid
  unfold within at valid
  obtain ⟨lo, hi⟩ := of_decide_eq_true valid
  unfold Expr.check
  rw [graph_intervals]
  apply decide_eq_true
  unfold endpoints
  omega

/-- Instantiate the checked arithmetic graph with the deferred inverse
and the raw-product inverse of the public reference calculation. -/
def model (ok : checkIntervals = true) : Transform :=
  fromGraph graph (checked ok) inverseDeferred inverseRaw

/-- The checked graph discharges all five transform obligations. -/
theorem model_laws (ok : checkIntervals = true) : Laws (model ok) :=
  graph_laws graph (checked ok) (nodes (checked ok))

/-- Public equivalence for the checked graph. The model uses the exact
29-word polynomial packing. The input to both paths is the same public
challenge function, including the possibility of challenge failure. -/
theorem public_equivalence (ok : checkIntervals = true) (challenge : Challenge)
    (hash : Felt) (key sig : List Felt) :
    PublicHinted (model ok) (codec challenge) hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode (codec challenge) unpackDirect hash key (sig.take 31) = some d ∧
        sig.drop 31 = encode (product (model ok) d.s d.key) ∧
        Direct (model ok) d.s d.key d.msg := by
  have same : (codec challenge).unpackHint = (codec challenge).unpackDirect := decoder_agreement
  rw [public_iff (model_laws ok) same]
  simp only [codec, unpack_iff]

end HairyCairoSpec.Verify.Falcon.LinearGraph
