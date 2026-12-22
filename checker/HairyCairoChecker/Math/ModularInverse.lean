import HairyCairoChecker.Math.WideDivision
import HairyCairoSpec.Refine.Libfuncs.ModInverse

/-! # Inversion modulo a u256

`u256_guarantee_inv_mod_n` for limbs below `2^128` and a nonzero modulus. The
code checks everything except the limb products, which it returns as
guarantees, eight on success and two on failure. Under those products
(`reading`) the first branch returns the least inverse and the second one
excludes every inverse. The verifier of the guarantees owes the products.

The evaluator runs the extended Euclidean algorithm and returns the honest
products, so it answers every admitted input on the branch that is true.
-/

namespace HairyCairoChecker.Math.ModularInverse

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1
open WideDivision (limb limb_lt wide_limbs high low)

/-- Rules version. -/
def version := "hc-math/modular-inverse/v1"

/-- Coefficients of the extended Euclidean algorithm. -/
def coefficients : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := coefficients (b % (a + 1)) (a + 1)
    (r.2 - r.1 * (b / (a + 1) : Nat), r.1)
termination_by a => a
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

theorem bezout (a b : Nat) :
    (a : Int) * (coefficients a b).1 + b * (coefficients a b).2 = Nat.gcd a b := by
  induction a, b using coefficients.induct with
  | case1 b => simp [coefficients]
  | case2 a b ih =>
    rw [Nat.gcd_rec, ← ih, coefficients]
    dsimp only
    have split := congrArg (Nat.cast (R := Int)) (Nat.mod_add_div b (a + 1))
    rw [Int.natCast_add, Int.natCast_mul] at split
    generalize coefficients (b % (a + 1)) (a + 1) = r at *
    grind

/-- The least natural inverse of `a` modulo `m`, if there is one. -/
def inverse (a m : Nat) : Nat := ((coefficients a m).1 % m).toNat

theorem inverse_spec {a m : Nat} (large : 1 < m) (coprime : Nat.gcd a m = 1) :
    0 < inverse a m ∧ inverse a m < m ∧ inverse a m * a % m = 1 := by
  have pos : (0 : Int) < m := by omega
  have value : ((inverse a m : Nat) : Int) = (coefficients a m).1 % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small : inverse a m < m := by
    have := Int.emod_lt_of_pos (coefficients a m).1 pos
    omega
  have unit : inverse a m * a % m = 1 := by
    have eq := bezout a m
    rw [coprime] at eq
    have wide : ((inverse a m * a % m : Nat) : Int) = 1 := by
      rw [Int.natCast_emod, Int.natCast_mul, value, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        show (coefficients a m).1 * a = 1 + m * (-(coefficients a m).2) by grind, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    omega
  refine ⟨Nat.pos_of_ne_zero ?_, small, unit⟩
  intro zero
  rw [zero, Nat.zero_mul, Nat.zero_mod] at unit
  omega

/-! ## The operation -/

/-- Two limbs with their exact product. -/
def token (a b : Felt) : Value := [a, b, high a b, low a b]

private theorem token_ready {a b : Felt} (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) :
    ModInverse.Ready (token a b) := ⟨a, b, _, _, rfl, ha, hb⟩

/-- The honest tokens pass every product verifier. -/
theorem token_valid {a b : Felt} (ha : a.val < 2 ^ 128) (hb : b.val < 2 ^ 128) :
    ModInverse.Valid (token a b) := ⟨a, b, _, _, rfl, WideDivision.product ha hb⟩

private theorem wide_bound {x y : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) :
    wideValue x y < 2 ^ 256 := by
  unfold wideValue
  omega

private def solve (p x y d e : Felt) : Option (Executable.Witness inverseWitness [[p], [x, y], [d, e]]) :=
  if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧ e.val < 2 ^ 128 ∧ 0 < wideValue d e then
    let n := wideValue x y
    let m := wideValue d e
    if ok : 1 < m ∧ Nat.gcd n m = 1 then
      let i := inverse n m
      let r := limb i 0
      let s := limb i 1
      let u := limb (i * n / m) 0
      let v := limb (i * n / m) 1
      some ⟨0, [[p + Felt.ofNat' 9], [r, s], token r x, token r y, token s x, token s y,
          token d u, token d v, token e u, token e v], ⟨p, x, y, d, e, rfl, h⟩, by
        have spec := inverse_spec ok.1 ok.2
        have whole : wideValue r s = i := wide_limbs (Nat.lt_trans spec.2.1 (wide_bound h.2.2.1 h.2.2.2.1))
        refine ⟨by decide, rfl, ?_, fun _ => ⟨p, x, y, d, e, _, rfl, .inl ⟨rfl, r, s, rfl,
          limb_lt _ _, limb_lt _ _, ?_⟩⟩⟩
        · simp only [ModInverse.offset, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons]
          exact ⟨token_ready (limb_lt _ _) h.1, token_ready (limb_lt _ _) h.2.1,
            token_ready (limb_lt _ _) h.1, token_ready (limb_lt _ _) h.2.1,
            token_ready h.2.2.1 (limb_lt _ _), token_ready h.2.2.1 (limb_lt _ _),
            token_ready h.2.2.2.1 (limb_lt _ _), token_ready h.2.2.2.1 (limb_lt _ _), by simp⟩
        · rw [whole]
          exact spec⟩
    else
      let g := Nat.gcd n m
      some ⟨1, [[p + Felt.ofNat' 7], token (limb g 0) (limb (n / g) 0), token (limb g 0) (limb (m / g) 0)],
        ⟨p, x, y, d, e, rfl, h⟩, by
        refine ⟨by decide, rfl, ?_, fun _ => ⟨p, x, y, d, e, _, rfl, .inr ⟨rfl, rfl, ?_⟩⟩⟩
        · simp only [ModInverse.offset, Nat.one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
            List.forall_mem_cons]
          exact ⟨token_ready (limb_lt _ _) (limb_lt _ _), token_ready (limb_lt _ _) (limb_lt _ _), by simp⟩
        · by_cases one : wideValue d e = 1
          · exact .inl one
          · have pos : 0 < g := Nat.gcd_pos_of_pos_right _ h.2.2.2.2
            have ne : g ≠ 1 := fun eq => ok ⟨by change 1 < wideValue d e; omega, eq⟩
            exact .inr ⟨g, by omega, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩⟩
  else none

/-- Invert, or return the greatest common divisor, with the honest products. -/
def answer : (l : Unit) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness inverseWitness xs)
  | _, _, _, [[p], [x, y], [d, e]] => solve p x y d e
  | _, _, _, _ => none

private theorem total (H : Heap) (xs : List Value) (pre : inverseWitness.pre xs) :
    (answer () H 0 xs).isSome := by
  obtain ⟨p, x, y, d, e, rfl, h⟩ := pre
  change (solve p x y d e).isSome
  unfold solve
  rw [dite_eq_left_of_eq_true (eq_true h)]
  dsimp only
  split <;> rfl

/-- The family record. -/
def relation : HeapRelation where
  key := "modularInverse"
  version := version
  L := Unit
  deq := inferInstance
  inventory := ["u256_guarantee_inv_mod_n"]
  names := fun _ => ["u256_guarantee_inv_mod_n"]
  arity := fun _ => 0
  select := fun _ i => match i with
    | .inverse => some ()
    | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .inverse
  sem := fun _ _ => inverseWitness
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun _ _ =>
    have pre : inverseWitness.pre [[0], [0, 0], [1, 0]] := ⟨0, 0, 0, 1, 0, rfl, by decide⟩
    let ⟨w, _⟩ := Option.isSome_iff_exists.mp (total (fun _ => none) _ pre)
    ⟨fun _ => none, _, _, _, pre, w.valid⟩
  answer := answer
  total := fun _ _ H xs _ _ pre _ => ⟨0, total H xs pre⟩
  Law := fun _ _ xs b ys => inverseWitness.rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Once the returned products pass their verifiers, the first branch holds
the least inverse and the second branch excludes every inverse. -/
theorem reading {H : Heap} {p x y d e : Felt} {b : Nat} {ws : List Value}
    (law : relation.Law () H [[p], [x, y], [d, e]] b ws)
    (valid : ∀ t ∈ ws.drop (ModInverse.offset b), ModInverse.Valid t) :
    (b = 0 ∧ ∃ r s ts, ws = [p + Felt.ofNat' 9] :: [r, s] :: ts ∧ ModInverse.Success x y d e r s) ∨
      (b = 1 ∧ ∀ r, r * wideValue x y % wideValue d e ≠ 1) := by
  obtain ⟨_, _, _, _, _, ts, same, h⟩ := law.2.2.2 valid
  simp only [List.cons.injEq, and_true] at same
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := same
  rcases h with ⟨rfl, r, s, eq, ok⟩ | ⟨rfl, _, no⟩
  · exact .inl ⟨rfl, r, s, ts, eq, ok⟩
  · exact .inr ⟨rfl, no.no_inverse⟩

/-- `derive_heap_frame` with the frame moved behind this longer fragment. -/
local macro "derive_far_frame " i:term:max &" on " rs:term:max &" cells " m:term:max &" to " t:term:max
    &" steps " n:term:max &" typed " typed:term:max : tactic => `(tactic| (
  refine HeapRelation.frame (T := 1000) (rs := $rs) (cells := $m) (ap := 160) (fp := 150) (t := $t)
    (n := $n) rfl (by unfold Loaded; decide +kernel) (by decide) (by decide +kernel) rfl $typed
    (by decide +kernel) ?_ (by decide +kernel)
  derive_family (Direct.codeOf $i $rs)))

open Direct (slot slots)

/-- One is its own inverse modulo two. Cells that are not listed hold zero. -/
theorem witness_success : HeapRelation.Realized relation () [[300], [1, 0], [2, 0]] := by
  derive_far_frame .inverse on [slot 0, slots 1, slots 3]
    cells [(150, 300), (151, 1), (152, 0), (153, 2), (154, 0), (162, 1), (167, 1), (169, 1), (185, 1),
      (195, 32768), (196, 340282366920938463463374607431768178688), (204, 32768),
      (205, 340282366920938463463374607431768178688), (300, 1), (305, 32768),
      (306, 340282366920938463463374607431768178688), (307, 32768),
      (308, 340282366920938463463374607431768178688)]
    to ⟨103, 206, 150⟩ steps 40 typed ⟨300, 1, 0, 2, 0, rfl, by decide⟩

/-- Two has no inverse modulo four. -/
theorem witness_failure : HeapRelation.Realized relation () [[300], [2, 0], [4, 0]] := by
  derive_far_frame .inverse on [slot 0, slots 1, slots 3]
    cells [(150, 300), (151, 2), (152, 0), (153, 4), (154, 0), (160, 2), (162, 1), (164, 2), (166, 1),
      (173, 340282366920938463426481119284349108224), (300, 2), (302, 1), (304, 2),
      (306, 340282366920938463426481119284349108224)]
    to ⟨1001, 174, 150⟩ steps 21 typed ⟨300, 2, 0, 4, 0, rfl, by decide⟩

end HairyCairoChecker.Math.ModularInverse
