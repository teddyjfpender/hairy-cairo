import HairyCairoSpec.Math.Bounded
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.Libfuncs.Sqrt

/-! # Exact bounded-integer operations and discharge of a single u32 guarantee

A guarantee is checked by its consumer. No assumption on the producer's
witness is needed to prove the bound for an exiting verifier execution.
-/

namespace HairyCairoSpec.Refine.MathBounded

open Math.Bounded MathUnsigned Sierra
open Casm hiding encode

/-- Raw interval legality at the Cairo modulus. -/
abbrev Valid (k : Op) := Legal PRIME k

/-- The original signed integer is recovered from the actual field cell. -/
def integer (k : Op) (x : Felt) := Math.Bounded.read PRIME k x.val

variable {k : Op} {z : Int} {x p : Felt}

private theorem residue (legal : Valid k) (inside : Admits k z) :
    ((Felt.ofInt z).val : Int) = encode PRIME z := by
  have ⟨lo, hi, _⟩ := roundtrip legal inside
  have emod : z % (PRIME : Int) = encode PRIME z := by
    rw [← Int.emod_eq_of_lt lo hi]
    unfold encode
    split
    · exact (Int.add_emod_right ..).symm
    · rfl
  rw [Felt.val_ofInt, emod, Int.toNat_of_nonneg lo]

theorem decode_encode (legal : Valid k) (inside : Admits k z) :
    integer k (Felt.ofInt z) = z := by
  unfold integer
  rw [residue legal inside]
  exact (roundtrip legal inside).2.2

theorem encode_decode (k : Op) (x : Felt) : Felt.ofInt (integer k x) = x := by
  apply Fin.ext
  rw [Felt.val_ofInt]
  have h := Int.emod_eq_of_lt (Int.natCast_nonneg x.val) (Int.ofNat_lt.mpr x.isLt)
  unfold integer Math.Bounded.read
  split <;> simp [Int.sub_emod_right, h]

theorem zero_iff (legal : Valid k) (inside : Admits k z) : Felt.ofInt z = 0 ↔ z = 0 := by
  rw [Fin.ext_iff, show (0 : Felt).val = 0 by rfl, ← Int.ofNat_inj, residue legal inside]
  unfold Valid Legal at legal
  unfold Admits at inside
  unfold encode
  split <;> omega

/-- Wrapping always produces a nonzero cell, including for wholly negative intervals. -/
theorem wrap_nonzero {l h : Int} (legal : Valid (.wrap l h)) (inside : Admits (.wrap l h) z) :
    Felt.ofInt z ≠ 0 := fun eq => nonzero legal inside ((zero_iff legal inside).mp eq)

/-- Exact Sierra argument shape. Only the verifier has a range-check pointer. -/
def inputs (k : Op) (p : Felt) (z : Int) : List Sierra.Value :=
  if k = .verify then [[p], [Felt.ofInt z]] else [[Felt.ofInt z]]

/-- Convert the independent branch and mathematical scalar results to cells. -/
def answer (k : Op) (p : Felt) (z : Int) : Answer :=
  let r := result PRIME k p.val z
  ⟨r.1, r.2.map fun n => [Felt.ofInt n]⟩

private def unpack (k : Op) (xs : List Sierra.Value) : Option (Felt × Felt) :=
  match k, xs with
  | .verify, [[p], [x]] => some (p, x)
  | .zero .., [[x]] | .wrap .., [[x]] => some (0, x)
  | _, _ => none

/-- Recover the signed integer and check the whole interval before comparing answers. -/
def predict (k : Op) (xs : List Sierra.Value) : Option Answer := do
  let (p, x) ← unpack k xs
  let z := integer k x
  if Valid k ∧ Admits k z then some (answer k p z) else none

theorem total (legal : Valid k) (p : Felt) (inside : Admits k z) :
    predict k (inputs k p z) = some (answer k p z) := by
  have h := decode_encode legal inside
  cases k <;> simp [predict, unpack, inputs, h, legal, inside, answer, result]

theorem predict_iff (k : Op) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔
      Valid k ∧ ∃ p z, Admits k z ∧ xs = inputs k p z ∧ a = answer k p z := by
  constructor
  · intro h
    obtain ⟨⟨p, x⟩, args, ok⟩ := Option.bind_eq_some_iff.mp h
    change (if Valid k ∧ Admits k (integer k x) then some (answer k p (integer k x)) else none) = _ at ok
    split at ok
    next valid =>
      refine ⟨valid.1, p, integer k x, valid.2, ?_, (Option.some.inj ok).symm⟩
      unfold inputs
      rw [encode_decode]
      unfold unpack at args
      split at args <;> cases args <;> rfl
    next => contradiction
  · rintro ⟨legal, p, z, inside, rfl, rfl⟩
    exact total legal p inside

/-- The corresponding relation in the Sierra specification. -/
def sem : Op → LibfuncSem
  | .zero .. => felt252IsZero
  | .wrap .. => passthrough
  | .verify => verifyU32

private theorem verify_det : verifyU32.Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, a, x, rfl, rfl, _⟩ ⟨rfl, b, y, e, rfl, _⟩
  cases e
  exact ⟨rfl, rfl⟩

theorem word_value (inside : Admits .verify z) :
    (Felt.ofInt z).val = z.toNat ∧ (Felt.ofInt z).val < 2^32 := by
  change 0 ≤ z ∧ z ≤ 2^32 - 1 at inside
  rw [Felt.val_ofInt, Int.emod_eq_of_lt inside.1 (by have := PRIME_eq; omega)]
  omega

theorem next_pointer (p : Felt) : Felt.ofInt (((p.val + 2) % PRIME : Nat) : Int) = p + Felt.ofNat' 2 := by
  apply Fin.ext
  have small := Nat.mod_lt (p.val + 2) (by decide : 0 < PRIME)
  rw [Felt.val_ofInt, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr small), Felt.val_add]
  rfl

/-- Exact branch and output tuple, including vacuous outputs on the zero branch. -/
theorem exact_result (legal : Valid k) (p : Felt) (inside : Admits k z) :
    Exact (sem k) (inputs k p z) (answer k p z) := by
  cases k with
  | zero l h =>
    have tag : answer (.zero l h) p z = isZero (Felt.ofInt z) := by
      simp only [isZero, Math.Unsigned.equalNat_iff, show (Felt.ofInt z).val = 0 ↔ z = 0 from
        Fin.ext_iff.symm.trans (zero_iff legal inside), answer, result]
      split <;> rfl
    rw [tag]
    exact zero_exact
  | wrap l h => exact ⟨trivial, Nat.zero_lt_one, ⟨rfl, rfl⟩, passthrough_det⟩
  | verify =>
    refine ⟨⟨[p], _, rfl⟩, Nat.zero_lt_one, ⟨rfl, p, _, rfl, ?_, (word_value inside).2⟩, verify_det⟩
    exact congrArg (fun n => [[n]]) (next_pointer p)

/-- Typed correspondence with the complete Sierra answer. -/
theorem relation_iff (k : Op) (xs : List Sierra.Value) (a : Answer) :
    predict k xs = some a ↔ Valid k ∧ (∃ p z, Admits k z ∧ xs = inputs k p z) ∧
      (sem k).rel a.branch xs a.outputs := by
  rw [predict_iff]
  constructor
  · rintro ⟨legal, p, z, inside, rfl, rfl⟩
    exact ⟨legal, ⟨p, z, inside, rfl⟩, (exact_result legal p inside).valid⟩
  · rintro ⟨legal, ⟨p, z, inside, rfl⟩, rel⟩
    obtain ⟨b, ys⟩ := ((exact_result legal p inside).iff _ _).mp rel
    exact ⟨legal, p, z, inside, rfl, congr (congrArg Answer.mk b) ys⟩

/-- The verifier itself enforces the bound, even for an untyped proposed token. -/
theorem verify_iff (xs : List Sierra.Value) (a : Answer) :
    predict .verify xs = some a ↔ verifyU32.rel a.branch xs a.outputs := by
  rw [relation_iff]
  refine ⟨fun h => h.2.2, fun rel => ⟨by decide, ?_, rel⟩⟩
  obtain ⟨_, p, x, rfl, _, small⟩ := rel
  refine ⟨p, x.val, ?_, ?_⟩
  · change 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 2^32 - 1
    omega
  · have eq : Felt.ofInt x.val = x := by
      apply Fin.ext
      rw [Felt.val_ofInt, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr x.isLt)]
      rfl
    simp [inputs, eq]

open LocalWitness

private def bias := Felt.ofInt (2^128 - 2^32)

private theorem value_adjusted (small : x.val < 2^32) : (x + bias).val = adjusted x.val := by
  rw [Felt.val_add, show bias.val = 2^128 - 2^32 by decide]
  rw [Nat.mod_eq_of_lt (by have := PRIME_eq; omega)]
  unfold adjusted
  omega

/-- Any actual verifier lowering that exits has proved the word bound.
In particular, the precondition need not assume that bound. -/
theorem verified {rs : List RefExpr} {c : Compiled} {mem : Memory} {s t : Registers} {n : Nat}
    (built : verifyU32Impl rs = some c) (setting : c.Setting verifyU32 rs mem s [[p], [x]])
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    x.val < 2^32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rel⟩ :=
    verifyU32Impl_sound built mem s t n _ setting run exit
  obtain ⟨_, _, _, eq, _, small⟩ := rel
  cases eq
  exact small

private def rc : CellRef := ⟨.fp, 0⟩
private def src : CellRef := ⟨.fp, 1⟩
private def equations : Checks :=
  [atPtr src rc 0, plus (tmp 0) src (.imm (2^128 - 2^32)), atPtr (tmp 0) rc 1]

/-- At the unshifted standalone input layout, every returning execution
agrees also on the exact contents of both consumed range-check cells. -/
theorem verified_cells {c : Compiled} {mem : Memory} {s t : Registers} {n : Nat}
    (built : verifyU32Impl unary = some c)
    (setting : c.Setting verifyU32 unary mem s [[p], [x]])
    (run : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    x.val < 2^32 ∧ mem p.val = some x ∧
      (mem (p.val + 1)).map Fin.val = some (adjusted x.val) := by
  have small := verified built setting run exit
  have args := setting.inputs
  change evalRefs mem s [[.deref rc], [.deref src]] = some [[p], [x]] at args
  simp [evalRefs, RefExpr.eval, CellExpr.eval, List.mapM_cons, Option.bind_eq_some_iff] at args
  obtain ⟨hp, hx⟩ := args
  have code : c.code = equations.emit 0 := by rw [← Option.get_of_eq_some (by decide) built]; rfl
  have load : Loaded mem s.pc (wordsOf (equations.emit 0)) := by rw [← code]; exact setting.loaded
  have body : ∀ j, j < codeSize (equations.emit 0) → InRange s.pc c.size (s.pc + j) := by
    rw [← code]
    intro j hj
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hj _⟩
  obtain ⟨holds, _⟩ := RunIn.asserts (equations.isAssert 0) (by decide) load body run exit
  have law : equations.Holds mem s := Checks.of_run rfl rfl holds
  obtain ⟨low, add, high, -⟩ := law
  have second : mem (p.val + 1) = some (x + bias) := read_atPtr high hp (read_plus add hx rfl)
  exact ⟨small, read_atPtr low hp hx, by rw [second, Option.map_some, value_adjusted small]⟩

private def verifier := (verifyU32Impl unary).get (by decide)

/-- Three actual instructions check the low cell, form the adjusted copy
and check the high cell. The immediate occupies a second word. -/
theorem verify_constructed (small : x.val < 2^32) :
    ∃ c, verifyU32Impl unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  have bounds := (checks_iff x.val).mpr small
  refine ⟨verifier, rfl, construct [x, 0, x + bias] [x, x + bias] (by decide)
    (by decide) rfl rfl ?_ ⟨⟨4, 68, 64⟩, 3, ?_, by decide⟩⟩
  · simp [bounds.1, value_adjusted small, bounds.2]
  refine .step (t := ⟨1, 67, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := Felt.ofInt (wordsOf verifier.code)[0]) (i := verifier.code[0].repr.1)
      (o := ⟨x, pointer, x, some x⟩) (dstA := 65) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨3, 68, 64⟩) (by decide) ?_ (.step (by decide) ?_ (.done _))
  · refine Step.mk (w := Felt.ofInt (wordsOf verifier.code)[1]) (i := verifier.code[1].repr.1)
      (o := ⟨x + bias, x, bias, some (x + bias)⟩) (dstA := 67) (op0A := 65) (op1A := 2)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  · refine Step.mk (w := Felt.ofInt (wordsOf verifier.code)[3]) (i := verifier.code[2].repr.1)
      (o := ⟨x + bias, pointer, x + bias, some (x + bias)⟩) (dstA := 67) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl

end HairyCairoSpec.Refine.MathBounded
