import HairyCairoChecker.Starknet.OsObserved
import HairyCairoSpec.Sierra.Libfuncs.Failure

/-! # Circuit consequences of an observed OS call

These implications consume the Sierra descriptor and branch relations. Neither
a selected port nor the return status of its enclosing call supplies those
relations. The public finished-call policy continues to exclude circuit uses.
-/

namespace HairyCairoChecker.V1.OsCircuits

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Sierra
open HairyCairoSpec.Sierra.Circuit HairyCairoChecker.V1.OsObserved

/-- A whole instance inside a call's unwrapped pointer interval. This only
locates the header. Its batch may require rows outside the call. -/
def Within (t : Schedule) (i : Nat) (K : Trust.Kind) (p : Felt) : Prop :=
  let s := t.segment K
  ∃ j : Nat, p = Trust.Chain K.width (s.before i) j ∧
    (s.before i).val + (j+1) * K.width ≤ (s.after i).val

variable {image : Array (Option Felt)} {F : AirFns} {t : Schedule} {d : Felt} {i : Nat}

/-- The instance at an aligned in-call address inherits the entire segment
contract. This also works for a continuation and for the extra failure row. -/
theorem atPointer (rules : totalRules F image t d = true)
    (mods : batches (sparse image) t = true) (lt : i < t.visits.size)
    {K : Trust.Kind} {p : Felt} (loc : Within t i K p) :
    K.Instance F (OsTrace.complete image d) p := by
  have seg := totalSegments rules mods K
  have checks := rules
  simp only [totalRules, Bool.and_eq_true] at checks
  obtain ⟨first, _, stop⟩ := OsSegmentChain.order (rangeChain checks.1) seg lt
  obtain ⟨j, rfl, fits⟩ := loc
  let s := t.segment K
  let a := OsSegmentChain.place (OsTrace.complete image d) s i
  have base : s.before i = Trust.Chain K.width s.base a := by
    unfold Trust.Chain
    rw [← Felt.ofNat'_val s.base, ← Felt.ofNat'_add]
    exact (Felt.ofNat'_val (s.before i)).symm.trans (congrArg Felt.ofNat' first)
  have room : s.base.val + (a + (j+1)) * K.width ≤ s.stop.val := by
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact Nat.le_trans (by rw [← first]; exact fits) stop
  rw [base, show Trust.Chain K.width (Trust.Chain K.width s.base a) j =
      Trust.Chain K.width s.base (a+j) by
        simp only [Trust.Chain, Felt.add_assoc', ← Felt.ofNat'_add, Nat.add_mul]]
  exact seg.whole _ room (a+j) (by omega)

variable {l : Layout} {q : Query}

/-- For an evaluation with both header addresses inside this visit, the
checked batches discharge both external premises of `Circuit.evaluated`. -/
theorem success (rules : totalRules F image t d = true)
    (mods : batches (sparse image) t = true) (lt : i < t.visits.size)
    (add : Within t i .addMod q.add) (mul : Within t i .mulMod q.mul)
    {ws : List Value}
    (desc : (descriptor l (OsTrace.complete image d)).rel 0 [] [q.header])
    (bounded : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l (OsTrace.complete image d)).rel 0 q.args ws)
    (small : Small q.m) (modulus : 1 < word q.m) :
    ws = q.outputs l ∧ Heap.Cells (OsTrace.complete image d) (q.base l).val [1,0,0,0] ∧
    (∀ a ∈ l.adds, Equation (· + ·) (OsTrace.complete image d) (q.base l) q.m a.row) ∧
    (∀ b ∈ l.muls, Equation (· * ·) (OsTrace.complete image d) (q.base l) q.m b.row) :=
  evaluated desc bounded length run small modulus
    (atPointer rules mods lt add) (atPointer rules mods lt mul)

/-- The failed-gate case uses the additional MulMod row and all three
RangeCheck96 contracts on the same visit. The strict comparison relation
remains a separate premise. -/
theorem failed (rules : totalRules F image t d = true)
    (mods : batches (sparse image) t = true) (lt : i < t.visits.size)
    {actual r rc : Felt} {token : Value}
    (extra : Within t i .mulMod (q.mul + actual * Felt.ofInt 7))
    (lo : Within t i .rc96 (rc + Felt.ofInt 4)) (hi : Within t i .rc96 (rc + Felt.ofInt 5))
    (range : Within t i .rc96 r)
    (desc : (descriptor l (OsTrace.complete image d)).rel 0 [] [q.header])
    (bounded : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l (OsTrace.complete image d)).rel 1 q.args (q.failure l actual))
    (verified : (failure (OsTrace.complete image d)).rel 0 (q.asFailure l actual rc).args
      ((q.asFailure l actual rc).outputs token))
    (strict : Strict (OsTrace.complete image d) r 4 token)
    (small : Small q.m) (modulus : 1 < word q.m) :
    ∃ (index : actual.val < l.muls.length) (ys : Value),
      l.muls[actual.val].row.out = 0 ∧
      LimbValue (OsTrace.complete image d) (q.base l) l.muls[actual.val].row.right ys ∧
      ¬∃ z, (word ys * z) % word q.m = 1 :=
  failed_gate desc bounded length run verified (atPointer rules mods lt lo)
    (atPointer rules mods lt hi) strict (atPointer rules mods lt range) small modulus
    (atPointer rules mods lt extra)

end HairyCairoChecker.V1.OsCircuits
