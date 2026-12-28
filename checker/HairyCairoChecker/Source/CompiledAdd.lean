import HairyCairoChecker.Source.Construct
import HairyCairoChecker.Source.Frame

/-!
# The machine run of an unsigned addition

The whole parsed image runs at address one, through the last `ret`, for all operands of the width. The body
uses the instruction builders of the proofs about a single addition, here with the operands of the stack and the
jump to the real epilogue. `AddTranslation` turns the run into a theorem about the source.
-/

namespace HairyCairoChecker.Source.CompiledAdd

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1

/-- Explicit range pointer followed by the two summands. -/
def inputs (x y : Felt) : List Sierra.Value := [[128], [x], [y]]

/-- The incremented range pointer and the result tuple. -/
def answer (n : Nat) (x y : Felt) : List Sierra.Value :=
  [[129], [Felt.ofNat' ((x.val + y.val) % n), if x.val + y.val < n then 0 else 1]]

/-- Instructions before the top-level RET. -/
def steps (n : Nat) (x y : Felt) : Nat := if x.val + y.val < n then 7 else 8

private def tail (off bit : Int) : List Instr :=
  [⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -5⟩ (.imm 1)), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, off⟩), true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.imm bit), true⟩, retInstr]

private def program (n : Nat) (wide : Bool) : List Instr :=
  let r : CellRef := ⟨.fp, -5⟩
  let a : CellRef := ⟨.fp, -4⟩
  let b : CellRef := ⟨.fp, -3⟩
  (if wide then u128AddCode r 0 a b 17 ++ [⟨.addAp (.imm 1), false⟩] ++ tail (-3) 0
    else smallAddCode n r 0 a b 18 ++ tail (-2) 0) ++ tail (-2) 1

/-- Machine words for the complete function, with both returns. -/
def words (n : Nat) (wide : Bool) : List Int := wordsOf (program n wide)

private def size (wide : Bool) : Nat := if wide then 23 else 24

private theorem size_eq (n : Nat) (wide : Bool) : (words n wide).length = size wide := by
  cases wide <;> rfl

private def returned (wide carry : Bool) : Registers :=
  ⟨if carry then size wide else size wide - 6, size wide + 12, size wide + 6⟩

/-- State immediately before the top-level RET. -/
def final (n : Nat) (wide : Bool) (x y : Felt) : Registers :=
  returned wide (decide (n ≤ x.val + y.val))

private def cell (ws : List Int) (wide carry : Bool) (x y z rc : Felt) (a : Nat) : Felt :=
  if a = 128 then rc
  else if a ≤ size wide then Felt.ofInt ((0 :: ws)[a]?.getD 0)
  else
    let saved := Felt.ofNat' (size wide + 12)
    let temp := if carry then [0, x + y, z] else if wide then [1, z, 0] else [1, rc, z]
    let frame := [128, x, y, saved, saved] ++ temp ++ [129, z, if carry then 1 else 0]
    frame[a - (size wide + 1)]?.getD 0

private def shifted (n : Nat) (z : Felt) := z + Felt.ofInt (2^128 - (n : Int))

/-- Immutable finite memory, including the explicit cell at address 128. -/
def image (c : V1.Casm) (n : Nat) (wide : Bool) (x y : Felt) : Array Felt :=
  let z := Felt.ofNat' ((x.val + y.val) % n)
  let carry := decide (n ≤ x.val + y.val)
  let rc := if carry || wide then z else shifted n z
  Array.ofFn fun a : Fin 129 => cell c.bytecode.toList wide carry x y z rc a.val

private def mem (n : Nat) (wide carry : Bool) (x y z rc : Felt) : Memory :=
  fun a => some (if a < 129 then cell (words n wide) wide carry x y z rc a else 0)

private abbrev live (wide : Bool) (s : Registers) : Prop :=
  1 ≤ s.pc ∧ s.pc < size wide ∧ s.pc ≠ size wide - 6 ∧
    s.fp = size wide + 6 ∧ s.ap ≤ size wide + 12

-- The narrow instruction headers are independent of width. Only the operand
-- comes from the immediate in the actual parameterized memory.
set_option maxRecDepth 8192

private theorem ret (n : Nat) (wide carry : Bool) (x y z rc : Felt) :
    Step (mem n wide carry x y z rc) (returned wide carry) (Automatic.exit (returned wide carry)) := by
  cases wide
  · cases carry <;> derive_ret (program 256 false)
  · cases carry <;> derive_ret (program n true)

private def entry (wide : Bool) : Registers := ⟨1, size wide + 6, size wide + 6⟩

private theorem ordinary (n : Nat) (wide : Bool) (x y : Felt) :
    let z := x + y
    let rc := if wide then z else shifted n z
    RunS (mem n wide false x y z rc) (live wide) 7 (entry wide) (returned wide false) := by
  intro z rc
  cases wide
  · derive_assertions (program 256 false)
    all_goals first | rfl | trivial
  · derive_assertions (program n true)
    all_goals first | rfl | trivial

private theorem overflow (n : Nat) (wide : Bool) (x y z : Felt)
    (limit : wide = true → n = 2^128) (wrap : z + Felt.ofInt n = x + y) :
    RunS (mem n wide true x y z z) (live wide) 8 (entry wide) (returned wide true) := by
  cases wide
  · derive_assertions (program 256 false)
    · trivial
    · rfl
    · exact congrArg some wrap
    all_goals first | rfl | trivial
  · have eq := limit rfl
    subst n
    derive_assertions (program (2^128) true)
    · rfl
    · trivial
    · exact congrArg some wrap
    all_goals first | rfl | trivial

-- The only range-check use in this fragment reads one cell via [fp-5].
-- Check all annotations, including zero-length statements at shared PCs.
private def builtin (c : Compiled) : Bool :=
  decide (c.rcBase = some (⟨.fp, -5⟩, 0) ∧ c.rcUses = 1)

/-- Check both RET locations and every annotated range-check obligation. -/
def ready (A : Annot) (wide : Bool) : Bool :=
  A.pcOf A.n == size wide && (A.comp 0).any builtin &&
    ((List.range (size wide + 1)).all fun pc =>
      Automatic.atReturn A pc == (pc == size wide || pc == size wide - 6)) &&
    (List.range A.n).all fun i => (A.comp i).all fun c =>
      builtin c || decide (c.rcBase = none ∧ c.rcUses = 0)

/-- Exact decoded bytecode, entry, return boundaries and range obligations.
Semantic acceptance and input types are checked separately. -/
def ValidLayout (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (r : Report)
    (f : SFunc) (n : Nat) (wide : Bool) : Bool :=
  decide (0 < n ∧ n ≤ 2^128 ∧ (wide = true → n = 2^128)) &&
    decide (c.bytecode.toList = words n wide) &&
    (Automatic.entryOf p cert f).any (fun e => e.val == 0) &&
    ready (annotOf p c cert {} r.envs) wide

private theorem path {A : Annot} {n k : Nat} {wide carry : Bool} {x y z rc : Felt}
    (ok : ready A wide) (bound : rc.val < 2^128)
    (run : RunS (mem n wide carry x y z rc) (live wide) k (entry wide) (returned wide carry)) :
    Automatic.Path A (mem n wide carry x y z rc) (entry wide).fp k
      (entry wide) (returned wide carry) := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨len, -⟩, rets⟩, ranges⟩ := ok
  have retPc : ∀ pc, pc ≤ size wide → (A.RetPc 1 pc ↔ pc = size wide ∨ pc = size wide - 6) :=
    fun pc hp => (retPc_iff rets (by omega)).trans (by simp)
  refine path_of run (fun u ⟨lo, hi, away, _, top⟩ => ⟨lo, by omega, top, fun h => ?_⟩)
    ((retPc _ ?_).mpr ?_) rfl ?_ ?_
  · exact ((retPc _ (Nat.le_of_lt hi)).mp h.1).elim (Nat.ne_of_lt hi) away
  iterate 3 cases wide <;> cases carry <;> decide
  intro u seen j c _ hj hc
  have g := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  simp only [hc, Option.all_some, builtin, Bool.or_eq_true, decide_eq_true_eq] at g
  rcases g with ⟨base, uses⟩ | ⟨base, _⟩
  · intro ref off hb p hp l hl v hv
    rw [base] at hb
    cases hb
    have fp : u.fp = size wide + 6 := seen.elim (·.2.2.2.1) (· ▸ rfl)
    have read : CellRef.read (mem n wide carry x y z rc) u ⟨.fp,-5⟩ = some 128 := by
      simp only [CellRef.read, CellRef.addr, Registers.base, fp]
      cases wide <;> rfl
    rw [read] at hp
    cases hp
    rw [uses] at hl
    have : l = 0 := Nat.lt_one_iff.mp hl
    subst l
    change some rc = some v at hv
    cases hv
    exact bound
  · exact unranged base

private theorem frame {A : Annot} {n k : Nat} {wide carry : Bool} {x y z rc : Felt}
    (ok : ready A wide) (bound : rc.val < 2^128)
    (run : RunS (mem n wide carry x y z rc) (live wide) k (entry wide) (returned wide carry)) :
    Frame A (mem n wide carry x y z rc) (words n wide) k (entry wide) (returned wide carry)
      [128, x, y] [129, z, if carry then 1 else 0] := by
  refine ⟨path ok bound run, loaded_code fun i hi => ?_, ?_, ?_, loaded_ret ?_, ?_, ?_, ret ..⟩
  · have h := size_eq n wide
    have bound : size wide < 128 := by cases wide <;> decide
    simp only [mem, cell, show i < 129 by omega, show ¬ i = 128 by omega, show i ≤ size wide by omega,
      ite_true, ite_false]
  · change (paramCells 3).eval _ _ = _
    cases wide <;> rfl
  · change (stackRef 3).eval _ _ = _
    cases wide <;> cases carry <;> rfl
  · cases wide <;> cases carry <;> rfl
  · cases wide <;> rfl
  · cases wide <;> rfl

private theorem image_eq {c : V1.Casm} {n : Nat} {wide : Bool} (x y : Felt)
    (eq : c.bytecode.toList = words n wide) :
    let z := Felt.ofNat' ((x.val + y.val) % n)
    let carry := decide (n ≤ x.val + y.val)
    let rc := if carry || wide then z else shifted n z
    Automatic.memoryAt (image c n wide x y) = mem n wide carry x y z rc := by
  intro z carry rc
  unfold image mem
  rw [eq]
  exact memoryAt_ofFn _ (cell (words n wide) wide carry x y z rc)

private theorem completeFrame {A : Annot} {c : V1.Casm} {n : Nat} {wide : Bool}
    (ok : ready A wide) (eq : c.bytecode.toList = words n wide)
    (fits : n ≤ 2^128) (limit : wide = true → n = 2^128)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    Frame A (Automatic.memoryAt (image c n wide x y)) c.bytecode.toList (steps n x y)
      (Automatic.start c 0 (inputs x y)) (final n wide x y) (inputs x y).flatten
      (answer n x y).flatten := by
  have len : c.bytecode.size = size wide := by
    rw [← Array.length_toList, eq, size_eq]
  have start : Automatic.start c 0 (inputs x y) = entry wide := by
    unfold Automatic.start
    rw [len]
    cases wide <;> rfl
  rw [image_eq x y eq, eq, start]
  have big : 2^128 + 2^128 < PRIME := by decide
  have sum : (x + y).val = x.val + y.val := Felt.val_add_of_lt (by omega)
  obtain ⟨small, join⟩ := Math.Unsigned.add_spec hx hy
  simp only [Math.Unsigned.addMod, decide_eq_true_eq] at small join
  let z := Felt.ofNat' ((x.val + y.val) % n)
  have residue : z.val = (x.val + y.val) % n := MathUnsigned.read_nat small (by omega)
  by_cases low : x.val + y.val < n
  · have plain : Felt.ofNat' ((x.val + y.val) % n) = x + y := by
      change z = x + y
      exact Fin.ext (by rw [residue, Nat.mod_eq_of_lt low, sum])
    have bound : (if wide then x + y else shifted n (x + y)).val < 2^128 := by
      split
      · omega
      · unfold shifted
        rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [steps, low, ite_true, final, decide_eq_false (Nat.not_le_of_lt low),
      Bool.false_or, answer, plain]
    exact frame ok bound (ordinary n wide x y)
  · have ge := Nat.le_of_not_gt low
    rw [ite_eq_left ge] at join
    have wrap : z + Felt.ofInt n = x + y := by
      apply Fin.ext
      rw [Felt.val_add, residue, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega), sum, ← join]
    simp only [steps, low, ite_false, final, decide_eq_true ge, Bool.true_or, ite_true, answer]
    exact frame ok (show z.val < 2^128 by omega) (overflow n wide x y z limit wrap)

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {r : Report} {f : SFunc}
  {n : Nat} {wide : Bool}

private theorem evidence (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    (f, some 0) ∈ p.funcs.zip cert.entries ∧ 1 + c.bytecode.size < 2^64 ∧
      Frame (annotOf p c cert {} r.envs) (Automatic.memoryAt (image c n wide x y)) c.bytecode.toList
        (steps n x y) (Automatic.start c 0 (inputs x y)) (final n wide x y)
        (inputs x y).flatten (answer n x y).flatten := by
  simp only [ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨-, fits, limit⟩, eq⟩, he⟩, shape⟩ := ok
  obtain ⟨⟨e, h⟩, _, zero⟩ := (Option.any_eq_true _ _).mp he
  change (e == 0) = true at zero
  rw [beq_iff_eq] at zero
  subst e
  refine ⟨h, ?_, completeFrame shape eq fits limit x y hx hy⟩
  rw [← Array.length_toList, eq, size_eq]
  cases wide <;> decide

/-- Construct a complete execution for every bounded operand pair. The returned
stack is read in the original frame. The count includes the final RET. -/
theorem execute (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    let m := Automatic.memoryAt (image c n wide x y)
    let s := Automatic.start c 0 (inputs x y)
    let t := final n wide x y
    Automatic.Run p c cert {} r f (inputs x y) m 1 s t ∧
      Casm.Run m (steps n x y + 1) s (Automatic.exit t) ∧
      (stackRef 3).eval m t = some (answer n x y).flatten := by
  obtain ⟨entry, bound, body⟩ := evidence ok x y hx hy
  exact ⟨body.run entry bound, Automatic.finish body.path.steps body.last, body.result⟩

/-- Package the same trace as an execution of a checked and evaluated function.
In particular, this makes Automatic.Execution.progress available at every prefix. -/
theorem execution (ok : ValidLayout p c cert r f n wide)
    (x y : Felt) (hx : x.val < n) (hy : y.val < n) :
    ∀ vs, Automatic.check p c cert {} = .ok r →
      Automatic.evaluate p {} f (inputs x y) = .ok vs →
      Automatic.Execution p c cert {} f (inputs x y) (image c n wide x y) (steps n x y)
        vs r 0 (final n wide x y) := by
  intro vs accepted evaluated
  obtain ⟨entry, bound, body⟩ := evidence ok x y hx hy
  exact body.execution entry bound accepted evaluated

end HairyCairoChecker.Source.CompiledAdd
