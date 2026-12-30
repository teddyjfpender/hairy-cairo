import HairyCairoChecker.Starknet.OsTrace

/-! # Replay before filling any output cells

A successful executable CPU check is stable under extending the sparse
memory. In particular, the defaults in the Blake word decoder are never
used for a successful instruction. Check the original bytes once and use
the very same register trace in the completed segment proofs.
-/

namespace HairyCairoChecker.V1.OsTraceExtension

open HairyCairoSpec HairyCairoSpec.Casm Traced

variable {m m' : Memory} {s t : Registers}

private theorem words {n : Nat} {ws : Vector Blake.Word n} {p : Felt}
    (le : m.Le m') (ok : wordsB m p ws = true) : wordsB m' p ws = true := by
  apply List.all_eq_true.mpr
  intro i mem
  obtain ⟨v, found, eq⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp ok i mem)
  exact (Option.any_eq_true _ _).mpr ⟨v, le _ _ found, eq⟩

private theorem readWords {n : Nat} {ws : Vector Blake.Word n} {p : Felt}
    (le : m.Le m') (ok : wordsB m p ws = true) : wordsAt m' p n = wordsAt m p n := by
  apply Vector.ext
  intro i lt₁
  obtain ⟨v, found, _⟩ := (Option.any_eq_true _ _).mp
    (List.all_eq_true.mp ok ⟨i,lt₁⟩ (List.mem_finRange _))
  simp only [wordsAt, Vector.getElem_ofFn, le _ _ found, found]

private theorem blake {last : Bool} {state message count output : Felt}
    (le : m.Le m') (ok : blakeB m last state message count output = true) :
    blakeB m' last state message count output = true := by
  simp only [blakeB, Bool.and_eq_true] at ok ⊢
  rw [readWords le ok.1.1.1, readWords le ok.1.1.2]
  exact ⟨⟨⟨words le ok.1.1.1, words le ok.1.1.2⟩, ok.1.2⟩, words le ok.2⟩

private theorem blakeStep {i : Instruction} {o : Casm.Operands} {last : Bool}
    (le : m.Le m') (ok : blakeStepB m i s o last = true) :
    blakeStepB m' i s o last = true := by
  simp only [blakeStepB, Bool.and_eq_true, Option.any_eq_true] at ok ⊢
  obtain ⟨static, p, hp, reads⟩ := ok
  exact ⟨static, p, le _ _ hp, blake le reads⟩

private theorem extension {i : Instruction} {o : Casm.Operands}
    (le : m.Le m') (ok : extensionB m i s o = true) : extensionB m' i s o = true := by
  cases e : i.opcodeExtension <;> simp only [extensionB, e] at ok ⊢
  case blake2s => exact blakeStep le ok
  case blake2sFinalize => exact blakeStep le ok
  all_goals exact ok

private theorem fetch {i : Instruction} {o : Casm.Operands}
    (le : m.Le m') (ok : fetchAt m s = some (i,o)) : fetchAt m' s = some (i,o) := by
  simp only [fetchAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨w, hw, j, hj, d, hd, x, hx, a, ha, y, hy, b, hb, z, hz, eq⟩ := ok
  exact ⟨w, le _ _ hw, j, hj, d, hd, x, le _ _ hx, a, ha, y, le _ _ hy, b, hb, z, le _ _ hz, eq⟩

/-- The executable check still accepts the exact same instruction and
register transition, for every supported opcode extension. -/
theorem step (le : m.Le m') (ok : stepB m s t = true) : stepB m' s t = true := by
  unfold stepB at ok ⊢
  obtain ⟨⟨i,o⟩, read, checks⟩ := (Option.any_eq_true _ _).mp ok
  refine (Option.any_eq_true _ _).mpr ⟨(i,o), fetch le read, ?_⟩
  simp only [Bool.and_eq_true] at checks ⊢
  obtain ⟨⟨⟨⟨ext, op⟩, pc⟩, ap⟩, fp⟩ := checks
  exact ⟨⟨⟨⟨extension le ext, op⟩, pc⟩, ap⟩, fp⟩

/-- A successful sparse check supplies the CPU premise of the completed
call theorem without a second execution or a second trace input. -/
theorem replay {tr : Nat → Registers} {i n : Nat} (le : m.Le m')
    (ok : OsTrace.mismatch m tr i n = none) : OsTrace.mismatch m' tr i n = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [OsTrace.mismatch] at ok ⊢
    split at ok
    · rename_i one
      rw [ite_eq_left (step le one)]
      exact ih ok
    · contradiction

end HairyCairoChecker.V1.OsTraceExtension
