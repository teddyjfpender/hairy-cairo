import HairyCairoSpec.Math.Jump
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.MathUnsigned

/-! # Exact machine effects and realizability at the actual jump address -/

namespace HairyCairoSpec.Refine.MathJump

open HairyCairoSpec.Math.Jump MathUnsigned Casm Sierra

/-- One branch without cells. -/
def answer : Answer := ⟨0, []⟩

theorem exact_result : Exact nothing [] answer :=
  ⟨rfl, by decide, ⟨rfl, rfl, rfl⟩, nothing_det⟩

/-- The two code words, one step, no implicit stack effects. -/
def fragment (offset : Int) : Compiled :=
  ⟨[⟨.jump (.imm offset) true, false⟩], [⟨.jump 0 offset, 0, 1, []⟩], 0, none⟩

/-- Include PC, AP, FP and number of instructions in the observation. -/
def observed (t : Registers) (steps : Nat) := (t.pc,t.ap,t.fp,steps)

variable {c : Compiled} {mem : Memory} {s t : Registers} {n pc target : Nat} {offset : Int}

theorem built_eq (built : jumpImpl offset [] = some c) : c = fragment offset :=
  (Option.some.inj built).symm

/-- Any exit must agree with the independent mathematical effect. -/
theorem exited (built : jumpImpl offset [] = some c)
    (setting : c.Setting nothing [] mem s [])
    (run : RunIn mem (InRange s.pc c.size) n s t) (out : ¬ InRange s.pc c.size t.pc) :
    c.Outcome nothing mem s t n [] 0 [] ∧
      observed t n = transfer PRIME s.pc s.ap s.fp offset := by
  obtain ⟨b, ys, result⟩ := jumpImpl_sound built mem s t n [] setting run out
  have rel : nothing.rel b [] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, _, rfl⟩ := rel
  refine ⟨result, ?_⟩
  obtain ⟨br, atBranch, pc, ap, fp, steps, _, _⟩ := result
  rw [built_eq built] at atBranch
  cases atBranch
  change t.pc = (s.pc + 0 + (Felt.ofInt offset).val) % PRIME at pc
  change t.ap = s.ap + 0 at ap
  change n = 1 at steps
  simp only [observed, transfer, destination, ap, fp, pc, steps, Felt.val_ofInt, Nat.add_zero]

/-- Valid addresses with the destination outside both words. -/
def Placed (pc target : Nat) : Prop :=
  pc + 2 ≤ 2^64 ∧ target < 2^64 ∧ (target < pc ∨ pc+2 ≤ target)

instance (a b : Nat) : Decidable (Placed a b) := by
  unfold Placed
  infer_instance

theorem reaches (h : Placed pc target) :
    (pc + (Felt.ofInt ((target : Int) - pc)).val) % PRIME = target := by
  rw [Felt.val_ofInt]
  have top : 2^64 < PRIME := by decide
  unfold Placed at h
  exact lands (by omega) (by omega)

/-- A loaded jump has a real successor on the same memory. Neither
the unused operand at FP-1 nor the destination needs a chosen value. -/
theorem forward (placed : Placed s.pc target) (fp : 0 < s.fp)
    (built : jumpImpl ((target : Int) - s.pc) [] = some c)
    (setting : c.Setting nothing [] mem s []) :
    RunIn mem (InRange s.pc c.size) 1 s {s with pc := target} ∧
      ¬ InRange s.pc c.size target := by
  obtain ⟨v, read⟩ := Option.isSome_iff_exists.mp (setting.total (s.fp-1))
  have addrPrev : addr s.fp (-1) = some (s.fp-1) := by
    rw [addr_eq (by omega)]
    congr 1
    omega
  rw [built_eq built] at setting ⊢
  have size : (fragment ((target : Int)-s.pc)).size = 2 := rfl
  rw [size]
  refine ⟨.step ⟨Nat.le_refl _, by omega⟩ ?_ (.done _), ?_⟩
  · let d := (target : Int) - s.pc
    refine Step.mk (w := Felt.ofInt (wordsOf (fragment 1).code)[0])
      (i := (fragment 1).code[0].repr.1)
      (o := ⟨v, v, Felt.ofInt d, some (Felt.ofInt d)⟩)
      (dstA := s.fp-1) (op0A := s.fp-1) (op1A := s.pc+1)
      (setting.loaded 0 (show 0 < 2 by decide)) rfl trivial addrPrev addrPrev read read
      ?_ (setting.loaded 1 (show 1 < 2 by decide)) rfl trivial ?_ rfl rfl
    · change addr s.pc 1 = some (s.pc + 1)
      exact addr_pc_one s.pc
    · change some ((s.pc + (Felt.ofInt d).val) % PRIME) = some target
      exact congrArg some (reaches placed)
  · unfold Placed at placed
    intro within
    exact (by have := within.1; have := within.2; omega)

/-- Use this relocation in the original address space, with immutable
memory and an ordinary stack frame. -/
def Realized (pc target : Nat) : Prop :=
  let s : Registers := ⟨pc,12,10⟩
  let t : Registers := ⟨target,12,10⟩
  ∃ c mem, jumpImpl ((target : Int) - pc) [] = some c ∧
    c.Setting nothing [] mem s [] ∧ RunIn mem (InRange pc c.size) 1 s t ∧
    ¬ InRange pc c.size target ∧ c.Outcome nothing mem s t 1 [] 0 [] ∧
    observed t 1 = transfer PRIME pc 12 10 ((target : Int) - pc)

theorem realized (h : Placed pc target) : Realized pc target := by
  let d := (target : Int) - pc
  let c := fragment d
  let s : Registers := ⟨pc,12,10⟩
  let mem : Memory := fun a => some (Felt.ofInt ((wordsOf c.code)[a - pc]?.getD 0))
  have built : jumpImpl d [] = some c := rfl
  have ready : c.Setting nothing [] mem s [] := by
    refine ⟨?_, Nat.lt_of_lt_of_le (show pc < pc+2 by omega) h.1, show 12 < 2^64 by decide, ?_, rfl, rfl, ?_, fun _ => rfl⟩
    · intro i hi
      simp [mem, s, List.getElem?_eq_getElem hi]
    · intro br hb
      cases List.mem_singleton.mp hb
      change ¬ InRange pc 2 ((pc + 0 + (Felt.ofInt d).val) % PRIME)
      rw [Nat.add_zero, reaches h]
      intro inv
      have := inv.1
      have := inv.2
      unfold Placed at h
      omega
    · simp [RcHyp,c,fragment]
  obtain ⟨run, exit⟩ := forward (s := s) h (show 0 < 10 by decide) built ready
  exact ⟨c, mem, built, ready, run, exit, exited built ready run exit⟩

end HairyCairoSpec.Refine.MathJump
