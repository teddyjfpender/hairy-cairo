import HairyCairoSpec.Casm.Access
import HairyCairoSpec.Casm.Deterministic
import HairyCairoSpec.Refine.Dynamic
import HairyCairoSpec.Casm.Semantics

/-!
# From a proved trace to an accepted run

The proof system gives a total memory and a trace of fixed length whose last state is at the
final program counter. `EndToEnd.Accepts` stops at the first arrival there. With a self-loop at
that address the two agree (`Run.arrives`). Partial memories, as in earlier theorems and in the
VM, extend to total ones without changing the run (`RunS.fill`).
-/

namespace HairyCairoSpec.Casm

/-- Give every unset cell the value zero. -/
def Memory.fill (mem : Memory) : Memory := fun a => some ((mem a).getD 0)

theorem Memory.fill_le (mem : Memory) : mem.Le mem.fill := by
  intro a v h
  simp [fill, h]

theorem Memory.fill_total (mem : Memory) (a : Nat) : (mem.fill a).isSome := rfl

/-- The same run in a larger memory. -/
theorem RunS.extend {big small : Memory} (le : small.Le big) {inside : Registers → Prop}
    {n : Nat} {s t : Registers} (h : RunS small inside n s t) : RunS big inside n s t := by
  induction h with
  | done s => exact .done s
  | step q st _ ih => exact .step q (st.mono le) ih

/-- Total memory is no restriction: every partial run is a run of a total memory. -/
theorem RunS.fill {mem : Memory} {inside : Registers → Prop} {n : Nat} {s t : Registers}
    (h : RunS mem inside n s t) : RunS mem.fill inside n s t :=
  h.extend mem.fill_le

/-- The first arrival at an address is unique in a fixed memory. -/
theorem RunS.arrival_unique {mem : Memory} {halt n m : Nat} {s t u : Registers}
    (h : RunS mem (fun x => x.pc ≠ halt) n s t) (at_ : t.pc = halt)
    (g : RunS mem (fun x => x.pc ≠ halt) m s u) (at_' : u.pc = halt) : n = m ∧ t = u := by
  induction h generalizing m with
  | done s =>
    cases g with
    | done => exact ⟨rfl, rfl⟩
    | step q => exact (q at_).elim
  | step q st _ ih =>
    cases g with
    | done => exact (q at_').elim
    | step _ st' rest =>
      cases st.det st'
      obtain ⟨rfl, rfl⟩ := ih at_ rest
      exact ⟨rfl, rfl⟩

/-- `jmp rel 0`, the usual padding of a finished trace. -/
def spin : Instr := ⟨.jump (.imm 0) true, false⟩

/-- The padding instruction does not move. -/
theorem spin_stays {mem : Memory} {s t : Registers} (small : s.pc < PRIME)
    (h : Loaded mem s.pc spin.words) (st : Step mem s t) : t = s := by
  obtain ⟨v, value, pc, ap, fp⟩ := Instr.sem_of_step (ins := spin) rfl h st
  cases value
  have zero : (Felt.ofInt 0).val = 0 := by decide
  cases s
  cases t
  simp only [jumpTarget, zero, spin, incApBy] at pc ap fp small
  simp_all [Nat.mod_eq_of_lt]

/-- A trace that ends at a padded address is a run up to its first arrival, with the same final
registers and at most as many steps. Longer padding adds no behaviour. -/
theorem Run.arrives {mem : Memory} {halt n : Nat} {s t : Registers} (small : halt < PRIME)
    (pad : Loaded mem halt spin.words) (h : Run mem n s t) (last : t.pc = halt) :
    ∃ k, k ≤ n ∧ RunS mem (fun x => x.pc ≠ halt) k s t := by
  induction h with
  | refl s => exact ⟨0, Nat.le_refl _, .done s⟩
  | @step n s u t st rest ih =>
    obtain ⟨k, le, run⟩ := ih last
    by_cases at_halt : s.pc = halt
    · have same := spin_stays (at_halt ▸ small) (at_halt ▸ pad) st
      exact ⟨k, Nat.le_succ_of_le le, same ▸ run⟩
    · exact ⟨k + 1, Nat.succ_le_succ le, .step at_halt st run⟩

/-! ## Where `Step` is stricter than the machine

The AIR works with field addresses and leaves some malformed instructions unconstrained. `Step`
has no transition in these cases, so a run using one is outside every theorem about `Step`.
`Air/Bridge` states the exact conditions for one step, and `Air/Code` proves them along every run of
checked code. -/

/-- An offset below address zero has no meaning here. The AIR reads cell `PRIME - 1`. -/
theorem addr_below : addr 3 (-4) = none := rfl

/-- A jump without a defined result has no successor here. -/
theorem jump_undefined {i : Instruction} {s : Registers} {o : Operands}
    (jump : i.pcUpdate = .jump) (undefined : o.res = none) : nextPc i s o = none := by
  simp [nextPc, jump, undefined]

end HairyCairoSpec.Casm
