import HairyCairoSpec.Simulation.Pass
import HairyCairoSpec.Simulation.Casm
import HairyCairoSpec.Casm.Semantics

/-! # The CASM instance on real bytecode

A constant is compiled to one encoded instruction and run by the normative VM relation `Step`. The
memory is the prover's. `[ap] = 5; ap++` preserves the constant. `[ap] = [ap]; ap++` stands for a
hint cell without a check: its honest run is right and another accepted memory gives 6.
-/

namespace HairyCairoSpec.Simulation.ControlsCasm

open HairyCairoSpec.Source HairyCairoSpec.Casm

/-- The source is the constant 5. -/
def constant : Machine Unit Unit Empty Felt where
  State := Unit
  Choice := Unit
  admissible _ := True
  accepts _ _ _ := True
  honest _ _ _ := True
  honest_accepts := id
  start _ _ _ _ := True
  sys _ _ _ := ⟨fun _ _ _ => False, fun _ r => r = 5, fun _ h => h⟩

/-- The instruction with its check. -/
def checked : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.imm 5), true⟩
/-- The instruction that constrains nothing. -/
def free : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, 0⟩), true⟩

/-- Registers before the step. -/
def entry : Registers := ⟨0, 10, 10⟩

/-- The program at address 0, `v` in the cell at `ap`, and zero elsewhere. -/
def image (ins : Instr) (v : Felt) : Memory := fun a =>
  some (if a = 10 then v else Felt.ofInt (ins.words[a]?.getD 0))

/-- Loaded code, total memory and the entry registers. Nothing about the cell at `ap`. -/
def Enforced (ins : Instr) (w : Placed) : Prop :=
  Loaded w.mem w.base ins.words ∧ (∀ a, (w.mem a).isSome) ∧ w.base = 0 ∧ w.start = entry

/-- The result is the cell below `ap` once the instruction has run. -/
def finished (ins : Instr) (w : Placed) (s : Registers) (r : Felt) : Prop :=
  s.pc = ins.size ∧ w.mem (s.ap - 1) = some r

/-- One instruction on the VM. The honest runner writes 5. -/
def vm : Machine Instr Unit Empty Felt :=
  casmMachine (fun ins => ins.valid = true) (fun ins _ => Enforced ins)
    (fun ins _ w => Enforced ins w ∧ w.mem = image ins 5) And.left (fun _ _ _ _ => []) fun ins _ => finished ins

theorem finished_det {ins w s r r'} (h : finished ins w s r) (h' : finished ins w s r') : r = r' :=
  Option.some.inj (h.2.symm.trans h'.2)

theorem constant_ok (u : Unit) : (constant.sys () () ()).Safe u ∧
    (constant.sys () () ()).Terminates u :=
  ⟨fun _ _ _ _ h => h.1 5 rfl, .intro _ fun _ ⟨_, h⟩ => h.elim⟩

theorem defined : Defined constant.semantics () :=
  Machine.defined_of_ok ⟨()⟩ trivial (fun _ => ⟨(), trivial⟩) (fun _ _ _ => ⟨(), trivial⟩)
    fun _ _ s _ _ => constant_ok s

theorem loaded_checked (v) : Enforced checked ⟨image checked v, 0, entry⟩ := by
  refine ⟨fun k h => ?_, fun _ => rfl, rfl, rfl⟩
  match k, h with
  | 0, _ => rfl
  | 1, _ => rfl

theorem loaded_free (v) : Enforced free ⟨image free v, 0, entry⟩ := by
  refine ⟨fun k h => ?_, fun _ => rfl, rfl, rfl⟩
  match k, h with
  | 0, _ => rfl

theorem step_checked : Step (image checked 5) entry ⟨2, 11, 10⟩ :=
  Step.mk (w := Felt.ofInt checked.words[0]) (i := checked.repr.1) (o := ⟨5, 0, 5, some 5⟩)
    (dstA := 10) (op0A := 9) (op1A := 1) rfl rfl trivial rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem step_free (v : Felt) : Step (image free v) entry ⟨1, 11, 10⟩ :=
  Step.mk (w := Felt.ofInt free.words[0]) (i := free.repr.1) (o := ⟨v, 0, v, some v⟩)
    (dstA := 10) (op0A := 9) (op1A := 10) rfl rfl trivial rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem run_checked {w : Placed} (m : w.mem = image checked 5) :
    (vm.sys checked () w).Completes 1 entry ⟨[], 5⟩ := by
  refine ⟨⟨2, 11, 10⟩, .one ⟨?_, rfl, m ▸ step_checked⟩, rfl, by rw [m]; rfl⟩
  rintro r ⟨h, _⟩; cases h

theorem run_free (v : Felt) :
    (vm.sys free () ⟨image free v, 0, entry⟩).Completes 1 entry ⟨[], v⟩ := by
  refine ⟨⟨1, 11, 10⟩, .one ⟨?_, rfl, step_free v⟩, rfl, rfl⟩
  rintro r ⟨h, _⟩; cases h

/-- Every accepted memory, whatever a hint wrote, gives 5. -/
theorem up : Reflection constant vm () checked (fun _ _ : Unit => False)
    (fun _ _ w _ y _ => Enforced checked w ∧ y = entry) where
  init := by rintro i w y h rfl; exact ⟨(), (), (), trivial, trivial, h, h.2.2.2⟩
  diagram := by
    rintro i v w - y x n ⟨tr, r⟩ ⟨⟨⟨code, _, base, _⟩, rfl⟩, _⟩ ⟨t, p, f⟩
    cases tr with
    | cons e => exact e.elim
    | nil =>
      rw [base] at code
      suffices r = 5 from .inl ⟨0, x, .refl x, this⟩
      dsimp only at p f
      generalize ([] : List Empty) = es at p
      cases p with
      | refl => exact absurd f.1 (by decide)
      | cons a p =>
        obtain ⟨⟨c, cell, value⟩, pc, ap, _⟩ :=
          Instr.sem_of_step (ins := checked) (by decide) code a.2.2
        cases value
        rename_i u _ _
        have done : finished checked w u 5 := by
          refine ⟨pc.trans rfl, ?_⟩
          rw [ap]; exact cell
        cases p with
        | refl => exact finished_det f done
        | cons a' _ => exact (a'.1 _ done).elim

theorem forward (v : Unit) (w : Placed) :
    Matches (constant.sys () () v) (vm.sys checked () w)
      (fun (_ : Unit) _ y => w.mem = image checked 5 ∧ y = entry) (fun _ _ => False) := by
  rintro - x y n ⟨tr, r⟩ ⟨m, rfl⟩ ⟨t, _, rfl⟩
  cases tr with
  | cons e => exact e.elim
  | nil => exact .inl ⟨1, run_checked m⟩

/-- The honest run. `Step.det` supplies `settles`. -/
theorem down : Realization constant vm () checked (fun _ _ : Unit => False)
    (fun _ _ w _ _ y => w.mem = image checked 5 ∧ y = entry) where
  prepare _ _ _ _ _ :=
    ⟨⟨image checked 5, 0, entry⟩, entry, (), ⟨loaded_checked 5, rfl⟩, rfl, rfl, rfl⟩
  diagram _ v w := forward v w
  starts _ w _ := ⟨w.start, rfl⟩
  settles := by
    rintro i w y ⟨h, m⟩ rfl
    exact settles_of_determinate (S := constant) (T := vm) (v := ()) (x := ()) (k := ()) defined
      noOrder trivial trivial ⟨m, h.2.2.2⟩ (forward () w) (casm_determinate finished_det)

theorem preserved : Preserves constant.semantics vm.semantics () checked :=
  preserves defined (show checked.valid = true by decide) (constant.settled_of_closed _ fun _ _ => id)
    (up.reflect noOrder defined) noOrder down

/-- The honest run of the unchecked instruction gives the right answer. -/
theorem free_honest : vm.semantics.honest free () (some ⟨[], 5⟩) :=
  ⟨⟨image free 5, 0, entry⟩, entry, 1, ⟨loaded_free 5, rfl⟩, rfl, run_free 5⟩

/-- `Step.det` holds for each memory and does not relate two memories: the same bytecode has an
accepted run returning 6. -/
theorem free_refuted : ¬ Preserves constant.semantics vm.semantics () free := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, bad⟩ := h.reflect () ⟨[], 6⟩
    ⟨⟨image free 6, 0, entry⟩, entry, 1, loaded_free 6, rfl, run_free 6⟩
  exact absurd (show (6 : Felt) = 5 from bad) (by decide)

end HairyCairoSpec.Simulation.ControlsCasm
