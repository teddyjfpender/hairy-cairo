import HairyCairoSpec.EndToEnd.Enabled
import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.LocalWitness

/-! # Running the code of a libfunc

`Follow` says what every run of a fragment does. Here is the other direction: a memory in which the
equations hold, and in which the tested cells select a path, has a run along that path. As there,
all cells are named from the entry, and the instructions disappear from the proof one by one.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem Check.back_emit (q : Check) (d : Nat) :
    (⟨(q.lhs.shift d).back d, (adjust d q.rhs).back d, q.inc⟩ : Check) = q := by
  rcases q with ⟨a, r, inc⟩
  cases r with
  | binOp op a b => cases b <;> simp only [adjust, ResOperand.back, DerefOrImm.shift,
      DerefOrImm.back, CellRef.back_shift]
  | _ => simp only [adjust, ResOperand.back, CellRef.back_shift]

/-- The rest `code` of a fragment of `size` words lies at word `pc` and can be executed there. -/
structure Ready (mem : Memory) (s : Registers) (size pc : Nat) (code : List Instr) : Prop where
  /-- The code reaches the end of the fragment. -/
  ends : pc + codeSize code = size
  /-- Every instruction has an encoding. -/
  valid : code.all Instr.valid = true
  /-- The words of the code are in memory. -/
  loaded : Loaded mem (s.pc + pc) (wordsOf code)
  /-- Every cell has a value. -/
  total : ∀ a, (mem a).isSome
  /-- The two cells below `fp` exist. -/
  frame : 1 ≤ s.fp
  /-- Offsets in the fragment do not wrap. -/
  small : s.pc + size < 2 ^ 64

/-- From word `pc`, with `ap` moved by `d`, the machine has a run through `code` that leaves the
fragment. -/
def CanRun (mem : Memory) (s : Registers) (size pc d : Nat) (code : List Instr) : Prop :=
  Ready mem s size pc code → ∃ t n, RunIn mem (InRange s.pc size) n ⟨s.pc + pc, s.ap + d, s.fp⟩ t ∧
    ¬ InRange s.pc size t.pc

/-- Every exit target used for a standalone execution lies behind the code. -/
theorem behind {size T : Nat} (short : size ≤ 64)
    (far : (decide (64 ≤ T) && decide (T < 2 ^ 32)) = true := by rfl) :
    (decide (size ≤ T) && decide (T < 2 ^ 32)) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at far ⊢
  omega

/-- A jump to a word `T` behind the fragment is an exit. -/
theorem Exit.outside {base size j T : Nat} (small : base + size < 2 ^ 64)
    (behind : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true) :
    ¬ InRange base size ((Exit.jump j (T - j)).pc base size) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at behind
  have eq : (base + j + (Felt.ofInt (T - j)).val) % PRIME = base + T := by
    rw [Felt.val_ofInt, PRIME_eq]
    omega
  rw [Exit.pc, eq]
  exact fun inside => by have := inside.2; omega

namespace CanRun

variable {mem : Memory} {s : Registers} {size pc d : Nat} {inc : Bool} {rest : List Instr}

/-- One instruction, to the state `t`. -/
private theorem step {i : Instr} {t : Registers} (plain : i.plain = true)
    (sem : ∀ here : Registers, here.pc = s.pc + pc → here.ap = s.ap + d → here.fp = s.fp →
      i.Sem mem here t)
    (next : Ready mem s size (pc + i.size) rest →
      ∃ u n, RunIn mem (InRange s.pc size) n t u ∧ ¬ InRange s.pc size u.pc) :
    CanRun mem s size pc d (i :: rest) := by
  rintro ⟨ends, valid, loaded, total, frame, small⟩
  simp only [List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨here, more⟩ := loaded_cons.mp loaded
  have := i.size_pos
  rw [codeSize_cons] at ends
  obtain ⟨u, n, run, out⟩ :=
    next ⟨by omega, valid.2, by rwa [← Nat.add_assoc], total, frame, small⟩
  exact ⟨u, n + 1, .step ⟨by dsimp only; omega, by dsimp only; omega⟩
    (Instr.step_of_sem valid.1 here plain total frame (sem _ rfl rfl rfl)) run, out⟩

/-- The end of the code. -/
theorem fall : CanRun mem s size pc d [] := by
  rintro ⟨rfl, -⟩
  exact ⟨_, 0, .done _, fun inside => Nat.lt_irrefl _ inside.2⟩

/-- An assertion that holds. -/
theorem assert {a : CellRef} {r : ResOperand} (holds : Check.Holds mem s ⟨a.back d, r.back d, inc⟩)
    (next : CanRun mem s size (pc + Instr.size ⟨.assertEq a r, inc⟩) (d + incApBy inc) rest) :
    CanRun mem s size pc d (⟨.assertEq a r, inc⟩ :: rest) := by
  obtain ⟨x, hx, hr⟩ := holds
  refine step rfl (t := ⟨s.pc + (pc + _), s.ap + (d + _), s.fp⟩)
    (fun here hp ha hf => ⟨⟨x, ?_, ?_⟩, ?_, ?_, hf.symm⟩) next
  · exact (CellRef.read_back ha hf a).symm.trans hx
  · exact (ResOperand.eval_back ha hf r).symm.trans hr
  · rw [hp, Nat.add_assoc]
  · rw [ha, Nat.add_assoc]

/-- A block of assertions that hold. -/
theorem block (qs : Checks) (holds : qs.Holds mem s)
    (next : CanRun mem s size (pc + codeSize (qs.emit d)) (d + apIncs (qs.emit d)) rest) :
    CanRun mem s size pc d (qs.emit d ++ rest) := by
  induction qs generalizing pc d with
  | nil => exact next
  | cons q qs ih =>
    refine assert ((Check.back_emit q d).symm ▸ holds.1) (ih holds.2 ?_)
    simp only [Checks.emit, codeSize_cons, apIncs, List.map_cons, List.sum_cons] at next
    simpa only [Check.emit, Nat.add_assoc, apIncs] using next

/-- `block` at the end of the code. -/
theorem last (qs : Checks) (holds : qs.Holds mem s) : CanRun mem s size pc d (qs.emit d) := by
  simpa only [List.append_nil] using block qs holds (rest := []) fall

/-- An assertion before `ap` has moved. -/
theorem first (q : Check) (holds : q.Holds mem s)
    (next : CanRun mem s size (pc + Instr.size ⟨.assertEq q.lhs q.rhs, q.inc⟩) (incApBy q.inc) rest) :
    CanRun mem s size pc 0 (⟨.assertEq q.lhs q.rhs, q.inc⟩ :: rest) :=
  .assert ((Check.back_zero q).symm ▸ holds) (by rwa [Nat.zero_add])

/-- A test of a cell that is zero. -/
theorem zero {a : CellRef} {k : Int} (read : a.read mem s = some 0)
    (next : CanRun mem s size (pc + 2) (d + incApBy inc) rest) :
    CanRun mem s size pc d (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) :=
  step rfl (t := ⟨s.pc + (pc + 2), s.ap + (d + _), s.fp⟩)
    (fun _ hp ha hf => ⟨0, (CellRef.read_shift ha hf a).trans read,
      fun _ => by rw [hp, Nat.add_assoc]; rfl, fun nz => (nz rfl).elim, by rw [ha, Nat.add_assoc], hf.symm⟩) next

/-- What is ready stays ready behind a prefix. -/
private theorem ahead {pre dest : List Instr} (ready : Ready mem s size pc (pre ++ dest)) :
    Ready mem s size (pc + codeSize pre) dest := by
  obtain ⟨ends, valid, loaded, total, frame, small⟩ := ready
  rw [size_append] at ends
  rw [List.all_append, Bool.and_eq_true] at valid
  exact ⟨by omega, valid.2, Nat.add_assoc .. ▸ (loaded_appendCode.mp loaded).2, total, frame, small⟩

/-- The target of a jump over `pre`. -/
private theorem target {pre dest : List Instr} {k : Int} {here : Nat} (at_ : here = s.pc + pc)
    (far : k = (2 + codeSize pre : Nat)) (ready : Ready mem s size (pc + 2) (pre ++ dest)) :
    s.pc + (pc + 2 + codeSize pre) = (here + (Felt.ofInt k).val) % PRIME := by
  have := (ahead ready).ends
  have := ready.small
  have big : 2 ^ 66 < PRIME := by decide
  rw [far, Felt.ofInt_natCast, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A test of a cell that is not zero jumps over the instructions `pre`. -/
theorem skipOver {pre dest : List Instr} {a : CellRef} {k : Int} {x : Felt}
    (read : a.read mem s = some x) (nz : x ≠ 0) (far : k = (2 + codeSize pre : Nat))
    (next : CanRun mem s size (pc + 2 + codeSize pre) (d + incApBy inc) dest) :
    CanRun mem s size pc d (⟨.jnz (.imm k) (a.shift d), inc⟩ :: (pre ++ dest)) := by
  intro ready
  have after : Ready mem s size (pc + 2) (pre ++ dest) := ahead (pre := [_]) ready
  revert ready
  exact step rfl (t := ⟨s.pc + (pc + 2 + _), s.ap + (d + _), s.fp⟩)
    (fun _ hp ha hf => ⟨x, (CellRef.read_shift ha hf a).trans read, fun z => (nz z).elim,
      fun _ => ⟨_, rfl, target hp far after⟩, by dsimp only; omega, hf.symm⟩)
    fun ready => next (ahead ready)

/-- A jump over the instructions `pre`. -/
theorem jumpOver {pre dest : List Instr} {k : Int} (far : k = (2 + codeSize pre : Nat))
    (next : CanRun mem s size (pc + 2 + codeSize pre) (d + incApBy inc) dest) :
    CanRun mem s size pc d (⟨.jump (.imm k) true, inc⟩ :: (pre ++ dest)) := by
  intro ready
  have after : Ready mem s size (pc + 2) (pre ++ dest) := ahead (pre := [_]) ready
  revert ready
  exact step rfl (t := ⟨s.pc + (pc + 2 + _), s.ap + (d + _), s.fp⟩)
    (fun _ hp ha hf => ⟨_, rfl, target hp far after, by dsimp only; omega, hf.symm⟩)
    fun ready => next (ahead ready)

/-- A test of a cell that is not zero jumps over the next `m` instructions. -/
theorem skip (m : Nat) {a : CellRef} {k : Int} {x : Felt} (read : a.read mem s = some x) (nz : x ≠ 0)
    (next : CanRun mem s size (pc + 2 + codeSize (rest.take m)) (d + incApBy inc) (rest.drop m))
    (far : k = (2 + codeSize (rest.take m) : Nat) := by rfl) :
    CanRun mem s size pc d (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) := by
  simpa only [List.take_append_drop] using skipOver read nz far next

/-- `zero` and `skipOver` before `ap` has moved. -/
theorem test {pre dest : List Instr} {a : CellRef} {k : Int} (far : k = (2 + codeSize pre : Nat))
    (next : (a.read mem s = some 0 ∧ CanRun mem s size (pc + 2) (incApBy inc) (pre ++ dest)) ∨
      ∃ x, a.read mem s = some x ∧ x ≠ 0 ∧
        CanRun mem s size (pc + 2 + codeSize pre) (incApBy inc) dest) :
    CanRun mem s size pc 0 (⟨.jnz (.imm k) a, inc⟩ :: (pre ++ dest)) := by
  rw [show a = a.shift 0 by rcases a with ⟨_ | _, _⟩ <;> simp [CellRef.shift]]
  rcases next with ⟨read, next⟩ | ⟨x, read, nz, next⟩
  · exact zero read (by rwa [Nat.zero_add])
  · exact skipOver read nz far (by rwa [Nat.zero_add])

/-- A jump out of the fragment, to word `T` of it. -/
theorem leave (T : Nat) {k : Int} (far : k = (T : Int) - (pc : Int) := by rfl)
    (outside : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true := by rfl) :
    CanRun mem s size pc d (⟨.jump (.imm k) true, inc⟩ :: rest) := by
  intro ready
  have out := Exit.outside (j := pc) ready.small outside
  revert ready
  subst far
  exact step rfl (t := ⟨(Exit.jump pc (T - pc)).pc s.pc size, s.ap + (d + incApBy inc), s.fp⟩)
    (fun _ hp ha hf => ⟨_, rfl, by rw [hp]; rfl, by rw [ha, Nat.add_assoc], hf.symm⟩)
    fun _ => ⟨_, 0, .done _, out⟩

/-- A test that leaves the fragment, to word `T` of it. -/
theorem testLeave (T : Nat) {a : CellRef} {k : Int} {x : Felt} (read : a.read mem s = some x)
    (nz : x ≠ 0) (far : k = (T : Int) - (pc : Int) := by rfl)
    (outside : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true := by rfl) :
    CanRun mem s size pc d (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) := by
  intro ready
  have out := Exit.outside (j := pc) ready.small outside
  revert ready
  subst far
  exact step rfl (t := ⟨(Exit.jump pc (T - pc)).pc s.pc size, s.ap + (d + incApBy inc), s.fp⟩)
    (fun _ hp ha hf => ⟨x, (CellRef.read_shift ha hf a).trans read, fun z => (nz z).elim,
      fun _ => ⟨_, rfl, by rw [hp]; rfl⟩, by rw [ha, Nat.add_assoc], hf.symm⟩)
    fun _ => ⟨_, 0, .done _, out⟩

end CanRun

/-- A cell of the local frame that equals its range-check cell. -/
theorem LocalWitness.checkedAt {code : List Instr} {cells checks : List Felt} {s : Registers}
    {c rc : CellRef} {k : Nat} {v : Felt} {inc : Bool}
    (p : rc.read (image code cells checks) s = some pointer)
    (cell : c.read (image code cells checks) s = some v) (check : checks[k]?.getD 0 = v) :
    (atPtr c rc k inc).Holds (image code cells checks) s := by
  refine ⟨v, cell, ?_⟩
  have base : pointer.val = 128 := by decide
  simp only [atPtr, ResOperand.eval, p, Option.bind_some, base]
  rw [addr_eq (by omega)]
  simp only [Option.bind_some, image, show ((128 : Nat) + (k : Int)).toNat = 128 + k by omega,
    show ¬128 + k < 64 by omega, show ¬128 + k < 128 by omega, ite_false, Nat.add_sub_cancel_left, check]

/-- `checkedAt` for the pointer at `fp` of the standalone frame. -/
theorem LocalWitness.checked {code : List Instr} {cells checks : List Felt} {c : CellRef} {k : Nat}
    {v : Felt} {inc : Bool} (cell : c.read (image code cells checks) start = some v)
    (check : checks[k]?.getD 0 = v) :
    (atPtr c ⟨.fp, 0⟩ k inc).Holds (image code cells checks) start :=
  checkedAt rfl cell check

theorem wordsOf_length (code : List Instr) : (wordsOf code).length = codeSize code := by
  induction code with
  | nil => rfl
  | cons i is ih => simp [wordsOf, codeSize_cons, Instr.words_length, ← ih]

/-- No instruction occupies more than two words. -/
theorem codeSize_le (code : List Instr) : codeSize code ≤ 2 * code.length := by
  induction code with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have := i.size_le
    rw [codeSize_cons, List.length_cons]
    omega

theorem size_short {code : List Instr} (short : decide (code.length ≤ 32) = true) :
    codeSize code ≤ 64 :=
  Nat.le_trans (codeSize_le code) (Nat.mul_le_mul_left 2 (of_decide_eq_true short))

/-- The exit lies behind a fragment of `size` words at address 0. -/
def Exit.leaves (size : Nat) (e : Exit) : Bool := decide (size ≤ e.pc 0 size)

theorem Exit.leaves_jump {size j T : Nat} (short : size ≤ 64)
    (behind : (decide (size ≤ T) && decide (T < 2 ^ 32)) = true) :
    (Exit.jump j (T - j)).leaves size = true := by
  have out := Exit.outside (base := 0) (j := j) (by omega) behind
  exact decide_eq_true (Nat.le_of_not_lt fun lt => out ⟨Nat.zero_le _, by rwa [Nat.zero_add]⟩)

theorem Exit.leaves_all {bs : List BranchImpl} {size : Nat}
    (h : bs.all (·.exit.leaves size) = true) :
    ∀ br ∈ bs, ¬ InRange 0 size (br.exit.pc 0 size) := fun br hbr inside =>
  Nat.not_le_of_lt inside.2 (by
    rw [Nat.zero_add]
    exact of_decide_eq_true (List.all_eq_true.mp h br hbr))

open LocalWitness in
/-- A standalone execution in a local frame: values for the temporaries and the range-check cells
whose equations hold along one path through the code. -/
theorem CanRun.construct {c : Compiled} {rs : List RefExpr} {xs : List Sierra.Value}
    (cells checks : List Felt)
    (rc : c.rcBase = some (⟨.fp, 0⟩, 0))
    (range : ∀ v ∈ checks, v.val < 2 ^ 128)
    (run : CanRun (image c.code cells checks) start c.size 0 0 c.code)
    (inputs : evalRefs (image c.code cells checks) start rs = some xs := by rfl)
    (short : decide (c.code.length ≤ 32) = true := by rfl)
    (valid : c.code.all Instr.valid = true := by rfl)
    (outside : c.branches.all (·.exit.leaves c.size) = true := by rfl) : Constructed c rs xs := by
  have small : c.size ≤ 64 := Nat.le_trans (codeSize_le _) (Nat.mul_le_mul_left 2 (of_decide_eq_true short))
  have fits : (wordsOf c.code).length ≤ 64 := by rwa [wordsOf_length]
  refine LocalWitness.construct cells checks fits (Exit.leaves_all outside) inputs rc range
    (run ⟨Nat.zero_add _, valid, fun i hi => ?_, fun _ => rfl, by decide, ?_⟩)
  · simp [start, image, Nat.lt_of_lt_of_le hi fits, List.getElem?_eq_getElem hi]
  · change 0 + c.size < _; omega

end HairyCairoSpec.Refine
