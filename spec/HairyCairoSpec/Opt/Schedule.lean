import HairyCairoSpec.Casm.Semantics

/-! # Moving a stack reservation into subsequent assertions

The first register file belongs to the original code. The scheduled code
has skipped some program words and still owes some AP increments. Both
executions use the same partial data memory. The checker separately handles
offset encodability, hints, instruction boundaries and control flow. -/

namespace HairyCairoSpec.Opt.Schedule

open HairyCairoSpec HairyCairoSpec.Casm

/-- Outstanding program words and stack cells, respectively. -/
def Related (skipped debt : Nat) (s u : Registers) : Prop :=
  s.pc = u.pc + skipped ∧ s.ap = u.ap + debt ∧ s.fp = u.fp

/-- Shift AP references by the outstanding allocation. -/
def shiftCell (debt : Nat) : CellRef → CellRef
  | ⟨.ap, k⟩ => ⟨.ap, k + debt⟩
  | ⟨.fp, k⟩ => ⟨.fp, k⟩

/-- Rebase a cell operand and leave any immediate alone. -/
def shiftArg (debt : Nat) : DerefOrImm → DerefOrImm
  | .deref c => .deref (shiftCell debt c)
  | .imm v => .imm v

/-- The offset from a loaded pointer is independent of AP. -/
def shiftRes (debt : Nat) : ResOperand → ResOperand
  | .deref c => .deref (shiftCell debt c)
  | .doubleDeref c k => .doubleDeref (shiftCell debt c) k
  | .imm v => .imm v
  | .binOp op a b => .binOp op (shiftCell debt a) (shiftArg debt b)

variable {skipped debt : Nat} {s u : Registers}

/-- Address equality includes the case where both signed addresses underflow. -/
theorem address (h : Related skipped debt s u) (c : CellRef) :
    (shiftCell debt c).addr u = c.addr s := by
  obtain ⟨_, ap, fp⟩ := h
  rcases c with ⟨r, k⟩
  cases r with
  | fp =>
    change Casm.addr u.fp k = Casm.addr s.fp k
    rw [fp]
  | ap =>
    change Casm.addr u.ap (k + debt) = Casm.addr s.ap k
    have eq : (u.ap : Int) + (k + debt) = (s.ap : Int) + k := by omega
    unfold Casm.addr
    rw [eq]

theorem readCell (mem : Memory) (h : Related skipped debt s u) (c : CellRef) :
    (shiftCell debt c).read mem u = c.read mem s := by
  unfold CellRef.read
  rw [address h c]

theorem evalArg (mem : Memory) (h : Related skipped debt s u) (b : DerefOrImm) :
    (shiftArg debt b).eval mem u = b.eval mem s := by
  cases b with
  | deref c => exact readCell mem h c
  | imm _ => rfl

theorem evalRes (mem : Memory) (h : Related skipped debt s u) (x : ResOperand) :
    (shiftRes debt x).eval mem u = x.eval mem s := by
  cases x <;> simp only [shiftRes, ResOperand.eval, readCell mem h, evalArg mem h]

/-- A reservation that the scheduled program omits. -/
def reserve (n : Nat) : Instr := ⟨.addAp (.imm n), false⟩

/-- Skipping two words establishes the initial debt when AP does not wrap. -/
theorem kickoff (mem : Memory) (h : Related skipped 0 s u) (n : Nat)
    (nowrap : s.ap + n < PRIME) (t : Registers) :
    (reserve n).Sem mem s t ↔ Related (skipped + 2) n t u := by
  have sem : (reserve n).Sem mem s t ↔
      t.pc = s.pc + 2 ∧ t.ap = (s.ap + n) % PRIME ∧ t.fp = s.fp := by
    have size : (reserve n).size = 2 := rfl
    simp only [Instr.Sem, show (reserve n).body = .addAp (.imm n) from rfl,
      ResOperand.eval, Option.some.injEq, size]
    simp [Felt.ofInt_natCast, Felt.val_ofNat', Nat.add_mod_mod]
  rw [sem, Nat.mod_eq_of_lt nowrap]
  unfold Related at h ⊢
  omega

/-- Debt before an assertion ending with debt d. An existing increment
keeps the debt unchanged. A newly added increment pays for one cell. -/
def prior (d : Nat) (inc : Bool) : Nat := if inc then d else d + 1

/-- Attach an AP increment to the rebased assertion. -/
def scheduled (n : Nat) (a : CellRef) (x : ResOperand) : Instr :=
  ⟨.assertEq (shiftCell n a) (shiftRes n x), true⟩

theorem width (n : Nat) (a : CellRef) (x : ResOperand) (inc : Bool) :
    (scheduled n a x).size = (Instr.mk (.assertEq a x) inc).size := by
  cases x with
  | binOp _ _ b => cases b <;> rfl
  | _ => rfl

private def advance (r : Registers) (i : Instr) : Registers :=
  ⟨r.pc + i.size, r.ap + incApBy i.incAp, r.fp⟩

private theorem assertSem (mem : Memory) (r t : Registers) (a : CellRef) (x : ResOperand)
    (inc : Bool) :
    (Instr.mk (.assertEq a x) inc).Sem mem r t ↔
      (∃ v, a.read mem r = some v ∧ x.eval mem r = some v) ∧
      t = advance r ⟨.assertEq a x, inc⟩ := by
  cases t
  simp [Instr.Sem, advance]

/-- Either assertion step has a matching step in the other code over
exactly the same memory. The assertion consumes no additional PC slack. -/
theorem assertion (mem : Memory) (a : CellRef) (x : ResOperand) (inc : Bool) (d : Nat)
    (h : Related skipped (prior d inc) s u) :
    (∀ t, (Instr.mk (.assertEq a x) inc).Sem mem s t →
      ∃ v, (scheduled (prior d inc) a x).Sem mem u v ∧ Related skipped d t v) ∧
    (∀ v, (scheduled (prior d inc) a x).Sem mem u v →
      ∃ t, (Instr.mk (.assertEq a x) inc).Sem mem s t ∧ Related skipped d t v) := by
  have post : Related skipped d (advance s ⟨.assertEq a x, inc⟩)
      (advance u (scheduled (prior d inc) a x)) := by
    have delta : prior d inc + incApBy inc = d + 1 := by cases inc <;> rfl
    obtain ⟨pc, ap, fp⟩ := h
    change s.pc + (Instr.mk (.assertEq a x) inc).size =
        u.pc + (scheduled (prior d inc) a x).size + skipped ∧
      s.ap + incApBy inc = u.ap + 1 + d ∧ s.fp = u.fp
    rw [width (prior d inc) a x inc]
    omega
  simp only [scheduled, assertSem, readCell mem h, evalRes mem h]
  constructor
  · rintro t ⟨value, rfl⟩
    exact ⟨_, ⟨value, rfl⟩, post⟩
  · rintro v ⟨value, rfl⟩
    exact ⟨_, ⟨value, rfl⟩, post⟩

/-- Once all increments have been paid, only PC relocation remains. -/
theorem finish (s u : Registers) (skipped : Nat) :
    Related skipped 0 s u ↔ s = {u with pc := u.pc + skipped} := by
  cases s
  simp [Related]

end HairyCairoSpec.Opt.Schedule
