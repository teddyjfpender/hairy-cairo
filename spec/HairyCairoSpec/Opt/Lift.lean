import HairyCairoSpec.Opt.Poly
import HairyCairoSpec.Casm.Semantics

/-! Symbolic arithmetic for concrete, decoded CASM instructions. This fragment
refuses indirect reads rather than treating arbitrary heap values as constants. -/

namespace HairyCairoSpec.Opt

open HairyCairoSpec.Casm

/-- A symbolic state justified by the concrete operand cells. -/
abbrev Cells := CellRef → Option Poly

/-- Every recorded fact is true in the current VM state. -/
def Models (cells : Cells) (ρ : Val) (mem : Memory) (s : Registers) : Prop :=
  ∀ c p, cells c = some p → c.read mem s = some (Poly.eval ρ p)

/-- Lift a direct operand. -/
def liftArg (cells : Cells) : DerefOrImm → Option Poly
  | .imm n => some (Poly.const (Felt.ofInt n))
  | .deref c => cells c

/-- Lift a polynomial right-hand side. Missing facts propagate refusal. -/
def liftRhs (cells : Cells) : ResOperand → Option Poly
  | .imm n => some (Poly.const (Felt.ofInt n))
  | .deref c => cells c
  | .doubleDeref .. => none
  | .binOp op c b => do
    let x ← cells c
    let y ← liftArg cells b
    return match op with
      | .add => Poly.add x y
      | .mul => Poly.mul x y

variable {cells : Cells} {ρ : Val} {mem : Memory} {s t : Registers}

/-- Direct reads and immediates agree with the VM. -/
theorem liftArg_sound (h : Models cells ρ mem s) {a : DerefOrImm} {p : Poly}
    (ok : liftArg cells a = some p) : a.eval mem s = some (Poly.eval ρ p) := by
  cases a with
  | deref c => exact h c p ok
  | imm n => simp [liftArg] at ok; subst p; simp [DerefOrImm.eval, Poly.eval_const]

/-- Interpretation commutes with successful lifting. -/
theorem liftRhs_sound (h : Models cells ρ mem s) {a : ResOperand} {p : Poly}
    (ok : liftRhs cells a = some p) : a.eval mem s = some (Poly.eval ρ p) := by
  cases a with
  | deref c => exact h c p ok
  | imm n => simp [liftRhs] at ok; subst p; simp [ResOperand.eval, Poly.eval_const]
  | doubleDeref _ _ => cases ok
  | binOp op c b =>
    simp only [liftRhs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨x, hx, y, hy, rfl⟩ := ok
    cases op <;> simp [ResOperand.eval, h c x hx, liftArg_sound h hy,
      Operation.apply, Poly.eval_add, Poly.eval_mul]

/-- A lifted assertion constrains the destination in every concrete step, including
when the prover chose its value. The register updates are part of the conclusion. -/
theorem liftAssert_sound {i : Instr} {dst : CellRef} {rhs : ResOperand} {p : Poly}
    (h : Models cells ρ mem s) (body : i.body = .assertEq dst rhs)
    (ok : liftRhs cells rhs = some p) (valid : i.valid = true)
    (loaded : Loaded mem s.pc i.words) (step : Step mem s t) :
    dst.read mem s = some (Poly.eval ρ p) ∧ t.pc = s.pc + i.size ∧
    t.ap = s.ap + incApBy i.incAp ∧ t.fp = s.fp := by
  have sem := Instr.sem_of_step valid loaded step
  rw [Instr.Sem, body] at sem
  obtain ⟨⟨x, hx, he⟩, regs⟩ := sem
  exact ⟨hx.trans (he.symm.trans (liftRhs_sound h ok)), regs⟩

end HairyCairoSpec.Opt
