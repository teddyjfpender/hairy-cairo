import HairyCairoChecker.Opt.Exec
import HairyCairoSpec.Opt.Lift

/-! Connect the optimizer's actual evalRes to decoded VM assertions. -/

namespace HairyCairoChecker.Opt

open HairyCairoSpec HairyCairoSpec.Opt

/-- Preserve signed offsets when moving to VM cell references. -/
def CellR.vm (c : CellR) : Casm.CellRef :=
  ⟨match c.reg with | .ap => .ap | .fp => .fp, c.off⟩

/-- Decode a direct second operand. -/
def DoI.vm : DoI → Casm.DerefOrImm
  | .cell c => .deref c.vm
  | .imm v => .imm v

/-- Decode arithmetic; pointer reads have different event semantics. -/
def ResO.direct : ResO → Option Casm.ResOperand
  | .dd .. => none
  | .cell c => some (.deref c.vm)
  | .imm v => some (.imm v)
  | .bin mul a b => some (.binOp (if mul then .mul else .add) a.vm b.vm)

/-- Only successful symbolic reads can be used as facts. -/
def recorded (cx : Ctx) (st : St) (c : Casm.CellRef) : Option Poly :=
  match readCell cx st ⟨match c.register with | .ap => .ap | .fp => .fp, c.offset⟩ with
  | .ok x => x
  | .error _ => none

theorem recorded_read {cx : Ctx} {st : St} {c : CellR} {p : Poly}
    (ok : readCell cx st c = .ok (some p)) : recorded cx st c.vm = some p := by
  cases c with
  | mk r off => cases r <;> simp [recorded, CellR.vm, ok]

theorem direct_arg {cx : Ctx} {st : St} {b : DoI} {q : Poly}
    (h : readDoI cx st b = .ok (some q)) :
    liftArg (recorded cx st) b.vm = some q := by
  cases b with
  | cell c => exact recorded_read h
  | imm v => cases h; rfl

/-- A successful direct symbolic evaluation computes the proved operand lift. -/
theorem evalRes_direct {cx : Ctx} {st st' : St} {r : ResO} {rhs : Casm.ResOperand} {p : Poly}
    (direct : r.direct = some rhs) (ok : evalRes cx st r = .ok (some p, st')) :
    liftRhs (recorded cx st) rhs = some p := by
  cases r with
  | dd _ _ => cases direct
  | imm v => cases direct; cases ok; rfl
  | cell c =>
    cases direct
    cases hc : readCell cx st c with
    | error e => simp [evalRes, hc, bind, Except.bind] at ok
    | ok x =>
      simp [evalRes, hc, bind, Except.bind, pure, Except.pure] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact recorded_read hc
  | bin mul a b =>
    cases direct
    cases ha : readCell cx st a with
    | error e => simp [evalRes, ha, bind, Except.bind] at ok
    | ok x =>
      cases hb : readDoI cx st b with
      | error e => simp [evalRes, ha, hb, bind, Except.bind] at ok
      | ok y =>
        cases x <;> cases y <;> simp [evalRes, ha, hb, bind, Except.bind, pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        cases mul <;> simp [liftRhs, recorded_read ha, direct_arg hb]

/-- Concrete assertion result for the optimizer, assuming agreement on known input cells. -/
theorem evalRes_assert {cx : Ctx} {st st' : St} {r : ResO} {rhs : Casm.ResOperand} {p : Poly}
    {ρ : Val} {mem : Casm.Memory} {s t : Casm.Registers} {i : Casm.Instr} {dst : Casm.CellRef}
    (h : Models (recorded cx st) ρ mem s) (body : i.body = .assertEq dst rhs)
    (direct : r.direct = some rhs) (ok : evalRes cx st r = .ok (some p, st'))
    (valid : i.valid = true) (loaded : Casm.Loaded mem s.pc i.words) (step : Casm.Step mem s t) :
    dst.read mem s = some (Poly.eval ρ p) :=
  (liftAssert_sound h body (evalRes_direct direct ok) valid loaded step).1

end HairyCairoChecker.Opt
