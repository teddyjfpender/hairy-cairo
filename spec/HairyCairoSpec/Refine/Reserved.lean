import HairyCairoSpec.Refine.Follow

/-! # A fixed allocation followed by assertions

`ap += d` first, so that the assertions can fill the `d` cells above the entry in any order.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Reserve a constant number of cells before executing the body. -/
def reserveInstr (d : Nat) : Instr := ⟨.addAp (.imm d), false⟩

/-- A short positive ap advance and an assertion block. The references and
the equations of the body are all relative to the original frame. -/
def reserved (d : Nat) (body : Checks) (outs : List RefExpr)
    (rc : Option (CellRef × Nat) := none) (uses : Nat := 0) : Option Compiled :=
  let code := reserveInstr d :: body.emit d
  let ap := d + apIncs (body.emit d)
  if code.all Instr.valid && d < 2 ^ 32 then
    some ⟨code, [⟨.fallthrough, ap, code.length, outs.map (RefExpr.shift ap)⟩], uses, rc⟩
  else none

theorem reserved_sound {d : Nat} {body : Checks} {outs ins : List RefExpr} {sem : HeapSem}
    {c : Compiled} {rc : Option (CellRef × Nat)} {uses : Nat}
    (h : reserved d body outs rc uses = some c)
    (proof : ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses →
      body.Holds mem s → Result mem s (sem mem) 0 vs outs) :
    c.ImplementsH sem ins := by
  simp only [reserved] at h
  split at h <;> cases h
  rename_i valid
  obtain ⟨valid, small⟩ := Bool.and_eq_true_iff.mp valid
  have small := of_decide_eq_true small
  refine Follow.implements valid fun mem s vs e => .reserve (by omega)
    (.at_ (d := d) (.last body fun holds => ?_) rfl (Nat.zero_add d).symm rfl)
  exact Compiled.leaves 0 rfl (Nat.add_comm _ _) (proof mem s vs e holds)

end HairyCairoSpec.Refine
