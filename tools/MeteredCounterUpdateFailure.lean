import MeteredCounterUpdateReturn
import MeteredCounterConstructorSound

/-! Shared exact denial paths, before and after the first syscall in
each external update. Charge admission is already required by the frame. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Update

def readPanic (u : Update) (s : World) (g : Nat) : Receipt :=
  ⟨⟨true,[ascii "Syscall out of gas"]⟩,g,[.storageFailure g u.slot none],s,43,[2]⟩

variable {u : Update} {m : Store} {q : Request} {r : Receipt} {w : Witness}
variable {g amount fuel : Nat}

theorem early (c : Certified q u.meth.row r w m) (journal : Journal m q.ctx r 0 [])
    (ctx : Entered m (calldata amount) fuel)
    (run : Walk m w.fixture.final.ap r.steps (reg u.pc 7 7))
    (slot : ∃ n, r.used = [n] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 n))
    (short : fuel < u.meth.fee) : r = noWithdrawal q.before fuel := by
  obtain ⟨len,cells⟩ := Method.outOfGas ctx short run
  exact closeFrame (steps := 20) (ops := []) c slot cells journal
    (ctx.bound.trans (by decide)) len rfl

theorem low (c : Certified q u.meth.row r w m) (journal : Journal m q.ctx r 0 [])
    (ctx : Entered m (calldata amount) (g+u.meth.fee))
    (run : Walk m w.fixture.final.ap r.steps (reg u.pc 7 7))
    (slot : ∃ n, r.used = [n] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 n))
    (fits : amount < 2^128) (short : g < 5000) : r = u.readPanic q.before g := by
  obtain ⟨env,call,_,walk,prefixLen⟩ := first ctx run fits
  obtain ⟨attempt,gas,tag,_,_,a,b,data⟩ := call.failure journal short
  obtain ⟨count,cells⟩ := badRead ctx env walk gas tag a b data
  exact closeFrame (steps := 43) (ops := [.storageFailure g u.slot none]) c slot cells attempt
    (short.trans (by decide)) (by omega) rfl

#print axioms early
#print axioms low
end MeteredCounter.Update
