import MeteredCounterWithdrawal

/-! All three methods have executable early panics before reading
calldata. Their first journal visit has not yet occurred. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Method
set_option maxRecDepth 8192

variable {meth : Method} {q : Request}
local notation "plan" => meth.early q.args.size q.gas
local notation "result" => noWithdrawal q.before q.gas

private theorem finite (len : q.args.size < 2^64) : (plan).Finite q result := by
  refine ⟨show 23 < 2^64 by decide,show 1 < 2^64 by decide,show 0 < 2^64 by decide,
    len,show 1 < 2^64 by decide,show 0 < 2^64 by decide,show 0 < 2^64 by decide,?_,?_⟩
  · cases meth <;> simp [early,denied,ptr,word,Value.Valid64,Address.Valid64] <;> exact len
  · simp [early]

theorem progress (target : q.cls = contract)
    (gate : admitCall q = .enter meth.row q.gas) (cap : 20 ≤ q.stepLimit)
    (len : q.args.size < 2^64) (poor : q.gas < meth.fee) :
    Metered.check q meth.row result ((plan).fixture q meth.row result) := by
  have ports : meth.row.ports = [.rc] := by cases meth <;> rfl
  have uses : (result).used = [1] := rfl
  have reg : RegistersValid (initial meth.row) := by cases meth <;> decide
  have last : ((plan).fixture q meth.row result).fixture.final = exitReg (plan).stack.size := rfl
  have stop : (plan).stack[(plan).stack.size-5-1]? = some (ptr 2 1) := rfl
  refine Route.complete ⟨target,gate,reg,ports,uses,rfl,finite len,?_,stop,?_,last,?_,
    Route.input target ports ?_,Route.output ports uses last stop ?_,rfl,rfl,earlyWalk poor,?_⟩
  · have price : meth.fee < 2^128 := by cases meth <;> decide
    intro x hx
    have eq : x = (2^128-meth.fee) + q.gas := Array.mem_singleton.mp hx
    omega
  · intro x hx
    have h : x = ascii "Out of gas" := List.mem_singleton.mp hx
    rw [h]; decide
  · have eq : shape q meth.row result ((plan).fixture q meth.row result) =
        (true && decide (20 ≤ q.stepLimit) && true && decide (q.gas ≤ q.budget) &&
          true && true && true && true) := by
      cases meth <;> rfl
    have funds : q.gas ≤ q.budget := Nat.sub_le ..
    rw [eq]
    simp [funds,cap]
  · rfl
  · rfl
  · intro m read
    cases meth <;> rfl

#print axioms progress
end MeteredCounter.Method
