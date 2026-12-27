import MeteredCounterUpdateWalk
import MeteredCounterUpdateFailure

/-! Attach the first system record to the constructive machine path.
The low-budget read path has one failed attempt and uses just two
range checks, independently of which external update was requested. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Update
set_option maxRecDepth 8192
variable {u : Update} {q : Request} {r : Receipt} {m : Store} {amount g stored : Nat} {t : Route}

theorem initialRead (read : m.read = ((u.start amount g).before t).view q r)
    (bound : g < 2^64) : ReadAt m g u.slot ∧ pointer m ⟨1,17⟩ = some ⟨3,0⟩ := by
  rw [Route.Piece.view_eq] at read
  refine ⟨⟨?_,?_,?_,?_,bound,by cases u <;> decide⟩,?_⟩
  · rw [read]; rfl
  · rw [read]; rfl
  · rw [read]; rfl
  · rw [read]; rfl
  · unfold pointer; rw [read]; rfl

theorem paidRead (read : m.read = ((u.start amount g).before ((u.paid stored (g-5000)).before t)).view q r)
    (bound : g < 2^64) (paid : 5000 ≤ g) (valid : stored < feltModulus) :
    record m q.ctx 0 = some (.read g u.slot stored) ∧ pointer m ⟨1,17⟩ = some ⟨3,0⟩ := by
  obtain ⟨h,base⟩ := initialRead read bound
  refine ⟨h.issue paid valid ?_ ?_ ?_,base⟩
  all_goals rw [Route.Piece.view_eq] at read; rw [read]; rfl

def rejected (u : Update) (amount g : Nat) : Route := (u.start amount g).before (u.denied g)
local notation "plan" => u.rejected amount g
local notation "out" => u.readPanic q.before g

private theorem oneVisit :
    visits contract.sites ((plan).fixture q u.meth.row out).fixture = [some (⟨1,17⟩,0)] := by
  cases u <;> rfl

private theorem issuedLow (short : g < 5000) : (plan).Issued q u.meth.row out := by
  intro m read
  unfold rejected at read
  obtain ⟨h,base⟩ := initialRead read (short.trans (by decide))
  have failed : record m q.ctx 0 = some (.storageFailure g u.slot none) := by
    apply h.reject short
    · rw [read]; cases u <;> rfl
    · rw [read]; cases u <;> rfl
    · unfold span words pointer scalar
      rw [read]; cases u <;> rfl
  rw [oneVisit]
  change Metered.issued m q.ctx 8 0 _ [.storageFailure g u.slot none]
  simp [Metered.issued,base,failed,Op.size]

private theorem finite (args : q.args = calldata amount) : (plan).Finite q out := by
  cases u <;> constructor
  all_goals first | exact Nat.lt_of_succ_le (by decide +revert) | rfl |
    simp [rejected,Route.Piece.before,start,denied,returns,halt,resume,pc,meth,Method.row,
      external112,external228,args,calldata,readPanic,ptr,word,Value.Valid64,Address.Valid64]

-- Account for both 43-step panic continuations with their concrete
-- prestate and frame shape. The smaller getter required 600,000.
set_option maxHeartbeats 900000 in
theorem progressLow (target : q.cls = contract) (args : q.args = calldata amount)
    (gate : admitCall q = .enter u.meth.row q.gas) (cap : q.stepLimit = 4096)
    (funds : g ≤ q.budget) (price : q.gas = u.meth.fee+g)
    (fits : amount < 2^128) (short : g < 5000) :
    Metered.check q u.meth.row out ((plan).fixture q u.meth.row out) := by
  have port : u.meth.row.ports = [.rc] := by cases u <;> rfl
  have used : (out).used = [2] := rfl
  have valid : RegistersValid (initial u.meth.row) := by cases u <;> decide
  have last : ((plan).fixture q u.meth.row out).fixture.final = exitReg (plan).stack.size := by
    cases u <;> rfl
  have stop : (plan).stack[(plan).stack.size-5-1]? = some (ptr 2 2) := by cases u <;> rfl
  refine Route.complete ⟨target,gate,valid,port,?_,?_,finite args,?_,?_,?_,last,?_,
    Route.input target port ?_,Route.output port used last stop ?_,rfl,rfl,?_,issuedLow short⟩
  · cases u <;> rfl
  · cases u <;> rfl
  · have eq : (plan).checks = #[g,amount] := by cases u <;> rfl
    rw [eq]
    intro x h
    replace h := Array.mem_toList_iff.mpr h
    change x ∈ [g,amount] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · cases u <;> rfl
  · intro x hx
    have eq : x = ascii "Syscall out of gas" := List.mem_singleton.mp hx
    rw [eq]; decide
  · have eq : shape q u.meth.row out ((plan).fixture q u.meth.row out) =
        (true && decide (43 ≤ q.stepLimit) && true && decide (g ≤ q.budget) &&
          true && true && true && true) := by cases u <;> rfl
    rw [eq]
    simp [cap,funds]
  · rw [args,price]
    cases u <;> rfl
  · cases u <;> rfl
  · apply Route.Slice.close
    have count : (plan).stack.size = u.halt+12 := by cases u <;> rfl
    rw [count]
    exact (firstWalk u args (short.trans (by decide)) (u.denied g)).trans
      (failedWalk u amount g)

#print axioms initialRead
#print axioms paidRead
#print axioms progressLow
end MeteredCounter.Update
