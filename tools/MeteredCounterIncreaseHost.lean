import MeteredCounterIncreasePlan

/-! Size, pointer, range-check, gas, settlement and public I/O conditions
for all four increment outcomes with a funded initial read. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {caller owner amount budget g : Nat} {s : World} {stage : Stage}
local notation "query" => invoke caller owner s amount budget
local notation "pathway" => stage.plan s amount g
local notation "out" => stage.receipt s amount g

-- The longest plan has 88 successors, four private arrays and two
-- separate event spans. The constructor used 1,000,000 for three paths.
set_option maxHeartbeats 1900000 in
private theorem small : (pathway).Finite query out := by
  cases stage <;> constructor
  all_goals first | exact Nat.lt_of_succ_le (by decide +revert) | rfl |
    simp [Stage.plan,Stage.tail,begin,Route.Piece.before,Update.start,Update.paid,
      Update.returns,Update.resume,Update.pc,Update.meth,Method.row,external112,
      over,toWrite,toEvent,emitPlan,error,Attempt.cursor,Attempt.padding,finish,invoke,
      Update.calldata,Stage.receipt,tooLarge,noWrite,noEvent,accepted,
      word,ptr,Value.Valid64,Address.Valid64]

private theorem checks (fits : amount < 2^128) (valid : s.get key < 2^128)
    (bound : g < 2^64) (route : stage.covers amount (s.get key) g) :
    ∀ x ∈ (pathway).checks, x < 2^128 := by
  let last := if 2^128 ≤ s.get key+amount then s.get key+amount-2^128 else s.get key+amount
  have room : last < 2^128 := by unfold last; split <;> omega
  have same : (pathway).checks = #[g,amount,s.get key,last] := by
    unfold last
    cases stage <;> simp only [Stage.covers] at route <;> split <;> first | omega | rfl
  rw [same]
  intro x hx
  replace hx := Array.mem_toList_iff.mpr hx
  change x ∈ [g,amount,s.get key,last] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

theorem gate (auth : (query).valid external112) (paid : 10000 ≤ budget) :
    admitCall query = .enter external112 (query).gas :=
  admission.mpr ⟨rfl,auth,paid,rfl⟩

private theorem shapeOk (cost : g+38990 ≤ budget) :
    shape query external112 out ((pathway).fixture query external112 out) := by
  have eq : shape query external112 out ((pathway).fixture query external112 out) =
      (true && decide ((out).remaining ≤ budget) && true && true && true && true) := by
    cases stage <;> rfl
  have left : (out).remaining ≤ budget := by
    cases stage <;> simp only [Stage.receipt,tooLarge,noWrite,noEvent,accepted] <;> omega
  rw [eq]
  simp [left]

-- Check four plans against the public ABI. These stacks include up to
-- 63 assigned cells and differing journal widths. The smaller constructor
-- required an 800,000 heartbeat budget.
set_option maxHeartbeats 1400000 in
theorem host (auth : (query).valid external112) (fits : amount < 2^128)
    (valid : s.get key < 2^128) (paid : 43990 ≤ budget) (gas : g = budget-38990)
    (route : stage.covers amount (s.get key) g)
    (cpu : (pathway).Walked query external112 out)
    (ops : (pathway).Issued query external112 out) :
    Metered.check query external112 out ((pathway).fixture query external112 out) := by
  have high : budget < 2^64 := (valid_iff.mp auth).2.2.1
  have bound : g < 2^64 := by omega
  have port : external112.ports = [.rc] := rfl
  have used : (out).used = [4] := by cases stage <;> rfl
  have last : ((pathway).fixture query external112 out).fixture.final =
      exitReg (pathway).stack.size := by cases stage <;> rfl
  have stop : (pathway).stack[(pathway).stack.size-5-1]? = some (ptr 2 4) := by
    cases stage <;> rfl
  refine Route.complete ⟨rfl,gate auth (by omega),by decide,port,?_,?_,small,
    checks fits valid bound route,?_,?_,last,shapeOk (by omega),
    Route.input rfl port ?_,Route.output port used last stop ?_,?_,?_,cpu,ops⟩
  · cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> simp [Stage.receipt,tooLarge,noWrite,noEvent,accepted] <;> decide
  · rw [show (query).gas = 28990+g by change budget-10000 = _; omega]
    cases stage <;> rfl
  · cases stage <;> rfl
  · cases stage <;> simp [invoke,request,Stage.receipt,tooLarge,noWrite,noEvent,accepted,
      close,replay,settle,after]
  · cases stage <;> rfl

#print axioms gate
#print axioms host
end MeteredCounter.Increase
