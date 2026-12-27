import MeteredCounterPolicyFrame

/-! Sizes, builtin coverage, gas refund, return pointers and journal
settlement for each executable continuation. The frame checked here
must still be paired with its child. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192
variable {caller owner amount budget g left : Nat} {s : World} {st : Stage}
local notation "query" => invoke caller owner s amount budget
local notation "pathway" => st.plan s amount g left
local notation "out" => st.receipt s amount g left

theorem valid_iff : (invoke caller owner s amount budget).valid external228 ↔
    caller < 2^251 ∧ owner < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus :=
  Decrease.valid_iff (caller := caller) (owner := owner) (s := s) (amount := amount) (budget := budget)

-- Five plans with up to 129 CPU transitions and 41 system cells.
-- Check all concrete sizes and pointers by reduction.
set_option maxHeartbeats 3300000 in
private theorem finite : (pathway).Finite query out := by
  cases st <;> constructor
  all_goals first | exact Nat.lt_of_succ_le (by decide +revert) | rfl |
    simp [Stage.plan,Stage.tail,Plan.prefixPlan,Route.Piece.before,Update.start,Update.paid,
      Update.returns,Update.resume,Update.pc,Update.meth,Method.row,external228,invoke,
      Update.calldata,Stage.receipt,deny,shortfall,noWrite,noEvent,debit,
      Plan.invokeChild,Plan.denied,Plan.ok,Plan.allowed,Plan.underflow,Plan.failedWrite,
      Plan.failedEvent,Plan.write,Plan.emitting,Plan.emit,Plan.finish,
      word,ptr,Value.Valid64,Address.Valid64]

private theorem checks (fits : amount < 2^128) (valid : s.get key < 2^128)
    (address : s.get ownerKey < 2^251) (bound : g < 2^64)
    (how : st.covers amount (s.get key) left) : ∀ x ∈ (pathway).checks, x < 2^128 := by
  let a := s.get ownerKey
  let first := [g,amount,a/AddressTest.unit,a%AddressTest.unit,
    (2^128-AddressTest.unit)+(a%AddressTest.unit)]
  let final := if st = .underflow then s.get key+2^128-amount else s.get key-amount
  have same : (pathway).checks.toList =
      first ++ if st = .denied then [] else [s.get key,final] := by cases st <;> rfl
  obtain ⟨hi,_,lo,shift,_⟩ := AddressTest.limbs address
  have room : final < 2^128 := by
    unfold final
    split
    · subst st; change s.get key < amount at how; omega
    · omega
  intro x hx
  replace hx := Array.mem_toList_iff.mpr hx
  rw [same,List.mem_append] at hx
  rcases hx with head | tail
  · simp only [first,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl|rfl|rfl|rfl
    · exact bound.trans (by decide)
    · exact fits
    · exact hi
    · exact lo
    · exact shift
  · split at tail
    · contradiction
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
      omega

private theorem shapeOk (price : left + 35060 ≤ budget) :
    shape query external228 out ((pathway).fixture query external228 out) := by
  have eq : shape query external228 out ((pathway).fixture query external228 out) =
      (true && decide ((out).remaining ≤ budget) &&
        true && true && true && true) := by
    cases st <;> rfl
  have cost : (out).remaining ≤ budget := by
    cases st <;> simp only [Stage.receipt,deny,shortfall,noWrite,noEvent,debit] <;> omega
  rw [eq]
  simp [cost]

-- Check the public ABI across five distinct alignments and the
-- settlement of the journal including a private write on event failure.
set_option maxHeartbeats 2500000 in
theorem host (auth : (invoke caller owner s amount budget).valid external228)
    (fits : amount < 2^128) (valid : s.get key < 2^128) (address : s.get ownerKey < 2^251)
    (paid : 129400 ≤ budget) (gas : g = budget-63400) (price : left + 35060 ≤ budget)
    (how : st.covers amount (s.get key) left)
    (cpu : (pathway).Walked query external228 out)
    (ops : (pathway).Issued query external228 out) :
    frame query external228 out ((pathway).fixture query external228 out) := by
  have high : budget < 2^64 := (valid_iff.mp auth).2.2.1
  have gate : admitCall query = .enter external228 (query).gas :=
    admission.mpr ⟨rfl,auth,show 10000 ≤ budget by omega,rfl⟩
  have bound : g < 2^64 := by omega
  have port : external228.ports = [.rc] := rfl
  have used : (out).used = [(pathway).checks.size] := by cases st <;> rfl
  have last : ((pathway).fixture query external228 out).fixture.final =
      exitReg (pathway).stack.size := by cases st <;> rfl
  have stop : (pathway).stack[(pathway).stack.size-5-1]? =
      some (ptr 2 (pathway).checks.size) := by cases st <;> rfl
  refine OpenParent.complete ⟨rfl,gate,by decide,port,used,?_,finite,
    checks fits valid address bound how,stop,?_,last,shapeOk price,
    Route.input rfl port ?_,Route.output port used last stop ?_,?_,cpu,ops⟩
  · cases st <;> rfl
  · cases st <;> simp [Stage.receipt,deny,shortfall,noWrite,noEvent,debit] <;> decide
  · rw [show (query).gas = 53400+g by change budget-10000 = _; omega]
    cases st <;> rfl
  · cases st <;> rfl
  · cases st <;> simp [invoke,request,Stage.receipt,deny,shortfall,noWrite,noEvent,debit,
      close,replay,settle,committedWorld,route,outgoing]

#print axioms valid_iff
#print axioms host
end MeteredCounter.Callback
