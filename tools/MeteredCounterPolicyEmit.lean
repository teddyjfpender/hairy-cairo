import MeteredCounterPolicyEdge

/-! The callback route emits at system offset 31. The attempted event
carries a different published key from the increment method. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

def decreasedKey : Nat :=
  364451368385661037075321874576483508309644891427381190745986300576661518140

structure EmitAt (m : Store) (g amount : Nat) : Prop where
  kind : m.read ⟨3,31⟩ = some (word (ascii "EmitEvent"))
  gas : m.read ⟨3,32⟩ = some (word g)
  keys : span m 3 33 = some [decreasedKey]
  data : span m 3 35 = some [amount]
  bound : g < 2^64

namespace EmitAt

variable {m : Store} {g amount : Nat} {ctx : Context} {r : Receipt} {ops : List Op}

theorem failed (h : EmitAt m g amount) (short : g < 1000) :
    record m ctx 31 = if eventError m 37 g then
      some (.eventFailure g [decreasedKey] [amount]) else none := by
  have a : ascii "EmitEvent" ≠ ascii "LibraryCall" := by decide
  have b : ascii "EmitEvent" ≠ ascii "CallContract" := by decide
  have c : ascii "EmitEvent" ≠ ascii "GetExecutionInfo" := by decide
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.reduceAdd,scalarWord h.kind (by decide),scalarWord h.gas (h.bound.trans (by decide))]
  cases test : eventError m 37 g <;> simp [a,b,c,sm,short,test,h.keys,h.data]

theorem paid (h : EmitAt m g amount) (funds : 1000 ≤ g) :
    record m ctx 31 = do
      guard ((← scalar m ⟨3,37⟩) == g-1000 && (← scalar m ⟨3,38⟩) == 0)
      return .emit g [decreasedKey] [amount] := by
  have a : ascii "EmitEvent" ≠ ascii "LibraryCall" := by decide
  have b : ascii "EmitEvent" ≠ ascii "CallContract" := by decide
  have c : ascii "EmitEvent" ≠ ascii "GetExecutionInfo" := by decide
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.reduceAdd,scalarWord h.kind (by decide),scalarWord h.gas (h.bound.trans (by decide))]
  simp [sm,Nat.not_lt.mpr funds,funds,a,b,c,h.keys,h.data]

theorem failure (h : EmitAt m g amount) (journal : Journal m ctx r 31 ops)
    (short : g < 1000) :
    Journal m ctx r 41 (ops ++ [.eventFailure g [decreasedKey] [amount]]) ∧
      m.read ⟨3,37⟩ = some (word g) ∧ m.read ⟨3,38⟩ = some (word 1) ∧
      ∃ a b, m.read ⟨3,39⟩ = some (.relocatable a) ∧
        m.read ⟨3,40⟩ = some (.relocatable b) ∧ Buffer m a b [ascii "Syscall out of gas"] := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.failed short] at seen
  split at seen
  · rename_i reason
    rw [← Option.some.inj seen] at rest
    obtain ⟨_,left,tag,span⟩ := eventError_iff.mp reason
    exact ⟨rest,wordScalar left,wordScalar tag,Buffer.of_span span⟩
  · contradiction

theorem success (h : EmitAt m g amount) (journal : Journal m ctx r 31 ops)
    (funds : 1000 ≤ g) :
    Journal m ctx r 39 (ops ++ [.emit g [decreasedKey] [amount]]) ∧
      m.read ⟨3,37⟩ = some (word (g-1000)) ∧ m.read ⟨3,38⟩ = some (word 0) := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.paid funds] at seen
  obtain ⟨left,gas,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨tag,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp seen
  simp at valid
  rw [valid.1] at gas
  rw [valid.2] at flag
  have same : op = .emit g [decreasedKey] [amount] := (Option.some.inj eq).symm
  subst op
  exact ⟨rest,wordScalar gas,wordScalar flag⟩

theorem reject (h : EmitAt m g amount) (short : g < 1000)
    (gas : m.read ⟨3,37⟩ = some (word g)) (tag : m.read ⟨3,38⟩ = some (word 1))
    (reason : span m 3 39 = some [ascii "Syscall out of gas"]) :
    record m ctx 31 = some (.eventFailure g [decreasedKey] [amount]) := by
  rw [h.failed short]
  exact if_pos (eventError_iff.mpr ⟨short,scalarWord gas (h.bound.trans (by decide)),
      scalarWord tag (by decide),reason⟩)

theorem issue (h : EmitAt m g amount) (funds : 1000 ≤ g)
    (gas : m.read ⟨3,37⟩ = some (word (g-1000))) (tag : m.read ⟨3,38⟩ = some (word 0)) :
    record m ctx 31 = some (.emit g [decreasedKey] [amount]) := by
  rw [h.paid funds,scalarWord gas ((Nat.sub_le ..).trans_lt (h.bound.trans (by decide))),
      scalarWord tag (by decide)]
  simp

#print axioms failed
#print axioms paid
#print axioms failure
#print axioms success
#print axioms reject
#print axioms issue
end EmitAt
end MeteredCounter.Callback
