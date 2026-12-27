import MeteredCounterLedger

/-! The event in increase_counter has a single fixed key and the supplied
amount as its only datum. An out-of-gas response is an attempted event,
with a failure span and no public emission. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter

def increasedKey : Nat :=
  373502242078911797297509776863854163679541038429883461174855360031674187824

structure EmitAt (m : Store) (g amount : Nat) : Prop where
  kind : m.read ⟨3,14⟩ = some (word (ascii "EmitEvent"))
  gas : m.read ⟨3,15⟩ = some (word g)
  keys : span m 3 16 = some [increasedKey]
  data : span m 3 18 = some [amount]
  bound : g < 2^64

namespace EmitAt

variable {m : Store} {g amount : Nat} {ctx : Context} {r : Receipt} {ops : List Op}

theorem failed (h : EmitAt m g amount) (short : g < 1000) :
    record m ctx 14 = if eventError m 20 g then
      some (.eventFailure g [increasedKey] [amount]) else none := by
  have a : ascii "EmitEvent" ≠ ascii "LibraryCall" := by decide
  have b : ascii "EmitEvent" ≠ ascii "CallContract" := by decide
  have c : ascii "EmitEvent" ≠ ascii "GetExecutionInfo" := by decide
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.reduceAdd,scalarWord h.kind (by decide),scalarWord h.gas (h.bound.trans (by decide))]
  cases test : eventError m 20 g <;> simp [a,b,c,sm,short,test,h.keys,h.data]

theorem paid (h : EmitAt m g amount) (funds : 1000 ≤ g) :
    record m ctx 14 = do
      guard ((← scalar m ⟨3,20⟩) == g-1000 && (← scalar m ⟨3,21⟩) == 0)
      return .emit g [increasedKey] [amount] := by
  have a : ascii "EmitEvent" ≠ ascii "LibraryCall" := by decide
  have b : ascii "EmitEvent" ≠ ascii "CallContract" := by decide
  have c : ascii "EmitEvent" ≠ ascii "GetExecutionInfo" := by decide
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.reduceAdd,scalarWord h.kind (by decide),scalarWord h.gas (h.bound.trans (by decide))]
  simp [sm,Nat.not_lt.mpr funds,funds,a,b,c,h.keys,h.data]

theorem failure (h : EmitAt m g amount) (journal : Journal m ctx r 14 ops)
    (short : g < 1000) :
    Journal m ctx r 24 (ops ++ [.eventFailure g [increasedKey] [amount]]) ∧
      m.read ⟨3,20⟩ = some (word g) ∧ m.read ⟨3,21⟩ = some (word 1) ∧
      ∃ a b, m.read ⟨3,22⟩ = some (.relocatable a) ∧
        m.read ⟨3,23⟩ = some (.relocatable b) ∧ Buffer m a b [ascii "Syscall out of gas"] := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.failed short] at seen
  split at seen
  · rename_i reason
    rw [← Option.some.inj seen] at rest
    obtain ⟨_,left,tag,span⟩ := eventError_iff.mp reason
    exact ⟨rest,wordScalar left,wordScalar tag,Buffer.of_span span⟩
  · contradiction

theorem success (h : EmitAt m g amount) (journal : Journal m ctx r 14 ops)
    (funds : 1000 ≤ g) :
    Journal m ctx r 22 (ops ++ [.emit g [increasedKey] [amount]]) ∧
      m.read ⟨3,20⟩ = some (word (g-1000)) ∧ m.read ⟨3,21⟩ = some (word 0) := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.paid funds] at seen
  obtain ⟨left,gas,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨tag,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp seen
  simp at valid
  rw [valid.1] at gas
  rw [valid.2] at flag
  have same : op = .emit g [increasedKey] [amount] := (Option.some.inj eq).symm
  subst op
  exact ⟨rest,wordScalar gas,wordScalar flag⟩

theorem reject (h : EmitAt m g amount) (short : g < 1000)
    (gas : m.read ⟨3,20⟩ = some (word g)) (tag : m.read ⟨3,21⟩ = some (word 1))
    (reason : span m 3 22 = some [ascii "Syscall out of gas"]) :
    record m ctx 14 = some (.eventFailure g [increasedKey] [amount]) := by
  rw [h.failed short]
  exact if_pos (eventError_iff.mpr ⟨short,scalarWord gas (h.bound.trans (by decide)),
      scalarWord tag (by decide),reason⟩)

theorem issue (h : EmitAt m g amount) (funds : 1000 ≤ g)
    (gas : m.read ⟨3,20⟩ = some (word (g-1000))) (tag : m.read ⟨3,21⟩ = some (word 0)) :
    record m ctx 14 = some (.emit g [increasedKey] [amount]) := by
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
end MeteredCounter
