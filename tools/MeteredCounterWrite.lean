import MeteredCounterLedger

/-! The counter's StorageWrite requests are fixed by the assigned CPU
cells. The reply at each cursor must follow the runner's 5,000-gas rule.
These lemmas are shared between the constructor and ordinary methods. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

/-- The five words before the StorageWrite hint. -/
structure WriteAt (m : Store) (i g k v : Nat) : Prop where
  kind : m.read ⟨3,i⟩ = some (word (ascii "StorageWrite"))
  gas : m.read ⟨3,i+1⟩ = some (word g)
  domain : m.read ⟨3,i+2⟩ = some (word 0)
  address : m.read ⟨3,i+3⟩ = some (word k)
  value : m.read ⟨3,i+4⟩ = some (word v)
  gasBound : g < 2^64
  addrBound : k < 2^251
  valBound : v < feltModulus

namespace WriteAt
variable {m : Store} {ctx : Context} {i g k v : Nat} {r : Receipt} {ops : List Op}

/-- A successful journal record is equivalent to both checked reply cells. -/
theorem paid (h : WriteAt m i g k v) (funds : 5000 ≤ g) :
    record m ctx i = do
      guard ((← scalar m ⟨3,i+5⟩) == g-5000 && (← scalar m ⟨3,i+6⟩) == 0)
      return .write g k v := by
  have h64 : g < 18446744073709551616 := h.gasBound
  have cap : k < 3618502788666131106986593281521497120414687020801267626233049500247285301248 :=
    h.addrBound
  simp only [record,Nat.add_zero,scalarWord h.kind (by decide),
    scalarWord h.gas (h.gasBound.trans (by decide)),scalarWord h.domain (by decide),
    scalarWord h.address (h.addrBound.trans (by decide)),scalarWord h.value h.valBound]
  have a : ascii "StorageWrite" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageWrite" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageWrite" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageWrite" ≠ ascii "EmitEvent" := by decide
  have e : ascii "StorageWrite" ≠ ascii "StorageRead" := by decide
  simp [h64,Nat.not_lt.mpr funds,a,b,c,d,e,cap]

/-- An attempted write with too little gas has a different record width,
preserves the attempted value and does not update storage. -/
theorem poor (h : WriteAt m i g k v) (short : g < 5000) :
    record m ctx i = if storageError m (i+5) g then
      some (.storageFailure g k (some v)) else none := by
  have h64 : g < 18446744073709551616 := h.gasBound
  have cap : k < 3618502788666131106986593281521497120414687020801267626233049500247285301248 :=
    h.addrBound
  simp only [record,Nat.add_zero,scalarWord h.kind (by decide),
    scalarWord h.gas (h.gasBound.trans (by decide)),scalarWord h.domain (by decide),
    scalarWord h.address (h.addrBound.trans (by decide)),scalarWord h.value h.valBound]
  have a : ascii "StorageWrite" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageWrite" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageWrite" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageWrite" ≠ ascii "EmitEvent" := by decide
  have e : ascii "StorageWrite" ≠ ascii "StorageRead" := by decide
  cases test : storageError m (i+5) g <;> simp [h64,short,a,b,c,d,e,cap,test]

theorem success (h : WriteAt m i g k v) (journal : Journal m ctx r i ops)
    (funds : 5000 ≤ g) :
    Journal m ctx r (i+7) (ops ++ [.write g k v]) ∧
      m.read ⟨3,i+5⟩ = some (word (g-5000)) ∧ m.read ⟨3,i+6⟩ = some (word 0) := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.paid funds] at seen
  obtain ⟨left,gas,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨tag,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,valid,eq⟩ := Option.bind_eq_some_iff.mp seen
  simp at valid
  rw [valid.1] at gas
  rw [valid.2] at flag
  have same : op = .write g k v := (Option.some.inj eq).symm
  subst op
  exact ⟨rest,wordScalar gas,wordScalar flag⟩

theorem failure (h : WriteAt m i g k v) (journal : Journal m ctx r i ops)
    (short : g < 5000) :
    Journal m ctx r (i+9) (ops ++ [.storageFailure g k (some v)]) ∧
      m.read ⟨3,i+5⟩ = some (word g) ∧ m.read ⟨3,i+6⟩ = some (word 1) ∧
      ∃ a b, m.read ⟨3,i+7⟩ = some (.relocatable a) ∧
        m.read ⟨3,i+8⟩ = some (.relocatable b) ∧ Buffer m a b [ascii "Syscall out of gas"] := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.poor short] at seen
  split at seen
  · rename_i reason
    rw [← Option.some.inj seen] at rest
    obtain ⟨_,left,tag,span⟩ := storageError_iff.mp reason
    exact ⟨rest,wordScalar left,wordScalar tag,Buffer.of_span span⟩
  · contradiction

theorem issue (h : WriteAt m i g k v) (funds : 5000 ≤ g)
    (gas : m.read ⟨3,i+5⟩ = some (word (g-5000))) (tag : m.read ⟨3,i+6⟩ = some (word 0)) :
    record m ctx i = some (.write g k v) := by
  rw [h.paid funds,scalarWord gas ((Nat.sub_le ..).trans_lt (h.gasBound.trans (by decide))),
      scalarWord tag (by decide)]
  simp

theorem reject (h : WriteAt m i g k v) (short : g < 5000)
    (gas : m.read ⟨3,i+5⟩ = some (word g)) (tag : m.read ⟨3,i+6⟩ = some (word 1))
    (reason : span m 3 (i+7) = some [ascii "Syscall out of gas"]) :
    record m ctx i = some (.storageFailure g k (some v)) := by
  rw [h.poor short]
  exact if_pos (storageError_iff.mpr ⟨short,scalarWord gas (h.gasBound.trans (by decide)),
      scalarWord tag (by decide),reason⟩)

#print axioms paid
#print axioms poor
#print axioms success
#print axioms failure
#print axioms issue
#print axioms reject
end WriteAt
end MeteredCounter
