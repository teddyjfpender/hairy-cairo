import MeteredCounterLedger

/-! The two counter updates start by reading different storage keys.
At both sites admission fixes the first effect, including the binding
to the original prestate even when a later operation panics. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered

namespace MeteredCounter

structure ReadAt (m : Store) (g k : Nat) : Prop where
  kind : m.read ⟨3,0⟩ = some (word (ascii "StorageRead"))
  gas : m.read ⟨3,1⟩ = some (word g)
  domain : m.read ⟨3,2⟩ = some (word 0)
  address : m.read ⟨3,3⟩ = some (word k)
  bound : g < 2^64
  small : k < 2^251

namespace ReadAt
variable {m : Store} {g k v : Nat} {q : Request} {e : Entry} {r : Receipt} {w : Witness}
variable {ctx : Context}

theorem response (h : ReadAt m g k) :
    record m ctx 0 = if g < 5000 then
      (if storageError m 4 g then some (.storageFailure g k none) else none)
    else do
      guard ((← scalar m ⟨3,4⟩) == g-5000 && (← scalar m ⟨3,5⟩) == 0)
      return .read g k (← scalar m ⟨3,6⟩) := by
  have a : ascii "StorageRead" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageRead" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageRead" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageRead" ≠ ascii "EmitEvent" := by decide
  have cap : k < 3618502788666131106986593281521497120414687020801267626233049500247285301248 :=
    h.small
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.zero_add,scalarWord h.kind (by decide),
    scalarWord h.gas (h.bound.trans (by decide)),scalarWord h.domain (by decide),
    scalarWord h.address (h.small.trans (by decide))]
  by_cases low : g < 5000
  · cases test : storageError m 4 g <;> simp [sm,cap,a,b,c,d,low,test]
  · simp [sm,cap,a,b,c,d,low]

theorem success (h : ReadAt m g k) (c : Certified q e r w m)
    (journal : Journal m q.ctx r 0 []) (paid : 5000 ≤ g) :
    Journal m q.ctx r 7 [.read g k (q.before.get k)] ∧
      m.read ⟨3,4⟩ = some (word (g-5000)) ∧ m.read ⟨3,5⟩ = some (word 0) ∧
      m.read ⟨3,6⟩ = some (word (q.before.get k)) := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.response,if_neg (Nat.not_lt.mpr paid)] at seen
  obtain ⟨left,gas,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨tag,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,valid,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨v,value,eq⟩ := Option.bind_eq_some_iff.mp seen
  simp at valid
  rw [valid.1] at gas
  rw [valid.2] at flag
  have same : op = .read g k v := (Option.some.inj eq).symm
  subst op
  have checked : Journal m q.ctx r 7 [.read g k v] := rest
  rw [checked.readValue c]
  exact ⟨checked,wordScalar gas,wordScalar flag,wordScalar value⟩

theorem failure (h : ReadAt m g k) (journal : Journal m ctx r 0 []) (low : g < 5000) :
    Journal m ctx r 8 [.storageFailure g k none] ∧
      m.read ⟨3,4⟩ = some (word g) ∧ m.read ⟨3,5⟩ = some (word 1) ∧
      ∃ a b, m.read ⟨3,6⟩ = some (.relocatable a) ∧
        m.read ⟨3,7⟩ = some (.relocatable b) ∧ Buffer m a b [ascii "Syscall out of gas"] := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.response,if_pos low] at seen
  split at seen
  · rename_i reason
    rw [← Option.some.inj seen] at rest
    obtain ⟨_,left,tag,span⟩ := storageError_iff.mp reason
    exact ⟨rest,wordScalar left,wordScalar tag,Buffer.of_span span⟩
  · contradiction

theorem issue (h : ReadAt m g k) (paid : 5000 ≤ g) (valid : v < feltModulus)
    (gas : m.read ⟨3,4⟩ = some (word (g-5000))) (tag : m.read ⟨3,5⟩ = some (word 0))
    (value : m.read ⟨3,6⟩ = some (word v)) :
    record m ctx 0 = some (.read g k v) := by
  rw [h.response,if_neg (Nat.not_lt.mpr paid),
      scalarWord gas ((Nat.sub_le ..).trans_lt (h.bound.trans (by decide))),
      scalarWord tag (by decide),scalarWord value valid]
  simp

theorem reject (h : ReadAt m g k) (low : g < 5000)
    (gas : m.read ⟨3,4⟩ = some (word g)) (tag : m.read ⟨3,5⟩ = some (word 1))
    (reason : span m 3 6 = some [ascii "Syscall out of gas"]) :
    record m ctx 0 = some (.storageFailure g k none) := by
  rw [h.response,if_pos low]
  exact if_pos (storageError_iff.mpr ⟨low,scalarWord gas (h.bound.trans (by decide)),
      scalarWord tag (by decide),reason⟩)

#print axioms response
#print axioms success
#print axioms failure
#print axioms issue
#print axioms reject
end ReadAt
end MeteredCounter
