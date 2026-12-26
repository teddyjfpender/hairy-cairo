import MeteredCounterPolicyEdge

/-! The second read is executed only after a successful authorization.
No parent write is allowed between the read of the policy address and
the read of the counter. The checked child owns a separate storage. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192
structure BalanceRead (m : Store) (g k : Nat) : Prop where
  kind : m.read ⟨3,17⟩ = some (word (ascii "StorageRead"))
  gas : m.read ⟨3,18⟩ = some (word g)
  domain : m.read ⟨3,19⟩ = some (word 0)
  address : m.read ⟨3,20⟩ = some (word k)
  bound : g < 2^64
  small : k < 2^251

namespace BalanceRead
variable {m : Store} {g k v : Nat} {q : Request} {e : Entry} {r : Receipt} {w : Witness}
variable {ctx : Context}

theorem response (h : BalanceRead m g k) :
    record m ctx 17 = if g < 5000 then
      (if storageError m 21 g then some (.storageFailure g k none) else none)
    else do
      guard ((← scalar m ⟨3,21⟩) == g-5000 && (← scalar m ⟨3,22⟩) == 0)
      return .read g k (← scalar m ⟨3,23⟩) := by
  have a : ascii "StorageRead" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageRead" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageRead" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageRead" ≠ ascii "EmitEvent" := by decide
  have cap : k < 3618502788666131106986593281521497120414687020801267626233049500247285301248 :=
    h.small
  have sm : g < 18446744073709551616 := h.bound
  simp only [record,Nat.reduceAdd,scalarWord h.kind (by decide),
    scalarWord h.gas (h.bound.trans (by decide)),scalarWord h.domain (by decide),
    scalarWord h.address (h.small.trans (by decide))]
  by_cases low : g < 5000
  · cases test : storageError m 21 g <;> simp [sm,cap,a,b,c,d,low,test]
  · simp [sm,cap,a,b,c,d,low]


variable {first l b : Nat}
local notation "target" => q.before.get ownerKey
local notation "prior" => [Op.read first ownerKey (target), outgoing (first-5000) (target) l 0 [b]]

theorem success (h : BalanceRead m g k) (c : Certified q e r w m)
    (journal : Journal m q.ctx r 17 (prior)) (paid : 5000 ≤ g) :
    Journal m q.ctx r 24 ((prior) ++ [.read g k (q.before.get k)]) ∧
      m.read ⟨3,21⟩ = some (word (g-5000)) ∧ m.read ⟨3,22⟩ = some (word 0) ∧
      m.read ⟨3,23⟩ = some (word (q.before.get k)) := by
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
  have sameRead : q.before.get k = v := by
    obtain ⟨tail,eq⟩ := rest.acceptedPrefix
    have good := c.applied
    by_contra ne
    simp [eq,close,replay,outgoing,ne] at good
  rw [sameRead]
  exact ⟨rest,wordScalar gas,wordScalar flag,wordScalar value⟩

#print axioms success
end BalanceRead

end MeteredCounter.Callback
