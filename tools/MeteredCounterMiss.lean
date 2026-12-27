import MeteredCounterLedger

/-! The decrease path reads the stored contract address and attempts a
call without arguments. This module requires the explicit empty-deployment
policy. It makes no inference about liveness from the child's panic tag. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredTrace

namespace MeteredCounter

def delegatedSelector : Nat :=
  111544887057963339087585932406486273909854462006621624506100316242821434072

/-- Before interpreting the system response, both argument pointers are
the same private CPU word. The recorded span must therefore be empty. -/
structure CallAt (m : Store) (g target : Nat) : Prop where
  kind : m.read ⟨3,7⟩ = some (word (ascii "CallContract"))
  gas : m.read ⟨3,8⟩ = some (word g)
  address : m.read ⟨3,9⟩ = some (word target)
  selector : m.read ⟨3,10⟩ = some (word delegatedSelector)
  same : m.read ⟨3,11⟩ = m.read ⟨3,12⟩
  bound : g < 2^64
  small : target < 2^251

namespace CallAt

variable {m : Store} {g target : Nat} {ctx : Context} {r : Receipt} {ops : List Op}

private theorem decode (h : CallAt m g target) :
    record m ctx 7 = do
      let args ← span m 3 11
      let left ← scalar m ⟨3,13⟩
      let tag ← scalar m ⟨3,14⟩
      let data ← span m 3 15
      return ← callOp ctx g target delegatedSelector args left tag data := by
  have a : ascii "CallContract" ≠ ascii "LibraryCall" := by decide
  have sm : g < 18446744073709551616 := h.bound
  simp only [record, Nat.reduceAdd]
  simp [scalarWord h.kind (by decide),scalarWord h.gas (h.bound.trans (by decide)),
    scalarWord h.address (h.small.trans (by decide)),scalarWord h.selector (by decide),sm,a]

private theorem empty (h : CallAt m g target) {args : List Nat}
    (valid : span m 3 11 = some args) : args = [] := by
  obtain ⟨a,b,lo,hi,buf⟩ := Buffer.of_span valid
  have same : a = b := Value.relocatable.inj (Option.some.inj (lo.symm.trans (h.same.trans hi)))
  subst b
  exact List.length_eq_zero_iff.mp (Nat.add_left_cancel
    (buf.size.trans (Nat.add_zero a.offset).symm))

/-- Every missed call has the exact gas-dependent failure receipt. No
unverified host response is used to decide the class of the failure. -/
theorem failure (h : CallAt m g target) (registry : ctx.emptyDeployments = true)
    (journal : Journal m ctx r 7 ops) :
    Journal m ctx r 17 (ops ++ [.contractMiss g target delegatedSelector []]) ∧
      m.read ⟨3,13⟩ = some (word (missingLeft g)) ∧ m.read ⟨3,14⟩ = some (word 1) ∧
      ∃ a b, m.read ⟨3,15⟩ = some (.relocatable a) ∧
        m.read ⟨3,16⟩ = some (.relocatable b) ∧ Buffer m a b (missingWords g) := by
  obtain ⟨op,seen,rest⟩ := journal.next h.kind
  rw [h.decode] at seen
  obtain ⟨args,spanOk,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨left,gas,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨tag,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨vs,data,seen⟩ := Option.bind_eq_some_iff.mp seen
  have ok : callOp ctx g target delegatedSelector args left tag vs = some op := by
    simpa using seen
  rw [h.empty spanOk,callOp,if_pos registry] at ok
  split at ok
  · rename_i valid
    rw [valid.1] at gas
    rw [valid.2.1] at flag
    rw [valid.2.2] at data
    rw [← Option.some.inj ok] at rest
    exact ⟨rest,wordScalar gas,wordScalar flag,Buffer.of_span data⟩
  · contradiction

theorem remaining (g : Nat) : missingLeft g ≤ g := by
  unfold missingLeft
  split <;> omega

theorem issue (h : CallAt m g target) (registry : ctx.emptyDeployments = true)
    (args : span m 3 11 = some []) (gas : m.read ⟨3,13⟩ = some (word (missingLeft g)))
    (tag : m.read ⟨3,14⟩ = some (word 1)) (data : span m 3 15 = some (missingWords g)) :
    record m ctx 7 = some (.contractMiss g target delegatedSelector []) := by
  rw [h.decode,args,scalarWord gas ((remaining g).trans_lt (h.bound.trans (by decide))),
    scalarWord tag (by decide),data]
  simp [callOp,registry]

#print axioms failure
#print axioms remaining
#print axioms issue
end CallAt
end MeteredCounter
