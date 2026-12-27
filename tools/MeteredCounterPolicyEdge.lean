import MeteredCounterPolicyContract

/-! A real call to a distinct deployed child. A claimed bit is usable
only if the single outgoing call edge at the original system cursor
has exactly that answer. Empty deployments are explicitly excluded. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {ctx : Context} {g target left tag : Nat}
variable {r : Receipt} {ops : List Op} {vs : List Nat}

def outgoing (g target left tag : Nat) (vs : List Nat) :=
  Op.invoke g target delegatedSelector [] left tag vs

theorem decodeCall (h : CallAt m g target) :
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


/-- All the observed data come from the memory which also passed the
CPU and builtin checks. The edge is an obligation for the paired caller. -/
theorem responseAt (h : CallAt m g target) (ordinary : ctx.emptyDeployments = false)
    {gas : Nat} (j : Journal m ctx r 7 [.read gas ownerKey target])
    (linked : r.ops.filter Op.edge = [outgoing g target left tag vs]) :
    Journal m ctx r 17 [.read gas ownerKey target,outgoing g target left tag vs] ∧
    left ≤ g-51000 ∧
    m.read ⟨3,13⟩ = some (word left) ∧ m.read ⟨3,14⟩ = some (word tag) ∧
    ∃ a b, m.read ⟨3,15⟩ = some (.relocatable a) ∧
      m.read ⟨3,16⟩ = some (.relocatable b) ∧ Buffer m a b vs := by
  obtain ⟨op,seen,rest⟩ := j.next h.kind
  rw [decodeCall h] at seen
  obtain ⟨args,spanOk,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨l,fuel,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨p,flag,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨data,cells,seen⟩ := Option.bind_eq_some_iff.mp seen
  have ok : callOp ctx g target delegatedSelector args l p data = some op := by
    simpa using seen
  rw [empty h spanOk,callOp,if_neg (by simp [ordinary])] at ok
  split at ok
  · rename_i limits
    rw [← Option.some.inj ok] at rest
    obtain ⟨tail,eq⟩ := rest.acceptedPrefix
    have matchEdge : l = left ∧ p = tag ∧ data = vs := by
      rw [eq] at linked
      simp [Op.edge,outgoing] at linked
      exact ⟨linked.1.1,linked.1.2.1,linked.1.2.2⟩
    obtain ⟨rfl,rfl,rfl⟩ := matchEdge
    exact ⟨rest,limits.2.2.1,wordScalar fuel,wordScalar flag,Buffer.of_span cells⟩
  · contradiction

#print axioms decodeCall
#print axioms responseAt
end MeteredCounter.Callback
