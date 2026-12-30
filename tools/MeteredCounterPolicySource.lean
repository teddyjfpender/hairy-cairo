import MeteredCounterActions
import MeteredCounterLiteral
import MeteredCounterPolicyProgress

/-! Source-level decrease with a separately deployed, checked boolean policy.
The parent receipt supplies every exchange. The child receipt must supply
the reply and gas on the unique call edge. The ordinary empty-registry
correspondence theorem does not use this interpretation of a call. -/
namespace MeteredCounter.Source.Live
open HairyCairoSpec
open CairoVM.Contracts.Metered
open MeteredCounter.Callback

/-- Reject operations outside this path instead of dropping them. -/
def fromOp : Op → Option (EndToEnd.Event EndToEnd.Request EndToEnd.Reply)
  | .read g k v => some (event storageRead (readArg (word k)) g (g-5000) (.done [[word v]]))
  | .write g k v => some (event storageWrite (writeArg (word k) v) g (g-5000) (.done []))
  | .emit g ks vs => some (event emitEvent [ks.map word,vs.map word] g (g-1000) (.done []))
  | .storageFailure g k (some v) =>
    some (event storageWrite (writeArg (word k) v) g g (.failed [word (ascii "Syscall out of gas")]))
  | .eventFailure g ks vs =>
    some (event emitEvent [ks.map word, vs.map word] g g (.failed [word (ascii "Syscall out of gas")]))
  | .invoke g target sel args left 0 vs =>
    some (event callContract [[word target], [word sel], args.map word] g left (.done [vs.map word]))
  | _ => none

def runs (hash : Contract.Hash) (amount : Nat) (parent : Receipt) : Prop :=
  ∃ t, parent.ops.mapM fromOp = some t ∧
    decAction.Shows hash [] [] [word amount] t
      (if parent.outcome.panic then .panicked (parent.outcome.words.map word)
       else .returned (parent.outcome.words.map word))

/-- The gas thresholds are selected by the actual metered receipt
definition. Both the refused operation and any preceding write must appear. -/
theorem result_runs {s : World} {amount : Nat} (hash : Contract.Hash)
    (budget left : Nat) (allow : Bool) (valid : s.get key < 2^128)
    (fits : amount < 2^128) (addr : s.get ownerKey < 2^251) :
    runs hash amount (result s amount budget left allow) := by
  cases allow
  · exact ⟨_,rfl,denied fits addr⟩
  · simp only [result,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split <;> try split <;> try split
    · exact ⟨_,rfl,shortfall fits addr valid (by assumption)⟩
    · exact ⟨_,rfl,no_write fits addr valid (by omega)⟩
    · exact ⟨_,rfl,no_event fits addr valid (by omega)⟩
    · exact ⟨_,rfl,allowed fits addr valid (by omega)⟩

/-- Bind both selectors and the parent action to the original reader. -/
def selected : Prop :=
  read Literal.bytes = .ok counter ∧ decEntry ∈ counter.entries ∧
    decEntry.act = .ok decAction ∧ decEntry.selector.val = external228.selector ∧
    callback.val = Policy.method.selector

theorem selects : selected :=
  ⟨accepts_sound Literal.reader, .tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

/-- No supplied reply premise. For each ready request the policy proof
constructs the checked pair. For every accepted pair the source consumes
the actual caller journal, and the child rollback and parent state agree. -/
theorem source_pair (hash : Contract.Hash) (j : Job) (allow : Bool)
    (parent child : Receipt) (published : World) :
    (∃ x : Execution, verify j allow x ∧ x.receipt = parent ∧ x.callback = child ∧
      x.policyAfter = published) ↔
    Ready j allow ∧ parent = expected j.before j.amount j.budget allow ∧
      child = Policy.response allow j.policyBefore (childBudget j.budget) ∧
      published = j.policyBefore ∧ selected ∧ runs hash j.amount parent ∧
      parent.after = (if allow ∧ j.amount ≤ j.before.get key ∧ 131870 ≤ j.budget
        then committedWorld j.before j.amount else j.before) := by
  rw [exact_funded]
  constructor
  · rintro ⟨ready,rfl,rfl,rfl⟩
    exact ⟨ready,rfl,rfl,rfl,selects,result_runs hash _ _ _ ready.value ready.amount ready.address,
      charge _ _ _ _ ready.funded⟩
  · rintro ⟨ready,r,c,p,_⟩
    exact ⟨ready,r,c,p⟩

#print axioms selects
#print axioms result_runs
#print axioms source_pair
end MeteredCounter.Source.Live
