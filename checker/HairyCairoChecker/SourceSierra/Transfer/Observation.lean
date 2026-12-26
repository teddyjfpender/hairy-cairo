import HairyCairoChecker.SourceSierra.Transfer.Report
import HairyCairoChecker.SourceSierra.Transfer.Public

/-!
# Observe a transfer independently of the host or VM

Preserve the status and all public cells. The source relation uses the actual
invocation and source bytes. The Sierra relation reads every cell of a panic
from this run's recorded heap. Each relation satisfies the same public contract
for every input and range-check base.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open CairoTransfer128 (Request Observation Meets expected)

/-- Leave non-returning or malformed executions distinct from a panic. -/
def observe (o : EndToEnd.Outcome) : Option Observation :=
  match o.ending with
  | .returned xs => some (.returned (xs.map Fin.val))
  | .panicked xs => some (.panicked (xs.map Fin.val))
  | _ => none

/-- The actual source function at entry zero on this input. -/
def SourceView (src : ByteArray) (rc : Fin (2^63)) (r : Request) (answer : Observation) : Prop :=
  ∃ j : Call src, ∃ o, j.1.val = invocation r.payer r.payee r.amount ∧ j.2.val = rc.val ∧
    (source src).possible src j o ∧ observe o = some answer

/-- A recorded return of the actual Sierra program with its own heap. -/
def SierraView (p : V1.Sierra) (rc : Fin (2^63)) (r : Request) (answer : Observation) : Prop :=
  ∃ f : SFunc, ∃ H vs o, p.funcs[0]? = some f ∧ Run p rc r.payer r.payee r.amount H vs ∧
    Reads True p .family f H.heap vs o ∧ observe o = some answer

private theorem small (n : Nat) (bound : n < 2^128) : (Felt.ofNat' n).val = n := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans bound (show 2^128 < PRIME by decide))]

/-- The successful values are natural balances. Neither addition nor
subtraction uses a field reduction on the payment branch. -/
theorem observe_outcome (r : Request) :
    observe (outcome r.payer r.payee r.amount) = some (expected r) := by
  unfold outcome expected
  split
  · rfl
  · split
    · rfl
    · rename_i room
      have left := small (r.payer.val - r.amount.val)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.payer.isLt)
      have right := small (r.payee.val + r.amount.val) (Nat.lt_of_not_ge room)
      simp only [observe, List.map_cons, List.map_nil, left, right]

variable {src : ByteArray} {p : V1.Sierra} {rc : Fin (2^63)}

/-- The projection is defined for every possible result of this source call.
In particular, a diverging or malformed ending cannot be silently dropped. -/
theorem Exact.source_observed (ok : Exact src p) (r : Request) {j : Call src} {o : EndToEnd.Outcome}
    (inv : j.1.val = invocation r.payer r.payee r.amount) (run : (source src).possible src j o) :
    observe o = some (expected r) := by
  obtain ⟨_,_,_,_,all⟩ := ok.transfers
  obtain ⟨k,call,atK,_,_,possible,_⟩ := all ⟨j.2.val,j.2.property⟩ r.payer r.payee r.amount
  have same : k = j := Prod.ext (Subtype.ext (call.trans inv.symm)) (Subtype.ext atK)
  subst k
  rw [source_unique j _ _ run possible,observe_outcome]

/-- Every typed input really has a source observation and there are no others. -/
theorem Exact.source_view (ok : Exact src p) (base : Fin (2^63)) : Meets (SourceView src base) := by
  intro r answer
  constructor
  · rintro ⟨_,_,call,_,possible,seen⟩
    exact Option.some.inj (seen.symm.trans (ok.source_observed r call possible))
  · rintro rfl
    obtain ⟨_,_,_,_,all⟩ := ok.transfers
    obtain ⟨j,inv,atBase,_,_,possible,_⟩ := all base r.payer r.payee r.amount
    exact ⟨j,_,inv,atBase,possible,observe_outcome r⟩

/-- Every recorded returning run has a reading, without assuming a successful
projection or an independently supplied array address. -/
theorem Exact.readable (ok : Exact src p) (r : Request) {f : SFunc}
    {H : Sierra.RunContext} {vs : List Sierra.Value} (atZero : p.funcs[0]? = some f)
    (run : Run p rc r.payer r.payee r.amount H vs) :
    ∃ o, Reads True p .family f H.heap vs o ∧ observe o = some (expected r) := by
  obtain ⟨g,_,entry,_,all⟩ := ok.transfers
  obtain rfl := Option.some.inj (entry.symm.trans atZero)
  obtain ⟨_,_,_,_,_,_,_,agrees⟩ := all rc r.payer r.payee r.amount
  exact ⟨_,agrees _ _ run,observe_outcome r⟩

/-- Existence uses a constructed recorded run. Any reading of any recorded
return for the same input must give the same complete list. -/
theorem Exact.sierra_view (ok : Exact src p) (base : Fin (2^63)) : Meets (SierraView p base) := by
  intro r answer
  constructor
  · rintro ⟨f,H,vs,o,entry,run,read,seen⟩
    rw [ok.only entry run read, observe_outcome] at seen
    exact Option.some.inj seen.symm
  · rintro rfl
    obtain ⟨f,_,entry,_,all⟩ := ok.transfers
    obtain ⟨_,_,_,_,_,_,⟨H,vs,run⟩,agrees⟩ := all base r.payer r.payee r.amount
    exact ⟨f,H,vs,_,entry,run,agrees _ _ run,observe_outcome r⟩

/-- Recover both public contracts from a successful check of these original inputs. -/
theorem accept_public {sierra receipt : Lean.Json} (ok : accept src sierra = .ok receipt)
    (parsed : V1.Sierra.parse sierra = .ok p) (base : Fin (2^63)) :
    Meets (SourceView src base) ∧ Meets (SierraView p base) := by
  have checked := ((accept_original ok).program parsed).2
  exact ⟨checked.source_view base,checked.sierra_view base⟩

end HairyCairoChecker.V1.SourceSierra.Transfer
