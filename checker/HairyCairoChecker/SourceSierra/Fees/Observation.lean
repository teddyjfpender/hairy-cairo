import HairyCairoChecker.SourceSierra.Fees.Report
import HairyCairoChecker.SourceSierra.Transfer.Observation

/-!
# Apply a checked fee policy to a caller's natural balances

The source reads status and public data. Sierra also exposes the number
of attempted arithmetic operations in its range-check result. Keep the
two observations distinct.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open CairoFee128 (Policy Request Outcome Meets expected)
open CairoTransfer128 (Observation)
open Transfer (observe)

/-- Omit the implicit builtin when comparing to the source result. -/
def data : Outcome → Observation
  | .paid values => .returned values
  | .panic _ words => .panicked words

/-- The actual source call, including its complete public data. -/
def SourceView (src : ByteArray) (rc : Fin (2^63)) (r : Request) (result : Observation) : Prop :=
  ∃ j : Call src, ∃ o, j.1.val = invocation r ∧ j.2.val = rc.val ∧
    (source src).possible src j o ∧ observe o = some result

/-- The actual first result, tag and complete public data of a recorded return. -/
def SierraView (p : V1.Sierra) (rc : Fin (2^63)) (r : Request) (result : Outcome) : Prop :=
  ∃ f : SFunc, ∃ H vs o, p.funcs[0]? = some f ∧ Run p rc r H vs ∧
    Reads True p .family f H.heap vs o ∧ Stop rc vs result.checks ∧ observe o = some (data result)

private theorem data_inj {x y : Outcome} (h : data x = data y) (count : x.checks = y.checks) :
    x = y := by
  cases x <;> cases y <;> simp_all only [data,Outcome.checks,Observation.returned.injEq,
    Observation.panicked.injEq,reduceCtorEq]

private theorem small (x : Nat) (bound : x < 2^128) : (Felt.ofNat' x).val = x :=
  Transfer.value ⟨x,bound⟩

private theorem observe_expected (k : Policy) (r : Request) :
    observe (answer (expected k r)) = some (data (expected k r)) := by
  have payer := r.payer.isLt
  cases k <;> simp only [expected] <;> (repeat' split) <;> try rfl
  all_goals
    simp only [observe,answer,data,List.map_cons,List.map_nil]
    simp only [Option.some.injEq,Observation.returned.injEq,List.cons.injEq,and_true]
    exact ⟨small _ (by omega),small _ (by omega),small _ (by omega)⟩

variable {k : Policy} {src : ByteArray} {p : V1.Sierra} {rc : Fin (2^63)} {r : Request}

/-- Every possible outcome of the call has this status and the exact natural cells. -/
theorem Exact.source_observed (ok : Exact k src p) {j : Call src} {o : EndToEnd.Outcome}
    (inv : j.1.val = invocation r) (run : (source src).possible src j o) :
    observe o = some (data (expected k r)) := by
  obtain ⟨_,_,_,_,all⟩ := ok.payments
  obtain ⟨q,call,atBase,_,_,possible,_⟩ := all ⟨j.2.val,j.2.property⟩ r
  have same : q = j := Prod.ext (Subtype.ext (call.trans inv.symm)) (Subtype.ext atBase)
  subst q
  rw [source_unique j _ _ run possible,observe_expected]

/-- The public source observation exists and has no alternatives. -/
theorem Exact.source_view (ok : Exact k src p) (base : Fin (2^63)) (input : Request)
    (result : Observation) : SourceView src base input result ↔ result = data (expected k input) := by
  constructor
  · rintro ⟨_,_,call,_,possible,seen⟩
    exact Option.some.inj (seen.symm.trans (ok.source_observed call possible))
  · rintro rfl
    obtain ⟨_,_,_,_,all⟩ := ok.payments
    obtain ⟨j,inv,atBase,_,_,possible,_⟩ := all base input
    exact ⟨j,_,inv,atBase,possible,observe_expected k input⟩

/-- The complete natural contract holds on Sierra, including the first
failure index read from the range-check stop. -/
theorem Exact.sierra_view (ok : Exact k src p) (base : Fin (2^63)) : Meets k (SierraView p base) := by
  intro input result
  constructor
  · rintro ⟨f,H,vs,o,entry,run,read,stop,seen⟩
    obtain ⟨rfl,count⟩ := ok.only entry run read stop
    exact data_inj (Option.some.inj (seen.symm.trans (observe_expected k input))) count
  · rintro rfl
    obtain ⟨f,_,entry,_,all⟩ := ok.payments
    obtain ⟨_,_,_,_,_,_,⟨H,vs,run⟩,shows⟩ := all base input
    obtain ⟨read,stop⟩ := shows H vs run
    exact ⟨f,H,vs,_,entry,run,read,stop,observe_expected k input⟩

/-- Apply an accepted receipt to both the original source and parsed Sierra file. -/
theorem accept_public {sierra result : Lean.Json} (ok : accept k src sierra = .ok result)
    (parsed : V1.Sierra.parse sierra = .ok p) (base : Fin (2^63)) :
    (∀ input result, SourceView src base input result ↔ result = data (expected k input)) ∧
    Meets k (SierraView p base) := by
  have verified := (accept_exact ok parsed).2
  exact ⟨verified.source_view base,verified.sierra_view base⟩

end HairyCairoChecker.V1.SourceSierra.Fees
