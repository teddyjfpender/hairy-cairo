import HairyCairoChecker.SourceSierra.Transfer.Declarations
import HairyCairoChecker.SourceSierra.Fees.Reading

/-!
# Split and surcharge on one original Sierra program

A constructed returning run supplies a source outcome. The source validator
then pins the public results of all recorded returns. The route proof pins
the arithmetic stop even on two errors with the same public panic word.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open CairoFee128 (Policy Request expected)

/-- The declarations for a three-balance entry with a shared jump.
The first operation of a surcharge is addition. -/
def declarations (k : Policy) : Transfer.Layout :=
  ⟨true,decide (k = .surcharge),53,sites k⟩

/-- **The exact fee claim.** The source observes three balances or a full
panic array. The first implicit Sierra result identifies the number of
attempted operations on both success and failure. -/
structure Exact (k : Policy) (src : ByteArray) (p : V1.Sierra) : Prop where
  /-- One entry with the specified arithmetic, arguments and return order. -/
  file : File k src
  /-- Ordinary source-to-Sierra validation, with its stated memory rules. -/
  checked : Validated p {} .family src [(0,0)]
  /-- The original declarations, helper signatures and typed sites. -/
  resolved : (declarations k).Resolved p
  /-- The instructions and helpers of this policy on the supplied program. -/
  instructions : recognizes k p = true
  /-- Each input has a corresponding source call and recorded Sierra run.
  Every recorded return has the expected data and range-check stop. -/
  payments : ∃ (f : SFunc) (L : Link p src [(0,0)]),
    p.funcs[0]? = some f ∧ layout p f ∧
    ∀ (rc : Fin (2^63)) (r : Request), ∃ j : Call src,
      j.1.val = invocation r ∧ j.2.val = rc.val ∧ (L.place j).f = f ∧
      (L.place j).args = arguments (Felt.ofNat' rc.val) r ∧
      (source src).possible src j (answer (expected k r)) ∧
      (∃ H vs, Run p rc r H vs) ∧
      ∀ H vs, Run p rc r H vs →
        Reads True p .family f H.heap vs (answer (expected k r)) ∧ Stop rc vs (expected k r).checks

variable {k : Policy} {p : V1.Sierra} {src : ByteArray} {f : SFunc}

/-- A successful source check and an exact listing suffice for all inputs,
without a CASM image or an assumption about allocation placement. -/
theorem exact_result (valid : Validated p {} .family src [(0,0)]) (file : File k src)
    (ids : (declarations k).Resolved p)
    (fn : p.funcs[0]? = some f) (shape : layout p f) (ok : recognizes k p = true) :
    Exact k src p := by
  obtain ⟨L,follows,_⟩ := valid.follows
  refine ⟨file,valid,ids,ok,f,L,fn,shape,?_⟩
  intro rc r
  obtain ⟨j,calls,base,same,args⟩ := linked file fn shape L rc r
  have shows := follows True j
  rw [same,args,shape.1,shape.2.1] at shows
  obtain ⟨⟨H,vs,run,reading⟩,stops⟩ := possible shape ok rc r
  obtain ⟨_,o,atSource,agrees⟩ := shows H vs run
  obtain rfl := Transfer.reads_unique agrees reading
  refine ⟨j,calls,base,same,args,atSource,⟨H,vs,run⟩,?_⟩
  intro heap values actual
  obtain ⟨_,other,exhibits,reads⟩ := shows heap values actual
  rw [← source_unique j _ _ atSource exhibits] at reads
  exact ⟨reads,stops heap values actual⟩

/-- Every actual recorded return has a reading. Its first result records
the number of checks, independently of the chosen array allocation. -/
theorem Exact.readable (ok : Exact k src p) {rc : Fin (2^63)} {r : Request}
    {H : Sierra.RunContext} {vs : List Sierra.Value} (entry : p.funcs[0]? = some f)
    (run : Run p rc r H vs) :
    Reads True p .family f H.heap vs (answer (expected k r)) ∧ Stop rc vs (expected k r).checks := by
  obtain ⟨g,_,atZero,_,all⟩ := ok.payments
  obtain rfl := Option.some.inj (atZero.symm.trans entry)
  obtain ⟨_,_,_,_,_,_,_,agree⟩ := all rc r
  exact agree _ _ run

/-- A different result or a different check count is impossible. -/
theorem Exact.only (ok : Exact k src p) {rc : Fin (2^63)} {r : Request}
    {H : Sierra.RunContext} {vs : List Sierra.Value} {o : EndToEnd.Outcome} {n : Nat}
    (entry : p.funcs[0]? = some f) (run : Run p rc r H vs) (read : Reads True p .family f H.heap vs o)
    (stop : Stop rc vs n) : o = answer (expected k r) ∧ n = (expected k r).checks := by
  obtain ⟨agrees,last,first,value⟩ := ok.readable entry run
  obtain ⟨seen,cell,count⟩ := stop
  cases Option.some.inj (cell.symm.trans first)
  exact ⟨Transfer.reads_unique read agrees, Nat.add_left_cancel (count.symm.trans value)⟩

end HairyCairoChecker.V1.SourceSierra.Fees
