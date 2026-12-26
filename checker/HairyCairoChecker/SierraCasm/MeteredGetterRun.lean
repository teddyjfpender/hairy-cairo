import HairyCairoChecker.SierraCasm.MeteredGetterCheck
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # A finite witness for a stock getter

Automatic.memoryAt fills memory with zeros beyond the image. Check the
storage record in the finite image too and prove that the result word is
read there, even when the expected word is zero. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Concrete acceptance binds the supplied compiler inputs, the entire machine
image, the external storage view and the number of steps before the last RET. -/
structure Execution (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (rc sys a : Felt) (b : Nat) (s : Storage) (owner : Felt)
    (image : Array Felt) (steps e : Nat) (t : Registers) : Prop where
  /-- All static premises are checked together. -/
  compiler : Verified p c cert md r
  /-- The request and reply have actual cells in the supplied image. -/
  record : Paid (fun i => image[i]?) sys b s owner
  /-- The same external contract holds in the machine's total memory. -/
  handler : Paid (Automatic.memoryAt image) sys b s owner
  /-- Execution of every step, including the actual RET. -/
  machine : Automatic.Machine p c cert md entry [[rc],[initial b],[sys],[a,a]] image steps r e t
  /-- Both span endpoints are in order and the single cell is assigned. -/
  result : ∃ ptr : Felt, (stackRef 6).eval (Automatic.memoryAt image) t =
      some [rc+2,left b,sys+7,0,ptr,ptr+1] ∧
    ptr.val+1 = (ptr+1).val ∧ image[ptr.val]? = some (s owner slot)
  /-- Exact public effect after reading the span. -/
  reads : ∀ o, MeteredWrapper.Reads (Automatic.memoryAt image) t o ↔ o = expected rc sys b s owner

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Verify the paid getter, including the storage record and allocation bounds.
The exact logical result follows from the program proof, without comparing
against an externally supplied response. -/
def Verified.run (h : Verified p c cert md r) (rc sys a : Felt) (b : Nat) (s : Storage)
    (owner : Felt) (image : Array Felt) (steps : Nat) :
    Except String {et : Nat × Registers //
      Execution p c cert md r rc sys a b s owner image steps et.1 et.2} := do
  let mem := Automatic.memoryAt image
  if pay : Paid (fun i => image[i]?) sys b s owner ∧ Paid mem sys b s owner then
    let ⟨(e,t),machine⟩ ← Automatic.machineRun p c cert md entry image steps
      [[rc],[initial b],[sys],[a,a]] r
    match raw : (stackRef 6).eval mem t with
    | some [_,_,_,_,lo,hi] =>
      if valid : lo.val ≤ hi.val ∧ hi.val ≤ image.size then
        return ⟨(e,t),by
          have frame : MeteredWrapper.Frame mem t := ⟨_,_,_,_,_,_,raw,valid.1⟩
          refine ⟨h,pay.1,pay.2,machine,?_,h.public_iff pay.2 rc a machine.run frame⟩
          obtain ⟨ptr,stack,data,_⟩ := h.placed pay.2 rc a machine.run
          have eq := Option.some.inj (raw.symm.trans stack)
          simp only [List.cons.injEq, and_true] at eq
          obtain ⟨_,_,_,_,rfl,rfl⟩ := eq
          have len := MeteredWrapper.unwrap valid.1
          refine ⟨_,stack,len,?_⟩
          have inside : lo.val < image.size := by omega
          simpa [mem,Automatic.memoryAt,Array.getElem?_eq_getElem inside] using data⟩
      else throw "getter span outside the supplied image"
    | _ => throw "missing getter return frame"
  else throw "missing or inconsistent paid storage record"

end HairyCairoChecker.V1.MeteredRead
