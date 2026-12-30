import HairyCairoChecker.SierraCasm.MeteredSpan
import HairyCairoChecker.SierraCasm.AutomaticRun

/-!
# Public results from finite minimal-wrapper images

The replay memory reads zero outside its array. This makes a bare memory read
too weak to bind a zero calldata cell to the supplied bytes. Conversely the
trailing-arguments panic word is nonzero, so placement alone gives its array
bound. The returned frame and its ordering are derived from execution.
-/
namespace HairyCairoChecker.V1.MeteredWrapper

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Match supplied data against actual cells, without accepting zero extension. -/
def covers (image : Array Felt) : Nat → List Felt → Bool
  | _, [] => true
  | i, x :: xs => image[i]? == some x && covers image (i+1) xs

/-- The consumed cells lie in the original image and survive in replay memory. -/
theorem covers_cells {image : Array Felt} {i : Nat} {xs : List Felt}
    (ok : covers image i xs) (start : i ≤ image.size) :
    i + xs.length ≤ image.size ∧ Heap.Cells (Automatic.memoryAt image) i xs := by
  induction xs generalizing i with
  | nil => exact ⟨by simpa, trivial⟩
  | cons x xs ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq] at ok
    have inside : i < image.size := by
      apply Decidable.byContradiction
      intro absent
      rw [getElem?_neg image i absent] at ok
      cases ok.1
    obtain ⟨bound,cells⟩ := ih ok.2 inside
    exact ⟨by simp only [List.length_cons]; omega,by simp [Automatic.memoryAt,ok.1],cells⟩

/-- Nonzero cells cannot have come from the implicit zero padding. -/
theorem nonzero_bound {image : Array Felt} {ptr : Felt}
    (word : Automatic.memoryAt image ptr.val = some (Felt.ofInt MeteredLayout.trailing)) :
    ptr.val < image.size := by
  apply Decidable.byContradiction
  intro outside
  simp only [Automatic.memoryAt,getElem?_neg image ptr.val outside,Option.getD_none,
    Option.some.injEq] at word
  exact (show (0 : Felt) ≠ Felt.ofInt MeteredLayout.trailing by decide) word

/-- A panic payload is in the supplied array. Empty results read no cells.
The exact physical stack is retained to bind the range and System pointers. -/
def InImage (image : Array Felt) (t : Registers) (o : Observation) : Prop :=
  ∃ p q : Felt,
    (stackRef 6).eval (Automatic.memoryAt image) t =
      some [o.rc,o.gas,o.system,if o.failed then 1 else 0,p,q] ∧
    p.val + o.words.length = q.val ∧ covers image p.val o.words

/-- Every in-image result also decodes in the semantic heap. -/
theorem InImage.reads {image : Array Felt} {t : Registers} {o : Observation}
    (h : InImage image t o) : Reads (Automatic.memoryAt image) t o := by
  obtain ⟨p,q,stack,len,ok⟩ := h
  refine ⟨p,q,stack,len,?_⟩
  cases eq : o.words with
  | nil => trivial
  | cons x xs =>
    rw [eq] at ok
    have inside : p.val < image.size := by
      apply Decidable.byContradiction
      intro absent
      simp [covers,getElem?_neg image p.val absent] at ok
    exact (covers_cells ok (Nat.le_of_lt inside)).2

/-- The six return cells and the order of their pointers follow from the
checked run, without supplying a frame assertion, panic bit or result words. -/
theorem placed_image {p : Sierra} {md : Meta} {c : Casm} {cert : Cert} {r : Report}
    {image : Array Felt} {base : Nat} {s t : Registers}
    (h : AutomaticOutcome.check p c cert md = .ok r)
    (m : Matches (strictMeaning p md))
    (sizes : p.sizesOf [0,13,8,6] = .ok [1,1,1,2])
    (fixed : fixedAppends p r.envs = true) (on : appendsAt p 47 = true)
    (rc g sys a b : Felt) (room : g.val + 10000 < 2^64)
    (calldata : List Felt) (len : a.val + calldata.length = b.val)
    (small : image.size < PRIME)
    (run : Automatic.Run p c cert md r wrapper [[rc],[g],[sys],[a,b]]
      (Automatic.memoryAt image) base s t) :
    InImage image t (publicResult rc g sys calldata) := by
  obtain ⟨ptr,stack,word,_⟩ := placed h m sizes fixed on rc g sys a b room run
  unfold publicResult
  unfold result at stack
  split
  · next empty =>
    subst calldata
    have same : a = b := Fin.ext len
    rw [ite_eq_left same] at stack
    exact ⟨ptr,ptr,stack,rfl,rfl⟩
  · next nonempty =>
    have diff : a ≠ b := by
      rintro rfl
      exact nonempty (List.length_eq_zero_iff.mp (by omega))
    rw [ite_eq_right diff] at stack
    have inside := nonzero_bound (word diff)
    have bound : ptr.val + 1 < PRIME := Nat.lt_of_le_of_lt inside small
    have atCell := word diff
    rw [Automatic.memoryAt,getElem?_pos image ptr.val inside] at atCell
    refine ⟨ptr,ptr+1,stack,?_,?_⟩
    · rw [Felt.val_add,show (1 : Felt).val = 1 by decide,Nat.mod_eq_of_lt bound]
      rfl
    · change covers image ptr.val [Felt.ofInt MeteredLayout.trailing]
      simp only [covers,getElem?_pos image ptr.val inside,Bool.and_true,beq_iff_eq]
      exact atCell

/-- A caller supplies the calldata words and the starting pointer. The
end pointer must be their exact non-wrapping sum. Gas excludes precharge. -/
structure Input where
  /-- First range check slot. -/
  rc : Felt
  /-- Gas after the fixed 10,000 unit entry charge. -/
  gas : Felt
  /-- The inert System pointer, distinct in the argument layout. -/
  system : Felt
  /-- Start of the input span. -/
  lo : Felt
  /-- Exclusive end of the input span. -/
  hi : Felt
  /-- Actual words expected at the input span. -/
  calldata : List Felt

/-- Arguments in Sierra order, also used for replay of the exact CASM entry. -/
def Input.args (i : Input) : List Sierra.Value :=
  [[i.rc],[i.gas],[i.system],[i.lo,i.hi]]

/-- All public input conditions are decidable directly on the supplied array. -/
def Input.valid (i : Input) (image : Array Felt) : Bool :=
  decide (image.size < PRIME ∧ i.rc.val < image.size ∧ i.system.val ≤ image.size ∧
    i.gas.val + 10000 < 2^64 ∧ i.lo.val + i.calldata.length = i.hi.val ∧
    i.hi.val ≤ image.size) && covers image i.lo.val i.calldata

/-- Evidence includes exact typed inputs, a machine trace ending with RET,
the original calldata and the unique observable return or panic. -/
structure Complete (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (image : Array Felt)
    (steps : Nat) (i : Input) (o : Observation) : Prop where
  /-- The checker accepted this calldata and outer funding. -/
  input : i.valid image = true
  /-- The implicit arguments and span satisfy the semantic type. -/
  typed : TypedFlow.Typed MeteredLayout.inputs i.args
  /-- Every supplied argument cell is read back identically. -/
  unchanged : Heap.Cells (Automatic.memoryAt image) i.lo.val i.calldata
  /-- Returned words have witnesses inside the array. -/
  execution : ∃ r e t, AutomaticOutcome.check p c cert md = .ok r ∧
    Automatic.Machine p c cert md wrapper i.args image steps r e t ∧
    InImage image t o ∧ Frame (Automatic.memoryAt image) t ∧
    ∀ other, Reads (Automatic.memoryAt image) t other ↔ other = o
  /-- Decoding the outcome requires no choice of allocation. -/
  specified : o = publicResult i.rc i.gas i.system i.calldata

/-- An exact public contract for all admitted inputs and checked traces.
There is no return-frame or output-data hypothesis. -/
theorem complete_image {p : Sierra} {md : Meta} {c : Casm} {cert : Cert} {r : Report}
    {image : Array Felt} {steps e : Nat} {t : Registers} {i : Input}
    (h : AutomaticOutcome.check p c cert md = .ok r)
    (m : Matches (strictMeaning p md))
    (sizes : p.sizesOf [0,13,8,6] = .ok [1,1,1,2])
    (fixed : fixedAppends p r.envs = true) (on : appendsAt p 47 = true)
    (valid : i.valid image)
    (machine : Automatic.Machine p c cert md wrapper i.args image steps r e t) :
    Complete p c cert md image steps i (publicResult i.rc i.gas i.system i.calldata) := by
  have facts := valid
  simp only [Input.valid,Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨⟨small,_,_,room,len,stop⟩,bound⟩ := facts
  have out := placed_image h m sizes fixed on i.rc i.gas i.system i.lo i.hi room
    i.calldata len small machine.run
  have read := out.reads
  refine ⟨valid,admissible _ _ _ _ _ room,(covers_cells bound (by omega)).2,
    ⟨r,e,t,h,machine,out,?_,fun _ => ⟨fun other => other.unique read,fun eq => eq.symm ▸ read⟩⟩,rfl⟩
  obtain ⟨a,b,stack,n,_⟩ := read
  exact ⟨_,_,_,_,a,b,stack,by omega⟩

/-- Run all semantic checks on one image. The caller provides the step
count before the final RET. No proposed return tag or words are accepted. -/
def checkImage (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (image : Array Felt) (steps : Nat) (i : Input) :
    Except String {o : Observation // Complete p c cert md image steps i o} := do
  let ⟨m⟩ ← inspect p md
  match h : AutomaticOutcome.check p c cert md with
  | .error reason => throw reason
  | .ok r =>
    match sizes : p.sizesOf [0,13,8,6] with
    | .ok [1,1,1,2] =>
      if ok : i.valid image ∧ fixedAppends p r.envs = true ∧ appendsAt p 47 = true then
        let ⟨_,machine⟩ ← Automatic.machineRun p c cert md wrapper image steps i.args r
        return ⟨_,complete_image h m sizes ok.2.1 ok.2.2 ok.1 machine⟩
      else throw "OBL-METERED-IMAGE: invalid input or panic append"
    | _ => throw "OBL-METERED-IMAGE: unexpected frame sizes"

/-- Matching the public call and program suffices for equality across
different images, allocation addresses and trace lengths. -/
theorem Complete.unique {p : Sierra} {md : Meta} {c : Casm} {cert : Cert}
    {a b : Array Felt} {m n : Nat} {i : Input} {x y : Observation}
    (left : Complete p c cert md a m i x) (right : Complete p c cert md b n i y) : x = y :=
  left.specified.trans right.specified.symm

end HairyCairoChecker.V1.MeteredWrapper
