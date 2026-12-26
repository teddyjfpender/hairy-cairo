import HairyCairoChecker.SourceSierra.Transfer.Interface
import HairyCairoChecker.SourceSierra.EndToEnd

/-!
# Exact debit-first panic words, before CASM

The recorded Sierra semantics requires a run to store the element at each
array append. Every triple of inputs has such a run. Its result identifies
the unique source outcome, and every other recorded run shows exactly that
outcome. The ordinary Sierra relation does not specify these memory cells.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open HairyCairoChecker.V1.Target (gasLeft unwrap)

/-- Subtract before adding. An unsuccessful transfer exposes one word. -/
def outcome (payer payee amount : Word) : EndToEnd.Outcome :=
  if payer.val < amount.val then ⟨.panicked [debit], 0⟩
  else if 2^128 ≤ payee.val + amount.val then ⟨.panicked [credit], 0⟩
  else ⟨.returned [Felt.ofNat' (payer.val - amount.val), Felt.ofNat' (payee.val + amount.val)], 0⟩

/-- The actual Sierra call. The input and output sides share one context. -/
def Run (p : V1.Sierra) (rc : Fin (2^63)) (x y z : Word) (H : Sierra.RunContext)
    (vs : List Sierra.Value) : Prop :=
  Refine.Returns (recorded True p {}) H 0
    (Refine.Env.ofList [0,1,2,3] (arguments (Felt.ofNat' rc.val) x y z)) vs

/-- **The transfer claim.** Source entry zero and Sierra entry zero. A call of
the supplied bytes with any u128 triple has the stated outcome. There is
a recorded Sierra run and every such run gives exactly that outcome. On a
panic `Reads True` requires the exact word from this run's memory. -/
structure Exact (src : ByteArray) (p : V1.Sierra) : Prop where
  /-- A single function with the checked input and return types. -/
  file : File src
  /-- Keep the original claim, including its rules for inputs and readable results. -/
  checked : Validated p {} .family src [(0,0)]
  /-- An actual call and an execution for each triple, and the result of every execution. -/
  transfers : ∃ (f : SFunc) (L : Link p src [(0,0)]),
    p.funcs[0]? = some f ∧ layout p f ∧
    ∀ (rc : Fin (2^63)) (x y z : Word), ∃ j : Call src,
      j.1.val = invocation x y z ∧ j.2.val = rc.val ∧ (L.place j).f = f ∧
      (L.place j).args = arguments (Felt.ofNat' rc.val) x y z ∧
      (source src).possible src j (outcome x y z) ∧
      (∃ H vs, Run p rc x y z H vs) ∧
      ∀ H vs, Run p rc x y z H vs → Reads True p .family f H.heap vs (outcome x y z)

variable {p : V1.Sierra} {src : ByteArray} {f : SFunc}

/-- With the complete panic words, reading a returning run is unambiguous. -/
theorem reads_unique {heap : Sierra.Heap} {vs : List Sierra.Value} {a b : EndToEnd.Outcome}
    (ha : Reads True p .family f heap vs a) (hb : Reads True p .family f heap vs b) : a = b := by
  cases ha with
  | returned zero =>
    cases hb with
    | returned => rfl
    | panicked _ one => exact absurd (zero.symm.trans one) (by decide)
  | panicked _ one first =>
    cases hb with
    | returned zero => exact absurd (zero.symm.trans one) (by decide)
    | panicked _ _ second => rw [PanicWords.unique (first trivial) (second trivial)]

private theorem dry (shape : layout p f) (vs : List Sierra.Value) :
    gasLeft p f vs = 0 := by
  obtain ⟨_, _, rets, _, _, _, a, b, _⟩ := shape
  exact gasLeft_none (by rw [rets]; simp [a,b]) vs

private theorem failed (shape : layout p f) (rc word : Felt) :
    Reads True p .family f (context word).heap [[rc], [1,100,101]] ⟨.panicked [word],0⟩ := by
  rw [← dry shape [[rc], [1,100,101]]]
  refine .panicked rfl ?_ (fun _ => ?_)
  · obtain ⟨_, _, rets, _, _, _, _, _, sized⟩ := shape
    simp [selector,rets,sized]
  exact ⟨by change 1 < PRIME; decide +kernel, [rc,1], 100, 101, rfl, rfl, fun
    | 0, _, h => by cases h; rfl
    | _ + 1, _, h => by cases h⟩

private theorem paid (shape : layout p f) (rc a b : Felt) :
    Reads True p .family f (context 0).heap [[rc], [0,a,b]] ⟨.returned [a,b],0⟩ := by
  have tag : selector p .family f [[rc],[0,a,b]] = 0 := by
    obtain ⟨_, _, rets, _, _, _, _, _, sized⟩ := shape
    simp [selector,rets,sized]
  have cells : results p .family f [[rc],[0,a,b]] = [a,b] := by
    obtain ⟨_, _, rets, check, _, user, _, gas, sized⟩ := shape
    simp [results,rets,check,user,gas,sized,unwrap]
  have read := Reads.returned (full := True) (heap := (context 0).heap) tag
  rw [cells,dry shape] at read
  exact read

/-- Construct a recorded run with the stated answer on each possible path.
The first two comparisons include their exact boundary values. -/
theorem possible (ok : recognizes p {} = true) (shape : layout p f)
    (rc : Fin (2^63)) (x y z : Word) :
    ∃ H vs, Run p rc x y z H vs ∧ Reads True p .family f H.heap vs (outcome x y z) := by
  let base := Felt.ofNat' rc.val
  unfold outcome
  split
  · next short =>
    exact ⟨_, _, recorded_run ok (debit_run base x y z short), failed shape _ _⟩
  · next funds =>
    split
    · next overflow =>
      exact ⟨_, _, recorded_run ok (credit_run base x y z (Nat.le_of_not_lt funds) overflow),
        failed shape _ _⟩
    · next room =>
      exact ⟨_, _, recorded_run ok (paid_run base x y z (Nat.le_of_not_lt funds)
        (Nat.lt_of_not_ge room)), paid shape _ _ _⟩

/-- A consumer need not unpack the call table to exclude an incorrect panic
word. No other payload can describe a recorded returning run. -/
theorem Exact.only (verified : Exact src p) {rc : Fin (2^63)} {x y z : Word}
    {H : Sierra.RunContext} {vs : List Sierra.Value} {o : EndToEnd.Outcome}
    (entry : p.funcs[0]? = some f) (run : Run p rc x y z H vs)
    (read : Reads True p .family f H.heap vs o) : o = outcome x y z := by
  obtain ⟨g,_,atZero,_,all⟩ := verified.transfers
  have same := Option.some.inj (atZero.symm.trans entry)
  subst g
  obtain ⟨_,_,_,_,_,_,_,agree⟩ := all rc x y z
  exact reads_unique read (agree _ _ run)

/-- Strengthen the checked source relation without a CASM artifact or placement. -/
theorem exact_result (valid : Validated p {} .family src [(0,0)]) (file : File src)
    (fn : p.funcs[0]? = some f) (shape : layout p f) (ok : recognizes p {} = true) :
    Exact src p := by
  obtain ⟨L,follows,_⟩ := valid.follows
  refine ⟨file,valid,f,L,fn,shape,?_⟩
  intro rc x y z
  obtain ⟨j,calls,base,same,args⟩ := linked file fn shape L rc x y z
  have shows := follows True j
  rw [same, args, shape.1, shape.2.1] at shows
  obtain ⟨H,vs,run,reading⟩ := possible ok shape rc x y z
  obtain ⟨_,o,atSource,agrees⟩ := shows H vs run
  obtain rfl := reads_unique agrees reading
  refine ⟨j,calls,base,same,args,atSource,⟨H,vs,run⟩,?_⟩
  intro heap values actual
  obtain ⟨_,other,exhibits,reads⟩ := shows heap values actual
  rwa [source_unique j _ _ atSource exhibits]

end HairyCairoChecker.V1.SourceSierra.Transfer
