import HairyCairoChecker.SourceSierra.Fees.Interface
import HairyCairoChecker.SourceSierra.Transfer.Claim

/-!
# Read a payment on the actual program

Read all three balances on success. On a panic the leading padding cell
is distinct from the two pointers into recorded memory. The position of
the failed operation comes from the returned range-check pointer.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open HairyCairoChecker.V1.Target (gasLeft unwrap)
open CairoFee128 (Outcome Request Policy expected)
open Transfer (context)

/-- The outcome visible at the source boundary has no builtin pointer. -/
def answer : Outcome → EndToEnd.Outcome
  | .paid balances => ⟨.returned (balances.map Felt.ofNat'),0⟩
  | .panic _ words => ⟨.panicked (words.map Felt.ofNat'),0⟩

/-- The entry of the original program with the original typed arguments. -/
def Run (p : V1.Sierra) (rc : Fin (2^63)) (r : Request) (H : Sierra.RunContext)
    (vs : List Sierra.Value) : Prop :=
  Refine.Returns (recorded True p {}) H 0 (initial (Felt.ofNat' rc.val) r) vs

/-- The actual first result as a natural number, without a field alias. -/
def Stop (rc : Fin (2^63)) (vs : List Sierra.Value) (n : Nat) : Prop :=
  ∃ stop : Felt, vs.head? = some [stop] ∧ stop.val = rc.val + n

variable {p : V1.Sierra} {f : SFunc} {rc : Fin (2^63)} {r : Request}

private theorem dry (shape : layout p f) (vs : List Sierra.Value) : gasLeft p f vs = 0 := by
  obtain ⟨_,_,rets,_,_,_,a,b,_⟩ := shape
  exact gasLeft_none (by rw [rets]; simp [a,b]) vs

private theorem failed (shape : layout p f) (last word : Felt) :
    Reads True p .family f (context word).heap [[last],[1,0,100,101]] ⟨.panicked [word],0⟩ := by
  rw [← dry shape [[last],[1,0,100,101]]]
  refine .panicked rfl ?_ (fun _ => ?_)
  · obtain ⟨_,_,rets,_,_,_,_,_,sized⟩ := shape
    simp [selector,rets,sized]
  exact ⟨by change 1 < PRIME; decide +kernel, [last,1,0], 100, 101, rfl, rfl, fun
    | 0, _, h => by cases h; rfl
    | _ + 1, _, h => by cases h⟩

private theorem paid (shape : layout p f) (last a b c : Felt) :
    Reads True p .family f (context 0).heap [[last],[0,a,b,c]] ⟨.returned [a,b,c],0⟩ := by
  have tag : selector p .family f [[last],[0,a,b,c]] = 0 := by
    obtain ⟨_,_,rets,_,_,_,_,_,sized⟩ := shape
    simp [selector,rets,sized]
  have cells : results p .family f [[last],[0,a,b,c]] = [a,b,c] := by
    obtain ⟨_,_,rets,check,_,user,_,gas,sized⟩ := shape
    simp [results,rets,check,user,gas,sized,unwrap]
  have read := Reads.returned (full := True) (heap := (context 0).heap) tag
  rw [cells,dry shape] at read
  exact read

private theorem advance_nat (i : Nat) (small : i ≤ 4) :
    (advance (Felt.ofNat' rc.val) i).val = rc.val + i := by
  have base := rc.isLt
  induction i with
  | zero =>
    rw [advance,Felt.val_ofNat',Nat.mod_eq_of_lt]
    · rfl
    · rw [PRIME_eq]; omega
  | succ i ih =>
    rw [advance,Felt.val_add,ih (by omega)]
    change (rc.val + i + 1) % PRIME = rc.val + i.succ
    rw [Nat.mod_eq_of_lt]
    · rfl
    · rw [PRIME_eq]; omega

private theorem size (k : Policy) (input : Request) : (expected k input).checks ≤ 4 := by
  cases k <;> simp only [expected] <;> (repeat' split) <;> simp [Outcome.checks]

private theorem readRoute (shape : layout p f) (o : Outcome) (bound : o.checks ≤ 4)
    (path : CheckedRoute (recorded True p {}) 0 (initial (Felt.ofNat' rc.val) r)
      (Felt.ofNat' rc.val) o) :
    (∃ H vs, Run p rc r H vs ∧ Reads True p .family f H.heap vs (answer o)) ∧
    ∀ H vs, Run p rc r H vs → Stop rc vs o.checks := by
  cases o with
  | paid xs =>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | rest⟩⟩⟩ <;> try exact False.elim path
    simp only [CheckedRoute] at path
    exact ⟨⟨_,_,path.run,paid shape _ _ _ _⟩,fun H vs run =>
      ⟨_,path.forced H vs run,advance_nat _ bound⟩⟩
  | panic n words =>
    rcases words with _ | ⟨word,_ | rest⟩ <;> try exact False.elim path
    simp only [CheckedRoute] at path
    exact ⟨⟨_,_,path.run,failed shape _ _⟩,fun H vs run =>
      ⟨_,path.forced H vs run,advance_nat _ bound⟩⟩

/-- One witness and the range-check stop of every execution. -/
theorem possible {k : Policy} (shape : layout p f) (ok : recognizes k p = true)
    (base : Fin (2^63)) (input : Request) :
    (∃ H vs, Run p base input H vs ∧ Reads True p .family f H.heap vs (answer (expected k input))) ∧
    ∀ H vs, Run p base input H vs → Stop base vs (expected k input).checks :=
  readRoute shape _ (size k input) (routes _ _ ok)

end HairyCairoChecker.V1.SourceSierra.Fees
