import HairyCairoChecker.SierraCasm.MeteredPayload
import HairyCairoSpec.Casm.Access

/-! # Allocation-independent public results

The six raw return cells contain two pointers. Compare the actual words between
them, excluding wraparound. Ownership and freshness are separate questions. -/

namespace HairyCairoChecker.V1.MeteredWrapper

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Public return after reading the span. -/
structure Observation where
  /-- Advanced range check pointer. -/
  rc : Felt
  /-- Gas after this call. -/
  gas : Felt
  /-- System at the return. -/
  system : Felt
  /-- Which arm of the result was taken. -/
  failed : Bool
  /-- Actual return or panic data. -/
  words : List Felt
  deriving DecidableEq

/-- A six-cell frame whose span does not wrap. No expected selector, contents
or length is part of this premise. -/
def Frame (mem : Memory) (t : Registers) : Prop :=
  ∃ rc gas sys tag p q : Felt, (stackRef 6).eval mem t = some [rc,gas,sys,tag,p,q] ∧ p.val ≤ q.val

/-- Decode the complete public return, including what the pointers denote. -/
def Reads (mem : Memory) (t : Registers) (o : Observation) : Prop :=
  ∃ p q : Felt,
    (stackRef 6).eval mem t = some [o.rc,o.gas,o.system,if o.failed then 1 else 0,p,q] ∧
    p.val + o.words.length = q.val ∧ Heap.Cells mem p.val o.words

/-- Decoding is unambiguous in any memory, even without an execution. -/
theorem Reads.unique {mem : Memory} {t : Registers} {a b : Observation}
    (left : Reads mem t a) (right : Reads mem t b) : a = b := by
  obtain ⟨x,y,z,f,xs⟩ := a
  obtain ⟨u,v,w,g,ys⟩ := b
  obtain ⟨p,q,stack,len,data⟩ := left
  obtain ⟨p',q',stack',len',data'⟩ := right
  have eq := Option.some.inj (stack.symm.trans stack')
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl,rfl,rfl,tag,rfl,rfl⟩ := eq
  have same : f = g := by
    cases f <;> cases g <;> simp [show (0 : Felt) ≠ 1 by decide, show (1 : Felt) ≠ 0 by decide] at *
  have words : xs = ys := Heap.Cells.unique data data' (Nat.add_left_cancel (len.trans len'.symm))
  cases same
  cases words
  rfl

private theorem cells {before mem : Memory} (ext : before.Le mem)
    {a : Nat} {xs : List Felt} (bound : Heap.Cells before a xs) : Heap.Cells mem a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨ext _ _ bound.1,ih bound.2⟩

/-- An ordered one-cell field span is also one cell in natural memory. -/
theorem unwrap {p : Felt} (le : p.val ≤ (p+1).val) : p.val + 1 = (p+1).val := by
  rw [Felt.val_add, show (1 : Felt).val = 1 by decide] at le ⊢
  by_cases good : p.val + 1 < PRIME
  · exact (Nat.mod_eq_of_lt good).symm
  have edge : p.val + 1 = PRIME := by have := p.isLt; omega
  rw [edge,Nat.mod_self] at le
  have := PRIME_eq
  omega

/-- The public specification depends on calldata alone once the implicit
arguments are fixed. No output pointer appears in the specification. -/
def publicResult (rc gas sys : Felt) (calldata : List Felt) : Observation :=
  if calldata = [] then ⟨rc+1,gas + Felt.ofNat' 8630,sys,false,[]⟩
  else ⟨rc+1,gas,sys,true,[Felt.ofInt MeteredLayout.trailing]⟩

/-- In every extension of the input heap, the input words remain. Every
accepted returning execution with an ordered output span has exactly the
same public result, independently of allocation and all other memory. -/
theorem public_iff {p : Sierra} {md : Meta} {c : Casm} {cert : Cert} {r : Report}
    {before mem : Memory} {base : Nat} {s t : Registers}
    (h : AutomaticOutcome.check p c cert md = .ok r)
    (m : Matches (strictMeaning p md))
    (sizes : p.sizesOf [0,13,8,6] = .ok [1,1,1,2])
    (fixed : fixedAppends p r.envs = true) (on : appendsAt p 47 = true)
    (rc g sys a b : Felt) (room : g.val + 10000 < 2^64)
    (calldata : List Felt) (len : a.val + calldata.length = b.val)
    (data : Heap.Cells before a.val calldata) (ext : before.Le mem)
    (run : Automatic.Run p c cert md r wrapper [[rc],[g],[sys],[a,b]] mem base s t)
    (frame : Frame mem t) :
    Heap.Cells mem a.val calldata ∧
      ∀ o, Reads mem t o ↔ o = publicResult rc g sys calldata := by
  obtain ⟨ptr,stack,word,_⟩ := placed h m sizes fixed on rc g sys a b room run
  suffices read : Reads mem t (publicResult rc g sys calldata) from
    ⟨cells ext data,fun _ => ⟨fun other => other.unique read,fun eq => eq.symm ▸ read⟩⟩
  unfold publicResult
  unfold result at stack
  split
  · next empty =>
    subst calldata
    have same : a = b := Fin.ext len
    rw [ite_eq_left same] at stack
    exact ⟨ptr,ptr,stack,rfl,trivial⟩
  · next nonempty =>
    have diff : a ≠ b := by
      rintro rfl
      exact nonempty (List.length_eq_zero_iff.mp (by omega))
    rw [ite_eq_right diff] at stack
    obtain ⟨_,_,_,_,_,_,seen,ordered⟩ := frame
    have eq := Option.some.inj (seen.symm.trans stack)
    change [_,_,_,_,_,_] = [rc+1,g,sys,1,ptr,ptr+1] at eq
    simp only [List.cons.injEq, and_true] at eq
    obtain ⟨_,_,_,_,hp,hq⟩ := eq
    rw [hp,hq] at ordered
    exact ⟨ptr,ptr+1,stack,unwrap ordered,word diff,trivial⟩

end HairyCairoChecker.V1.MeteredWrapper
