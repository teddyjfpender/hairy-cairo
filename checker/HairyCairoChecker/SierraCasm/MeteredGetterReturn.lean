import HairyCairoChecker.SierraCasm.MeteredGetter

/-! # All permitted allocations of the paid getter

The ordinary Sierra append specifies the length. Its content follows
from the stronger recorded execution supplied by the CASM proof. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

variable {P : Nat → Option PStmt} {H : RunContext} {sys owner : Felt} {b : Nat} {s : Storage}
  {i : Nat} {V : Refine.Env Sierra.Value} {vs : List Sierra.Value}

private theorem step {a : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    (hp : OutcomeSteps.Next P i a args xs) (get : V.get args = some ins)
    (pre : a.pre ins) (det : a.Deterministic) (rel : a.rel 0 ins ys)
    (len : ys.length = xs.length)
    (tail : Total P H (i+1) ((V.drop args).setAll xs ys) vs) : Total P H i V vs :=
  .invoke hp get pre det rel rfl len tail

private theorem save {x : Nat} (v : Sierra.Value) (hp : Bind P i identity [x] x)
    (get : V.get [x] = some [v])
    (tail : Total P H (i+1) ((V.drop [x]).set x v) vs) : Total P H i V vs :=
  step (ys := [v]) hp get ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl tail

/-- Raw success return with its actual allocation pointer. -/
def span (rc g sys p : Felt) : List Sierra.Value := [[rc],[g],[sys],[0,p,p+1]]

private theorem emit (m : Success P) (rc g sys v p : Felt) :
    Total P H 36 ((ready rc g sys v).set 35 [p,p]) (span rc g sys p) := by
  let x := [p,p+1]
  refine step (a := arrayAppend) (args := [35,34]) (xs := [36]) (ins := [[p,p],[v]]) (ys := [x])
    (m.resume 36 (by decide)) rfl ⟨_,_,_,rfl⟩ arrayAppend_det ⟨rfl,p,p,[v],rfl,rfl⟩ rfl ?_
  refine step (a := duplicate) (args := [36]) (xs := [37,38]) (ins := [x]) (ys := [x,x])
    (m.resume 37 (by decide)) rfl ⟨_,rfl⟩ duplicate_det ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine step (a := dropValue) (args := [37]) (xs := []) (ins := [x]) (ys := [])
    (m.resume 38 (by decide)) rfl ⟨_,rfl⟩ dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ rfl ?_
  refine step (a := structConstruct) (args := [38]) (xs := [39]) (ins := [x]) (ys := [x])
    (m.resume 39 (by decide)) rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine step (a := structConstruct) (args := [39]) (xs := [40]) (ins := [x]) (ys := [x])
    (m.resume 40 (by decide)) rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine step (a := enumInit 0 0) (args := [40]) (xs := [41]) (ins := [x]) (ys := [[0,p,p+1]])
    (m.resume 41 (by decide)) rfl ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine save (x := 28) [rc] (m.resume 42 (by decide)) rfl ?_
  refine save (x := 33) [g] (m.resume 43 (by decide)) rfl ?_
  refine save (x := 23) [sys] (m.resume 44 (by decide)) rfl ?_
  refine save (x := 41) [0,p,p+1] (m.resume 45 (by decide)) rfl ?_
  exact .ret m.done rfl

private theorem allocate (m : Success P) (rc g sys v : Felt) :
    AllPaths P H 35 (ready rc g sys v) ∧
      ∀ out, Returns P H 35 (ready rc g sys v) out ↔ ∃ p, out = span rc g sys p := by
  have alloc : Bind P 35 arrayNew [] 35 := m.resume 35 (by decide)
  unfold TypedFlow.Bind at alloc
  constructor
  · refine .invoke (vals := []) alloc rfl rfl ⟨0,[[0,0]],rfl,rfl,0,rfl⟩ ?_ ?_
    · intro _ _ rel
      obtain ⟨rfl,_,p,rfl⟩ := rel
      exact ⟨_,_,rfl,rfl⟩
    · intro _ _ _ _ rel branch
      obtain ⟨rfl,_,p,rfl⟩ := rel
      cases branch
      exact (emit m rc g sys v p).allPaths
  · intro out
    constructor
    · intro run
      cases run with
      | invoke site _ _ rel branch _ done =>
        cases Option.some.inj (site.symm.trans alloc)
        obtain ⟨rfl,_,p,rfl⟩ := rel
        cases branch
        exact ⟨p,(emit m rc g sys v p).unique done⟩
      | _ => simp [alloc] at *
    · rintro ⟨p,rfl⟩
      exact .invoke (vals := []) (outs := [[p,p]]) alloc rfl rfl ⟨rfl,rfl,p,rfl⟩ rfl rfl
        (emit m rc g sys v p).returns

/-- Universal progress and exact ordinary returns, including existence at
every allocation address. This is conditional on Paid for the actual heap.
It is not a total claim for an empty heap or any other input path. -/
theorem getter (m : Success P) (paid : Paid H.heap sys b s owner) (rc a : Felt) :
    AllPaths P H 0 (args rc (initial b) sys a) ∧
    ∀ out, Returns P H 0 (args rc (initial b) sys a) out ↔
      ∃ p, out = span (rc+2) (left b) (sys+7) p := by
  have prefixOk := toAllocation m paid rc a
  obtain ⟨paths,raw⟩ := allocate (H := H) m (rc+2) (left b) (sys+7) (s owner slot)
  exact ⟨prefixOk.paths paths,fun out => (prefixOk.raw out).trans (raw out)⟩

/-- The selected address in a recorded return actually contains the
word at the indicated slot of the supplied storage view. -/
theorem stored {append : Nat → Bool} (m : Success P) (paid : Paid H.heap sys b s owner)
    (rc a : Felt) (on : append 36 = true)
    (run : Returns (Placed append P) H 0 (args rc (initial b) sys a) vs) :
    ∃ p, vs = span (rc+2) (left b) (sys+7) p ∧ H.heap p.val = some (s owner slot) := by
  have alloc : Bind P 35 arrayNew [] 35 := m.resume 35 (by decide)
  have put : Bind P 36 arrayAppend [35,34] 36 := m.resume 36 (by decide)
  have reached := (toAllocation m paid rc a).placed run
  obtain ⟨_,_,_,_,_,_,_,rel,_,branch,_,tail⟩ := reached.invoked alloc
  obtain ⟨rfl,_,p,rfl⟩ := rel
  cases branch
  have same := (emit m (rc+2) (left b) (sys+7) (s owner slot) p).unique tail.unrecorded
  obtain ⟨_,_,_,_,_,get,_,_,placed,_⟩ := tail.invoked put
  have known : ((ready (rc+2) (left b) (sys+7) (s owner slot)).set 35 [p,p]).get [35,34]
      = some [[p,p],[s owner slot]] := rfl
  cases Option.some.inj (get.symm.trans known)
  exact ⟨p,same,(placed on p p [s owner slot] rfl).1⟩

end HairyCairoChecker.V1.MeteredRead
