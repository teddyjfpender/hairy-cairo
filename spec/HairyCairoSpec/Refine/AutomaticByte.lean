import HairyCairoSpec.Refine.AutomaticOutcomeMatch
import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Exact return relations through three bitwise records

A missing record blocks a return. Arbitrary record contents are possible in
the raw Sierra relation. We prove safety for every heap and characterize
all returns before separately interpreting the records mathematically.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Byte

open HairyCairoSpec.Sierra

/-- Both directions of the return relation, with no assumption that a result exists. -/
structure Answers (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value)
    (post : List Value → Prop) : Prop where
  /-- No reachable invocation violates its input precondition. -/
  safe : ¬ IllTyped P H i V
  /-- The displayed predicate describes exactly all realizable outcomes. -/
  exact : ∀ vs, Returns P H i V vs ↔ post vs

variable {P : Nat → Option PStmt} {H : RunContext} {i j entry : Nat}
  {V : Env Value} {post : List Value → Prop} {args ps xs : List Nat} {ins vs : List Value}

private theorem Answers.ret (hp : P i = some (.ret args)) (hv : V.get args = some vs) :
    Answers P H i V (fun ys => ys = vs) := by
  have t : Total P H i V vs := .ret hp hv
  exact ⟨t.safe, fun _ => ⟨t.unique, by rintro rfl; exact t.returns⟩⟩

private theorem Answers.step {sem : ExecSem} {brs : List (Nat × List Nat)} {b : Nat}
    {outs : List Value} (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some ins)
    (pre : (sem H).pre ins) (det : (sem H).Deterministic) (rel : (sem H).rel b ins outs)
    (br : brs[b]? = some (j,xs)) (len : outs.length = xs.length)
    (tail : Answers P H j ((V.drop args).setAll xs outs) post) : Answers P H i V post := by
  constructor
  · intro bad
    cases bad with
    | here step get no =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact no pre
    | invoke step get _ allowed branch _ bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel allowed
      cases Option.some.inj (branch.symm.trans br)
      exact tail.safe bad
    | _ => simp [hp] at *
  · intro ys
    rw [← tail.exact]
    constructor
    · intro done
      cases done with
      | invoke step get _ allowed branch _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel allowed
        cases Option.some.inj (branch.symm.trans br)
        exact result
      | _ => simp [hp] at *
    · exact .invoke hp hv pre rel br len

private theorem Answers.call {o : Outcome} {resume : Felt → List Value → Prop}
    (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some ins)
    (callee : Family P H entry (Env.ofList ps ins) o)
    (len : ∀ p, (o.render p).length = xs.length)
    (tail : ∀ p, Answers P H (i+1) ((V.drop args).setAll xs (o.render p)) (resume p)) :
    Answers P H i V (fun ys => ∃ p, resume p ys) := by
  constructor
  · intro bad
    cases bad with
    | callIn step get bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact callee.safe bad
    | callRet step get done _ bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      obtain ⟨p,rfl⟩ := (callee.exact _).mp done
      exact (tail p).safe bad
    | _ => simp [hp] at *
  · intro ys
    constructor
    · intro done
      cases done with
      | call step get ret _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        obtain ⟨p,rfl⟩ := (callee.exact _).mp ret
        exact ⟨p, ((tail p).exact _).mp result⟩
      | _ => simp [hp] at *
    · rintro ⟨p,h⟩
      exact .call hp hv ((callee.exact _).mpr ⟨p,rfl⟩) (len p) (((tail p).exact _).mpr h)

/-- One actual record. Both discarded lanes must still exist. -/
def Middle (heap : Heap) (p x y z : Felt) : Prop :=
  ∃ a b, Builtin.bitwise.Record heap p [x,y] [a,z,b]

private theorem decompose {p x y : Felt} {b : Nat} {outs : List Value}
    (rel : (builtin .bitwise H.heap).rel b [[p],[x],[y]] outs) :
    b = 0 ∧ ∃ a z c, outs = [[p + Felt.ofNat' 5],[a],[z],[c]] ∧
      Builtin.bitwise.Record H.heap p [x,y] [a,z,c] := by
  obtain ⟨rfl,u,vs,ys,e,rfl,record⟩ := rel
  have h : u = p ∧ vs = [x,y] := by
    change [[p],[x],[y]] = [u] :: singles vs at e
    have e' := List.cons.inj e
    exact ⟨(List.cons.inj e'.1).1.symm, singles_inj (xs := [x,y]) e'.2 |>.symm⟩
  obtain ⟨rfl,rfl⟩ := h
  have size : ys.length = 3 := record.2.1
  match ys with
  | [a,z,c] => exact ⟨rfl,a,z,c,rfl,record⟩
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at size

private theorem Answers.record {p x y : Felt} {k : Felt → List Value → Prop}
    (hp : P i = some (.invoke (builtin .bitwise).atRun args [(i+1,xs)]))
    (hv : V.get args = some [[p],[x],[y]]) (len : 4 = xs.length)
    (tail : ∀ a z b, Answers P H (i+1)
      ((V.drop args).setAll xs [[p + Felt.ofNat' 5],[a],[z],[b]]) (k z)) :
    Answers P H i V (fun ys => ∃ z, Middle H.heap p x y z ∧ k z ys) := by
  have pre : (builtin .bitwise H.heap).pre [[p],[x],[y]] := ⟨p,[x,y],rfl,rfl⟩
  constructor
  · intro bad
    cases bad with
    | here step get no =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact no pre
    | invoke step get _ allowed branch _ bad =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      obtain ⟨rfl,a,z,b,rfl,_⟩ := decompose (H := H) (p := p) (x := x) (y := y) allowed
      cases branch
      exact (tail a z b).safe bad
    | _ => simp [hp] at *
  · intro ys
    constructor
    · intro done
      cases done with
      | invoke step get _ allowed branch _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        obtain ⟨rfl,a,z,b,rfl,ok⟩ := decompose (H := H) (p := p) (x := x) (y := y) allowed
        cases branch
        exact ⟨z,⟨a,b,ok⟩,((tail a z b).exact _).mp result⟩
      | _ => simp [hp] at *
    · rintro ⟨z,⟨a,b,ok⟩,hs⟩
      exact .invoke (b := 0) (outs := [[p + Felt.ofNat' 5],[a],[z],[b]]) hp hv pre
        ⟨rfl,p,[x,y],[a,z,b],rfl,rfl,ok⟩ rfl len (((tail a z b).exact _).mpr hs)

/-- A single fallthrough at a named statement. -/
def Next (P : Nat → Option PStmt) (i : Nat) (s : LibfuncSem) (args xs : List Nat) : Prop :=
  P i = some (.invoke (fun _ => s) args [(i+1,xs)])

/-- A single bitwise record followed by the two explicit lane drops. -/
def Stage (P : Nat → Option PStmt) (i p x y r a z b : Nat) : Prop :=
  P i = some (.invoke (builtin .bitwise).atRun [p,x,y] [(i+1,[r,a,z,b])]) ∧
  Next P (i+1) dropValue [a] [] ∧ Next P (i+2) dropValue [b] []

/-- Both branch destinations and all live resources of the byte caller.
The variable numbers are those that the pinned compiler emits.
Entry addresses and the two immediate values are parameters. -/
def Body (P : Nat → Option PStmt) (i entry : Nat) (a b : Int) : Prop :=
  Next P i (felt252Const a) [] [2] ∧ Next P (i+1) (felt252Const b) [] [3] ∧
  Next P (i+2) identity [0] [0] ∧ Next P (i+3) identity [2] [2] ∧
  Next P (i+4) identity [3] [3] ∧ P (i+5) = some (.call entry [0,1,2] [0,2,3] [4,5]) ∧
  ResultMatch P (i+6) 5 6 (i+27) 7 4 ∧
  Next P (i+7) nothing [] [] ∧ Next P (i+8) (structDeconstruct [4]) [6] [8] ∧
  Next P (i+9) (structDeconstruct [1,1,1,1]) [8] [9,10,11,12] ∧
  Stage P (i+10) 1 9 10 13 14 15 16 ∧ Next P (i+13) identity [15] [15] ∧
  Stage P (i+14) 13 15 11 17 18 19 20 ∧ Next P (i+17) identity [19] [19] ∧
  Stage P (i+18) 17 19 12 21 22 23 24 ∧
  Next P (i+21) structConstruct [23] [25] ∧ Next P (i+22) (enumInit 0 1) [25] [26] ∧
  Next P (i+23) identity [4] [4] ∧ Next P (i+24) identity [21] [21] ∧
  Next P (i+25) identity [26] [26] ∧ P (i+26) = some (.ret [4,21,26]) ∧
  Next P (i+27) nothing [] [] ∧ Next P (i+28) (enumInit 1 0) [7] [27] ∧
  Next P (i+29) identity [4] [4] ∧ Next P (i+30) identity [1] [1] ∧
  Next P (i+31) identity [27] [27] ∧ P (i+32) = some (.ret [4,1,27])

private theorem Answers.next {s : LibfuncSem} {outs : List Value}
    (hp : Next P i s args xs) (hv : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel 0 ins outs) (len : outs.length = xs.length)
    (tail : Answers P H (i+1) ((V.drop args).setAll xs outs) post) : Answers P H i V post :=
  .step (b := 0) hp hv pre det rel rfl len tail

private theorem Answers.save {x : Nat} {v : Value}
    (hp : Next P i identity [x] [x]) (hv : V.get [x] = some [v])
    (tail : Answers P H (i+1) ((V.drop [x]).set x v) post) : Answers P H i V post :=
  .next (outs := [v]) hp hv ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl tail

private theorem Answers.discard {x : Nat} {v : Value}
    (hp : Next P i dropValue [x] []) (hv : V.get [x] = some [v])
    (tail : Answers P H (i+1) (V.drop [x]) post) : Answers P H i V post :=
  .next (outs := []) hp hv ⟨v,rfl⟩ dropValue_det ⟨rfl,⟨v,rfl⟩,rfl⟩ rfl tail

/-- Exact existential characterization of a returning success in the raw
heap. All three middle lanes and all three five-cell advances are retained. -/
def Success (heap : Heap) (p r a b c d : Felt) (ys : List Value) : Prop :=
  ∃ u, Middle heap p a b u ∧
    ∃ v, Middle heap (p+5) u c v ∧
      ∃ w, Middle heap (p+5+5) v d w ∧ ys = [[r],[p+5+5+5],[0,0,w]]

/-- The exceptional continuation bypasses the records and preserves both
incoming pointers. Allocation remains a genuine free choice. -/
def Result (heap : Heap) (p : Felt) : Outcome → List Value → Prop
  | .success [[r],[tag,a,b,c,d]], ys => tag = 0 ∧ Success heap p r a b c d ys
  | .failure (some r) 2, ys => ∃ q : Felt, ys = [[r],[p],[1,q,q+1]]
  | _, _ => False


variable {a b : Int} {rc p r x y z w : Felt}

private theorem Body.invoke {o : Outcome} {resume : Felt → List Value → Prop}
    (body : Body P i entry a b)
    (callee : Family P H entry (Env.ofList [0,1,2] [[rc],[Felt.ofInt a],[Felt.ofInt b]]) o)
    (len : ∀ q, (o.render q).length = 2)
    (tail : ∀ q, Answers P H (i+6) (Env.setAll [(1,[p])] [4,5] (o.render q)) (resume q)) :
    Answers P H i (Env.ofList [0,1] [[rc],[p]]) (fun ys => ∃ q, resume q ys) := by
  obtain ⟨ca,cb,sr,sa,sb,call,_⟩ := body
  refine Answers.next (outs := [[Felt.ofInt a]]) ca rfl rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ rfl ?_
  refine Answers.next (outs := [[Felt.ofInt b]]) cb rfl rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ rfl ?_
  refine Answers.save (v := [rc]) sr rfl ?_
  refine Answers.save (v := [Felt.ofInt a]) sa rfl ?_
  refine Answers.save (v := [Felt.ofInt b]) sb rfl ?_
  exact Answers.call (resume := resume) call rfl callee len tail

private theorem Body.success (body : Body P i entry a b)
    (callee : Family P H entry (Env.ofList [0,1,2] [[rc],[Felt.ofInt a],[Felt.ofInt b]])
      (.success [[r],[0,x,y,z,w]])) :
    Answers P H i (Env.ofList [0,1] [[rc],[p]]) (Success H.heap p r x y z w) := by
  suffices h : Answers P H i (Env.ofList [0,1] [[rc],[p]])
      (fun ys => ∃ _ : Felt, Success H.heap p r x y z w ys) by simpa using h
  refine body.invoke (resume := fun _ => Success H.heap p r x y z w) callee (fun _ => rfl) ?_
  intro _
  obtain ⟨_,_,_,_,_,_,test,align,one,four,
    ⟨first,d14,d16⟩,s15,⟨second,d18,d20⟩,s19,⟨third,d22,d24⟩,pack,init,s4,s21,s26,ret,_⟩ := body
  refine Answers.step (b := 0) (ins := [[0,x,y,z,w]]) (outs := [[x,y,z,w]]) test rfl
    ⟨0,[x,y,z,w],rfl,rfl,.inl rfl⟩ (enumMatch2_det _ _ _)
    ⟨0,[x,y,z,w],rfl,.inl ⟨rfl,rfl,rfl⟩⟩ rfl rfl ?_
  refine Answers.next (ins := []) (outs := []) align rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl ?_
  refine Answers.next (ins := [[x,y,z,w]]) (outs := [[x,y,z,w]]) one rfl ⟨_,rfl,rfl⟩
    (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine Answers.next (ins := [[x,y,z,w]]) (outs := [[x],[y],[z],[w]]) four rfl ⟨_,rfl,rfl⟩
    (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  change Answers P H (i+10) [(12,[w]),(11,[z]),(10,[y]),(9,[x]),(4,[r]),(1,[p])] _
  unfold Success
  refine Answers.record (p := p) (x := x) (y := y) first rfl rfl ?_
  intro m u n
  refine Answers.discard (v := [m]) d14 rfl ?_
  refine Answers.discard (v := [n]) d16 rfl ?_
  refine Answers.save (v := [u]) s15 rfl ?_
  change Answers P H (i+14) [(15,[u]),(13,[p+5]),(12,[w]),(11,[z]),(4,[r])] _
  refine Answers.record (p := p+5) (x := u) (y := z) second rfl rfl ?_
  intro m v n
  refine Answers.discard (v := [m]) d18 rfl ?_
  refine Answers.discard (v := [n]) d20 rfl ?_
  refine Answers.save (v := [v]) s19 rfl ?_
  change Answers P H (i+18) [(19,[v]),(17,[p+5+5]),(12,[w]),(4,[r])] _
  refine Answers.record (p := p+5+5) (x := v) (y := w) third rfl rfl ?_
  intro m t n
  refine Answers.discard (v := [m]) d22 rfl ?_
  refine Answers.discard (v := [n]) d24 rfl ?_
  change Answers P H (i+21) [(23,[t]),(21,[p+5+5+5]),(4,[r])] _
  refine Answers.next (ins := [[t]]) (outs := [[t]]) pack rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine Answers.next (ins := [[t]]) (outs := [[0,0,t]]) init rfl ⟨_,rfl⟩ (enumInit_det _ _)
    ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine Answers.save (v := [r]) s4 rfl ?_
  refine Answers.save (v := [p+5+5+5]) s21 rfl ?_
  refine Answers.save (v := [0,0,t]) s26 rfl ?_
  exact Answers.ret ret rfl


private theorem Body.failure (body : Body P i entry a b)
    (callee : Family P H entry (Env.ofList [0,1,2] [[rc],[Felt.ofInt a],[Felt.ofInt b]])
      (.failure (some r) 2)) :
    Answers P H i (Env.ofList [0,1] [[rc],[p]]) (fun ys => ∃ q : Felt, ys = [[r],[p],[1,q,q+1]]) := by
  refine body.invoke (resume := fun q ys => ys = [[r],[p],[1,q,q+1]]) callee (fun _ => rfl) ?_
  intro q
  obtain ⟨_,_,_,_,_,_,test,_,_,_,_,_,_,_,_,_,_,_,_,_,_,align,init,s4,s1,s27,ret⟩ := body
  refine Answers.step (b := 1) (ins := [[1,0,0,q,q+1]]) (outs := [[q,q+1]]) test rfl
    ⟨1,[0,0,q,q+1],rfl,rfl,.inr rfl⟩ (enumMatch2_det _ _ _)
    ⟨1,[0,0,q,q+1],rfl,.inr ⟨rfl,rfl,rfl⟩⟩ rfl rfl ?_
  refine Answers.next (ins := []) (outs := []) align rfl rfl nothing_det ⟨rfl,rfl,rfl⟩ rfl ?_
  refine Answers.next (ins := [[q,q+1]]) (outs := [[1,q,q+1]]) init rfl
    ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine Answers.save (v := [r]) s4 rfl ?_
  refine Answers.save (v := [p]) s1 rfl ?_
  refine Answers.save (v := [1,q,q+1]) s27 rfl ?_
  exact Answers.ret ret rfl

/-- The precise inner layout of the four-word result. -/
def fourBytes (tuple : Nat) : Ty := .mk (some tuple) (List.replicate 4 (.word 8))

/-- Safety is unconditional, even on a heap with no builtin records.
Every possible success has the actual three records, and every error
includes the callee's original address choice. -/
theorem Body.answers {id tuple : Nat} {o : Outcome} (body : Body P i entry a b)
    (callee : Family P H entry (Env.ofList [0,1,2] [[rc],[Felt.ofInt a],[Felt.ofInt b]]) o)
    (admitted : (Post.result id (fourBytes tuple) true).Admit o) :
    Answers P H i (Env.ofList [0,1] [[rc],[p]]) (Result H.heap p o) := by
  cases o with
  | payload | panic | emptySpan => contradiction
  | failure r n =>
    obtain ⟨present,rfl⟩ := (show r.isSome = true ∧ n = 2 from admitted)
    cases r with
    | none => contradiction
    | some r => exact body.failure callee
  | success values =>
    obtain ⟨q,cells,present,legal,raw⟩ := admitted.success
    cases q with
    | none => contradiction
    | some r =>
      have len : cells.length = 4 := legal.length
      match cells with
      | [x,y,z,w] =>
        subst values
        have h := body.success (rc := rc) (p := p) (r := r) (x := x) (y := y) (z := z) (w := w) callee
        exact ⟨h.safe, fun ys => by simpa [Result, Outcome.render, fourBytes, Ty.cells] using h.exact ys⟩
      | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at len


/-- Mathematical middle lane. -/
def lane (x y : Felt) : Felt := Felt.ofNat' (x.val ^^^ y.val)

/-- Exactly the presented inputs at this pointer. The record must exist and
any lifted address for the same inputs must give all three specified lanes. -/
def Pinned (heap : Heap) (ptr x y : Felt) : Prop :=
  ∀ ys, Builtin.bitwise.Record heap ptr [x,y] ys ↔ ys = bitwiseOutputs [x,y]

/-- Only three concrete input pairs are needed. There is no assumption on
other pointers, other inputs at those pointers, or unrelated builtins. -/
def Three (heap : Heap) (ptr a b c d : Felt) : Prop :=
  Pinned heap ptr a b ∧ Pinned heap (ptr+5) (lane a b) c ∧
  Pinned heap (ptr+5+5) (lane (lane a b) c) d

theorem Pinned.middle {heap : Heap} (h : Pinned heap p x y) :
    Middle heap p x y z ↔ z = lane x y := by
  constructor
  · rintro ⟨a,b,rec⟩
    have eq := (h _).mp rec
    exact (List.cons.inj (List.cons.inj eq).2).1
  · intro eq
    subst z
    exact ⟨_,_,(h _).mpr rfl⟩

theorem Three.exact {heap : Heap} (h : Three heap p x y z w) :
    Success heap p r x y z w vs ↔
      vs = [[r],[p+5+5+5],[0,0,lane (lane (lane x y) z) w]] := by
  obtain ⟨one,two,three⟩ := h
  simp [Success,one.middle,two.middle,three.middle]

theorem lane_byte (hx : x.val < 2^8) (hy : y.val < 2^8) :
    (lane x y).val = x.val ^^^ y.val ∧ (lane x y).val < 2^8 := by
  have small := Nat.xor_lt_two_pow hx hy
  unfold lane
  rw [MathUnsigned.read_nat small (by decide)]
  exact ⟨rfl, small⟩

/-- Empty memory admits no successful bitwise invocation. -/
theorem missing_first {heap : Heap}
    (absent : ∀ ys, ¬ Builtin.bitwise.Record heap p [x,y] ys) :
    ¬ Success heap p r x y z w vs := by
  rintro ⟨_,⟨_,_,record⟩,_⟩
  exact absent _ record

theorem empty : ¬ Success (fun _ => none) p r x y z w vs := by
  apply missing_first
  rintro ys ⟨_,_,_,_,_,_,cells,_⟩
  cases cells.1

-- If a heap is confined to the first field period, every legitimate lift
-- of a record points to the same address. This is a sufficient condition,
-- not an implicit premise of the caller theorem.
private theorem outputCells {heap : Heap} {ys : Value}
    (bounded : ∀ i, heap i ≠ none → i < PRIME)
    (h : Builtin.bitwise.Record heap p [x,y] ys) : heap.Cells (p.val + 2) ys := by
  obtain ⟨_,_,base,k,limit,rfl,cells,outs⟩ := h
  have small := bounded (base.val+k) (by rw [cells.1]; simp)
  have hk : (Felt.ofInt k).val = k := by
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast]
  rw [Felt.val_add_of_lt (by rw [hk]; exact small),hk]
  exact outs

private theorem pin {heap : Heap} (bounded : ∀ i, heap i ≠ none → i < PRIME)
    (record : Builtin.bitwise.Record heap p [x,y] (bitwiseOutputs [x,y])) :
    Pinned heap p x y := by
  intro ys
  constructor
  · intro other
    have a := (outputCells bounded other).readFrom
    have b := (outputCells bounded record).readFrom
    rw [other.2.1] at a
    rw [record.2.1] at b
    exact Option.some.inj (a.symm.trans b)
  · rintro rfl
    exact record

/-- The complete memory footprint in physical order. -/
def records (a b c d : Felt) : List Felt :=
  let x := lane a b
  let y := lane x c
  [a,b] ++ bitwiseOutputs [a,b] ++ [x,c] ++ bitwiseOutputs [x,c] ++
    [y,d] ++ bitwiseOutputs [y,d]

theorem records_length (a b c d : Felt) : (records a b c d).length = 15 := rfl

/-- No nonemptiness postulate is needed. Fifteen cells realize the three
exact records for arbitrary inputs at a zero segment base. -/
theorem realizable (a b c d : Felt) : ∃ heap, Three heap 0 a b c d := by
  let cells := records a b c d
  let heap : Heap := fun i => cells[i]?
  have bounded : ∀ i, heap i ≠ none → i < PRIME := by
    intro i present
    have len : cells.length = 15 := rfl
    have bound : i < cells.length := Nat.lt_of_not_ge fun h => present (List.getElem?_eq_none h)
    exact Nat.lt_trans (len ▸ bound) (by decide : 15 < PRIME)
  refine ⟨heap, pin bounded ?_, pin bounded ?_, pin bounded ?_⟩
  · exact ⟨rfl,rfl,0,0,by decide,rfl,⟨rfl,rfl,trivial⟩,⟨rfl,rfl,rfl,trivial⟩⟩
  · exact ⟨rfl,rfl,0,5,by decide,rfl,⟨rfl,rfl,trivial⟩,⟨rfl,rfl,rfl,trivial⟩⟩
  · exact ⟨rfl,rfl,0,10,by decide,rfl,⟨rfl,rfl,trivial⟩,⟨rfl,rfl,rfl,trivial⟩⟩


/-- At a pointer beyond the maximum instruction offset, an admissible lift
cannot reach a different record by wrapping around the field modulus. -/
theorem lift_unique {ptr base : Felt} {k : Nat} (lo : 2^15 ≤ ptr.val)
    (step : k + Builtin.bitwise.width ≤ 2^15) (eq : ptr = base + Felt.ofInt k) :
    base.val + k = ptr.val := by
  have hv : (Felt.ofInt k).val = k := by
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast]
  have h := congrArg Fin.val eq
  rw [Felt.val_add, hv] at h
  by_cases lt : base.val + k < PRIME
  · exact (h.trans (Nat.mod_eq_of_lt lt)).symm
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Exact records can be checked by fifteen natural memory reads on this
placement, including when memory is total. -/
theorem pin_at {heap : Heap} {ptr a b : Felt} (lo : 2^15 ≤ ptr.val)
    (inputs : heap.Cells ptr.val [a,b])
    (outputs : heap.Cells (ptr.val + 2) (bitwiseOutputs [a,b])) :
    Pinned heap ptr a b := by
  intro ys
  constructor
  · rintro ⟨_,len,base,k,step,eq,_,cells⟩
    rw [lift_unique lo step eq] at cells
    have left := cells.readFrom
    rw [len] at left
    exact Option.some.inj (left.symm.trans outputs.readFrom)
  · rintro rfl
    refine ⟨rfl, rfl, ptr, 0, by decide, ?_, inputs, outputs⟩
    change ptr = ptr + 0
    apply Fin.ext
    rw [Felt.val_add, show (0 : Felt).val = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt ptr.isLt]

private theorem advance {ptr : Felt} (hi : ptr.val + 5 < PRIME) :
    (ptr + 5).val = ptr.val + 5 := by
  rw [Felt.val_add, show (5 : Felt).val = 5 from rfl, Nat.mod_eq_of_lt hi]

/-- A physical segment suffices for all three record contracts, and the
resulting pointer is the unwrapped address just past the segment. -/
theorem three_of_cells {heap : Heap} {ptr a b c d : Felt}
    (lo : 2^15 ≤ ptr.val) (hi : ptr.val + 15 < PRIME)
    (data : heap.Cells ptr.val (records a b c d)) :
    Three heap ptr a b c d ∧ (ptr + 5 + 5 + 5).val = ptr.val + 15 := by
  have e := advance (ptr := ptr) (by omega)
  have f := advance (ptr := ptr + 5) (by omega)
  have g := advance (ptr := ptr + 5 + 5) (by omega)
  simp only [records, bitwiseOutputs, List.cons_append, List.nil_append, Heap.Cells] at data
  obtain ⟨x₀,x₁,x₂,x₃,x₄,y₀,y₁,y₂,y₃,y₄,z₀,z₁,z₂,z₃,z₄,_⟩ := data
  refine ⟨⟨pin_at lo ⟨x₀,x₁,trivial⟩ ⟨x₂,x₃,x₄,trivial⟩, ?_, ?_⟩, by omega⟩
  · apply pin_at (by omega) <;> rw [e]
    · exact ⟨y₀,y₁,trivial⟩
    · exact ⟨y₂,y₃,y₄,trivial⟩
  · apply pin_at (by omega) <;> rw [f,e]
    · exact ⟨z₀,z₁,trivial⟩
    · exact ⟨z₂,z₃,z₄,trivial⟩

private theorem fill (background : Heap) (addr : Nat) (xs : List Felt)
    (total : ∀ i, (background i).isSome) :
    ∃ h : Heap, h.Cells addr xs ∧ (∀ i, (h i).isSome) ∧
      ∀ i, i < addr ∨ addr + xs.length ≤ i → h i = background i := by
  induction xs generalizing background addr with
  | nil => exact ⟨background,trivial,total,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨h,cells,all,keep⟩ := ih (fun i => if i = addr then some x else background i)
      (addr + 1) (by intro i; split; exact rfl; exact total i)
    refine ⟨h, ⟨?_,cells⟩, all, ?_⟩
    · exact (keep addr (.inl (by omega))).trans (ite_eq_left rfl)
    · intro i far
      rw [List.length_cons] at far
      exact (keep i (by omega)).trans (ite_eq_right (by omega))

/-- For each free segment in the stated range, construct a total memory
witness. Every prior constraint outside that segment remains satisfied.
This does not authorize overwriting a cell in an existing execution. -/
theorem total_records (background : Heap) (ptr a b c d : Felt)
    (lo : 2^15 ≤ ptr.val) (hi : ptr.val + 15 < PRIME)
    (total : ∀ i, (background i).isSome) :
    ∃ h : Heap, Three h ptr a b c d ∧ (∀ i, (h i).isSome) ∧
      (∀ i, i < ptr.val ∨ ptr.val + 15 ≤ i → h i = background i) ∧
      h.Cells ptr.val (records a b c d) ∧ (ptr + 5 + 5 + 5).val = ptr.val + 15 := by
  obtain ⟨h,cells,all,keep⟩ := fill background ptr.val (records a b c d) total
  obtain ⟨three,past⟩ := three_of_cells lo hi cells
  exact ⟨h,three,all,keep,cells,past⟩

end HairyCairoSpec.Refine.TypedFlow.Byte
