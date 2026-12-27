import HairyCairoChecker.SierraCasm.MeteredWrapper

/-! Exact Sierra result families of the metered wrapper. Every legal context and
every permitted allocation are covered. No cell is read through calldata. -/

namespace HairyCairoChecker.V1.MeteredWrapper

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.OutcomeSteps

variable {P : Nat → Option PStmt} {H : RunContext}

/-- The helper allocates exactly one cell of error data. -/
theorem maker (m : Matches P) : MakePayload P 46 0 1 2 3 4 :=
  ⟨by decide,m 46 (by decide),m 47 (by decide),m 48 (by decide),m 49 (by decide),
    m 50 (by decide),m 51 (by decide)⟩

/-- The selected panic constant for nonempty calldata. -/
theorem longPayload (m : Matches P) : Payload P 38 46 MeteredLayout.trailing :=
  ⟨m 38 (by decide),m 39 (by decide),m 40 (by decide),m 41 (by decide),maker m⟩

/-- The separate out-of-gas helper, even though withdrawal costs zero here. -/
theorem gasPayload (m : Matches P) : Payload P 42 46 MeteredLayout.lowGas :=
  ⟨m 42 (by decide),m 43 (by decide),m 44 (by decide),m 45 (by decide),maker m⟩

variable {i : Nat} {V : Refine.Env Sierra.Value} {outputs : List Sierra.Value}

private theorem advance {s : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    (hp : Next P i s args xs) (get : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel 0 ins ys)
    (len : ys.length = xs.length)
    (tail : Total P H (i+1) ((V.drop args).setAll xs ys) outputs) : Total P H i V outputs :=
  .invoke hp get pre det rel rfl len tail

private theorem save {x : Nat} (v : Sierra.Value) (hp : Bind P i identity [x] x)
    (get : V.get [x] = some [v])
    (next : Total P H (i+1) ((V.drop [x]).set x v) outputs) : Total P H i V outputs :=
  advance (ys := [v]) hp get ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl next

private theorem success (m : Matches P) (rc gas sys : Felt) :
    TypedFlow.Family P H 18 [(14,[gas]),(4,[rc]),(2,[sys])] (.emptySpan rc gas sys) := by
  refine TypedFlow.Family.allocate (x := 15) (m 18 (by decide)) ?_
  intro p
  refine advance (s := duplicate) (args := [15]) (xs := [16,17]) (ins := [[p,p]])
    (ys := [[p,p],[p,p]]) (m 19 (by decide)) rfl ⟨_,rfl⟩ duplicate_det ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine advance (s := dropValue) (args := [16]) (xs := []) (ins := [[p,p]]) (ys := [])
    (m 20 (by decide)) rfl ⟨_,rfl⟩ dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ rfl ?_
  refine advance (s := structConstruct) (args := [17]) (xs := [18]) (ins := [[p,p]]) (ys := [[p,p]])
    (m 21 (by decide)) rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine advance (s := structConstruct) (args := [18]) (xs := [19]) (ins := [[p,p]]) (ys := [[p,p]])
    (m 22 (by decide)) rfl trivial structConstruct_det ⟨rfl,rfl⟩ rfl ?_
  refine advance (s := enumInit 0 0) (args := [19]) (xs := [20]) (ins := [[p,p]]) (ys := [[0,p,p]])
    (m 23 (by decide)) rfl ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine save (x := 4) [rc] (m 24 (by decide)) rfl ?_
  refine save (x := 14) [gas] (m 25 (by decide)) rfl ?_
  refine save (x := 2) [sys] (m 26 (by decide)) rfl ?_
  refine save (x := 20) [0,p,p] (m 27 (by decide)) rfl ?_
  exact .ret (args := [4,14,2,20]) (m 28 (by decide)) rfl

private theorem failure (m : Matches P) (rc gas sys : Felt) :
    TypedFlow.Family P H 8 [(5,[gas]),(4,[rc]),(2,[sys])] (.panic [[rc],[gas],[sys]] (some 0) 1) := by
  refine TypedFlow.Family.call (entry := 38) (ps := []) (args := []) (xs := [12]) (vals := [])
    (m 8 (by decide)) rfl (longPayload m).family (fun _ => rfl) ?_
  intro p
  refine advance (s := enumInit 1 0) (args := [12]) (xs := [13]) (ins := [[p,p+1]])
    (ys := [[1,p,p+1]]) (m 9 (by decide)) rfl ⟨_,rfl⟩ (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ rfl ?_
  refine save (x := 4) [rc] (m 10 (by decide)) rfl ?_
  refine save (x := 5) [gas] (m 11 (by decide)) rfl ?_
  refine save (x := 2) [sys] (m 12 (by decide)) rfl ?_
  refine save (x := 13) [1,p,p+1] (m 13 (by decide)) rfl ?_
  exact .ret (args := [4,5,2,13]) (m 14 (by decide)) rfl

/-- The endpoints are the only calldata cells the body inspects.
The success path returns the unspent 8,630 gas. -/
def result (rc gas sys lo hi : Felt) : Outcome :=
  if lo = hi then .emptySpan (rc+1) (gas + Felt.ofNat' 8630) sys
  else .panic [[rc+1],[gas],[sys]] (some 0) 1

private theorem choose (m : Matches P) (rc g sys a b : Felt) :
    TypedFlow.Family P H 4 [(8,[a,b]),(5,[g]),(4,[rc+1]),(2,[sys])] (result rc g sys a b) := by
  let sem : ExecSem := fun _ => arrayPopFront 1 false
  have hd : P 4 = some (.invoke sem [8] [(5,[9,10]),(15,[11])]) := m 4 (by decide)
  unfold result
  split
  · next h =>
    subst b
    refine TypedFlow.Family.invoke (vals := [[a,a]]) (ys := [[a,a]]) (b := 1)
      (t := 15) (xs := [11]) hd rfl ⟨_,_,rfl⟩ (arrayPopFront_det 1 false)
      ⟨_,_,rfl,.inr ⟨rfl,rfl,rfl⟩⟩ rfl rfl ?_
    refine align (m 15 (by decide)) ?_
    refine discardStep (x := 11) (v := [a,a]) (m 16 (by decide)) rfl ?_
    exact step (s := redepositGas 8630) (args := [5]) (xs := [14]) (ins := [[g]])
      (ys := [[g + Felt.ofNat' 8630]]) (m 17 (by decide)) rfl ⟨_,rfl⟩ (redepositGas_det _)
      ⟨rfl,g,rfl,rfl⟩ rfl (success m _ _ _)
  · next h =>
    refine TypedFlow.Family.invoke (vals := [[a,b]]) (ys := [[a+1,b],[a]]) (b := 0)
      (t := 5) (xs := [9,10]) hd rfl ⟨_,_,rfl⟩ (arrayPopFront_det 1 false)
      ⟨_,_,rfl,.inl ⟨rfl,h,rfl⟩⟩ rfl rfl ?_
    refine align (m 5 (by decide)) ?_
    refine discardStep (x := 9) (v := [a+1,b]) (m 6 (by decide)) rfl ?_
    refine discardStep (x := 10) (v := [a]) (m 7 (by decide)) rfl ?_
    exact failure m _ _ _

/-- All Sierra executions have this return, up to the allocation address.
Withdrawal costs zero here. The disjoint out-of-gas arm cannot execute. -/
theorem entry (m : Matches P) (rc g sys a b : Felt) (bound : g.val < 2^64) :
    TypedFlow.Family P H 0 (Refine.Env.ofList [0,1,2,3] [[rc],[g],[sys],[a,b]])
      (result rc g sys a b) := by
  refine step (s := passthrough) (args := []) (xs := []) (ins := []) (ys := [])
    (m 0 (by decide)) rfl trivial passthrough_det ⟨rfl,rfl⟩ rfl ?_
  have withdraw : P 1 = some (.invoke (fun _ => withdrawGas 0) [0,1] [(2,[4,5]),(29,[6,7])]) :=
    m 1 (by decide)
  refine TypedFlow.Family.invoke (vals := [[rc],[g]]) (ys := [[rc+1],[g]]) (b := 0)
    (t := 2) (xs := [4,5]) withdraw rfl ⟨rc,g,rfl,Nat.lt_trans bound (by decide)⟩
    (withdrawGas_det 0) ⟨rc,g,g,rfl,rfl,.inl ⟨rfl,Nat.zero_le _,rfl⟩⟩ rfl rfl ?_
  refine align (m 2 (by decide)) ?_
  exact step (s := structDeconstruct [2]) (args := [3]) (xs := [8]) (ins := [[a,b]]) (ys := [[a,b]])
    (m 3 (by decide)) rfl ⟨_,rfl,rfl⟩ (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ rfl (choose m _ _ _ _ _)


/-- Executable result. The checker rules out the default case by typing. -/
def evaluate : List Sierra.Value → Outcome
  | [[rc],[gas],[system],[a,b]] => result rc gas system a b
  | _ => .success []

/-- Recover both pointer cells and the headroom for a precharged u64 call. -/
theorem input {args : List Sierra.Value} (h : Typed MeteredLayout.inputs args) :
    ∃ rc g sys lo hi : Felt, args = [[rc],[g],[sys],[lo,hi]] ∧ g.val + 10000 < 2^64 := by
  obtain ⟨rc,_,rfl,_,h⟩ := takeCell h
  obtain ⟨g,_,rfl,bound,h⟩ := takeCell h
  obtain ⟨sys,_,rfl,_,h⟩ := takeCell h
  obtain ⟨_,rfl,ok⟩ := one h
  change g.val ≤ 2^64-10001 at bound
  cases ok with
  | cons _ tail =>
    cases tail with
    | cons _ empty =>
      cases empty
      exact ⟨rc,g,sys,_,_,rfl,by omega⟩

/-- Every outer budget in [10,000, 2^64) gives an admissible input. The
calldata cells are opaque endpoints. There is no input heap premise. -/
theorem admissible (rc g sys a b : Felt) (room : g.val + 10000 < 2^64) :
    Typed MeteredLayout.inputs [[rc],[g],[sys],[a,b]] := by
  exact .cons (.cons trivial .nil) (.cons (.cons (show g.val ≤ 2^64-10001 by omega) .nil)
    (.cons (.cons trivial .nil) (.cons (.cons trivial (.cons trivial .nil)) .nil)))

/-- The exact result and all its realizations for arbitrary admissible inputs. -/
theorem checked (m : Matches P) (args : List Sierra.Value) (h : Typed MeteredLayout.inputs args) :
    Post.contract.Admit (evaluate args) ∧ ∀ H, TypedFlow.Family P H 0
      (Refine.Env.ofList [0,1,2,3] args) (evaluate args) := by
  obtain ⟨rc,g,sys,a,b,rfl,room⟩ := input h
  refine ⟨?_,fun _ => entry m rc g sys a b (by omega)⟩
  change Post.contract.Admit (result rc g sys a b)
  unfold result
  split
  · change (g + Felt.ofNat' 8630).val < 2^64
    have ok : g.val + 8630 < 2^64 := by omega
    rw [(MathRedeposit.no_wrap (g := g) (k := 8630) ok).1]
    exact ok
  · exact ⟨rc+1,g,sys,rfl,by omega,rfl,rfl⟩

/-- The allocating helper refutes unique raw output even at one fixed input
and in one fixed context. No choice of a preferred pointer proves uniqueness. -/
theorem distinct (m : Matches P) (H : RunContext) (x : Felt) :
    ∃ a b, Returns P H 46 [(0,[x])] a ∧ Returns P H 46 [(0,[x])] b ∧ a ≠ b :=
  ((maker m).family (V := [(0,[x])]) (H := H) (v := x) rfl).multiple (.inl rfl)

end HairyCairoChecker.V1.MeteredWrapper
