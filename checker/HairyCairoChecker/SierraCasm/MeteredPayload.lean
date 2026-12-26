import HairyCairoChecker.SierraCasm.AutomaticOutcome

/-! # Read the metered panic word from the actual CASM memory

This extra theorem needs a machine run and a checked placement for the append.
It says more than the all-context Sierra result, whose allocation relation alone
does not identify heap contents. -/

namespace HairyCairoChecker.V1.MeteredWrapper

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.OutcomeSteps

variable {P : Nat → Option PStmt} {H : RunContext} {append : Nat → Bool}
  {i : Nat} {V : Refine.Env Sierra.Value} {vs : List Sierra.Value}

-- Invert a deterministic step while retaining the recorded heap facts downstream.
private theorem forward {s : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    {brs : List (Nat × List Nat)} {b t : Nat}
    (hp : P i = some (.invoke (fun _ => s) args brs)) (get : V.get args = some ins)
    (det : s.Deterministic) (rel : s.rel b ins ys)
    (br : brs[b]? = some (t,xs)) (run : Returns (Placed append P) H i V vs) :
    Returns (Placed append P) H t ((V.drop args).setAll xs ys) vs := by
  obtain ⟨_,_,_,_,_,vals,pre,allowed,_,branch,_,done⟩ := run.invoked hp
  cases Option.some.inj (vals.symm.trans get)
  obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel allowed
  cases Option.some.inj (branch.symm.trans br)
  exact done

private theorem through {s : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    (hp : Next P i s args xs) (get : V.get args = some ins)
    (det : s.Deterministic) (rel : s.rel 0 ins ys)
    (run : Returns (Placed append P) H i V vs) :
    Returns (Placed append P) H (i+1) ((V.drop args).setAll xs ys) vs :=
  forward hp get det rel rfl run

private theorem stored {x : Nat} (v : Sierra.Value) (hp : Next P i identity [x] [x])
    (get : V.get [x] = some [v]) (run : Returns (Placed append P) H i V vs) :
    Returns (Placed append P) H (i+1) ((V.drop [x]).set x v) vs :=
  through (ys := [v]) hp get identity_det ⟨rfl,v,rfl,rfl⟩ run

private theorem literal (m : Matches P) (on : append 47 = true)
    (run : Returns (Placed append P) H 38 [] vs) :
    ∃ p : Felt, vs = [[p,p+1]] ∧ H.heap p.val = some (Felt.ofInt MeteredLayout.trailing) := by
  let x := Felt.ofInt MeteredLayout.trailing
  have a := through (s := felt252Const MeteredLayout.trailing) (args := []) (xs := [0])
    (ins := []) (ys := [[x]]) (m 38 (by decide)) rfl (felt252Const_det _) ⟨rfl,rfl,rfl⟩ run
  have b := stored (x := 0) [x] (m 39 (by decide)) rfl a
  have call : P 40 = some (.call 46 [0] [0] [1]) := m 40 (by decide)
  obtain ⟨_,_,get,inner,_,last⟩ := b.called call
  cases get
  obtain ⟨p,rfl,word⟩ := (maker m).speaks (v := x) rfl on inner
  have tail : Total P H 41 [(1,[p,p+1])] [[p,p+1]] := .ret (args := [1]) (m 41 (by decide)) rfl
  exact ⟨p,tail.unique last.unrecorded,word⟩

private theorem failed (m : Matches P) (rc g sys : Felt) (on : append 47 = true)
    (run : Returns (Placed append P) H 8 [(5,[g]),(4,[rc]),(2,[sys])] vs) :
    ∃ p : Felt, vs = [[rc],[g],[sys],[1,p,p+1]] ∧
      H.heap p.val = some (Felt.ofInt MeteredLayout.trailing) := by
  have call : P 8 = some (.call 38 [] [] [12]) := m 8 (by decide)
  obtain ⟨_,_,get,inner,_,last⟩ := run.called call
  cases get
  obtain ⟨p,rfl,word⟩ := literal m on inner
  have a := through (s := enumInit 1 0) (args := [12]) (xs := [13]) (ins := [[p,p+1]])
    (ys := [[1,p,p+1]]) (m 9 (by decide)) rfl (enumInit_det _ _) ⟨rfl,_,rfl,rfl⟩ last
  have b := stored (x := 4) [rc] (m 10 (by decide)) rfl a
  have c := stored (x := 5) [g] (m 11 (by decide)) rfl b
  have d := stored (x := 2) [sys] (m 12 (by decide)) rfl c
  have e := stored (x := 13) [1,p,p+1] (m 13 (by decide)) rfl d
  have tail : Total P H 14 [(13,[1,p,p+1]),(2,[sys]),(5,[g]),(4,[rc])]
      [[rc],[g],[sys],[1,p,p+1]] := .ret (args := [4,5,2,13]) (m 14 (by decide)) rfl
  exact ⟨p,tail.unique e.unrecorded,word⟩

/-- A recorded execution selects one of the admissible raw returns. On a
nonempty input the appended word is stored at the returned panic pointer. -/
theorem recorded (m : Matches P) (rc g sys a b : Felt) (bound : g.val < 2^64)
    (on : append 47 = true)
    (run : Returns (Placed append P) H 0
      (Refine.Env.ofList [0,1,2,3] [[rc],[g],[sys],[a,b]]) vs) :
    ∃ ptr : Felt, vs = (result rc g sys a b).render ptr ∧
      (a ≠ b → H.heap ptr.val = some (Felt.ofInt MeteredLayout.trailing)) := by
  by_cases same : a = b
  · obtain ⟨ptr,h⟩ := ((entry m rc g sys a b bound).exact _).mp run.unrecorded
    exact ⟨ptr,h,fun h => False.elim (h same)⟩
  have s := through (s := passthrough) (args := []) (xs := []) (ins := []) (ys := [])
    (m 0 (by decide)) rfl passthrough_det ⟨rfl,rfl⟩ run
  have withdraw : P 1 = some (.invoke (fun _ => withdrawGas 0) [0,1] [(2,[4,5]),(29,[6,7])]) :=
    m 1 (by decide)
  have t := forward (ins := [[rc],[g]]) (ys := [[rc+1],[g]]) (b := 0) (t := 2) (xs := [4,5])
    withdraw rfl (withdrawGas_det 0) ⟨rc,g,g,rfl,rfl,.inl ⟨rfl,Nat.zero_le _,rfl⟩⟩ rfl s
  have u := through (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m 2 (by decide)) rfl nothing_det ⟨rfl,rfl,rfl⟩ t
  have v := through (s := structDeconstruct [2]) (args := [3]) (xs := [8]) (ins := [[a,b]])
    (ys := [[a,b]]) (m 3 (by decide)) rfl (structDeconstruct_det _) ⟨rfl,_,rfl,rfl⟩ u
  have pop : P 4 = some (.invoke (fun _ => arrayPopFront 1 false) [8] [(5,[9,10]),(15,[11])]) :=
    m 4 (by decide)
  have w := forward (ins := [[a,b]]) (ys := [[a+1,b],[a]]) (b := 0) (t := 5) (xs := [9,10])
    pop rfl (arrayPopFront_det 1 false) ⟨_,_,rfl,.inl ⟨rfl,same,rfl⟩⟩ rfl v
  have x := through (s := nothing) (args := []) (xs := []) (ins := []) (ys := [])
    (m 5 (by decide)) rfl nothing_det ⟨rfl,rfl,rfl⟩ w
  have y := through (s := dropValue) (args := [9]) (xs := []) (ins := [[a+1,b]]) (ys := [])
    (m 6 (by decide)) rfl dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ x
  have z := through (s := dropValue) (args := [10]) (xs := []) (ins := [[a]]) (ys := [])
    (m 7 (by decide)) rfl dropValue_det ⟨rfl,⟨_,rfl⟩,rfl⟩ y
  obtain ⟨p,rfl,word⟩ := failed m (rc+1) g sys on z
  unfold result
  rw [ite_eq_right same]
  exact ⟨p,rfl,fun _ => word⟩

/-- Original entry with its exact ordered parameters and result types. -/
def wrapper : SFunc := ⟨0,0,[(0,0),(1,13),(2,8),(3,6)],[0,13,8,10]⟩

/-- Every accepted execution places six return cells and, on panic, the
precise word at the selected pointer. This needs no premise about the
contents of the panic array. It does not claim allocation freshness. -/
theorem placed {p : Sierra} {md : Meta} {c : Casm} {cert : Cert} {r : Report}
    {mem : Memory} {base : Nat} {s t : Registers}
    (h : AutomaticOutcome.check p c cert md = .ok r)
    (m : Matches (strictMeaning p md))
    (sizes : p.sizesOf [0,13,8,6] = .ok [1,1,1,2])
    (fixed : fixedAppends p r.envs = true) (on : appendsAt p 47 = true)
    (rc g sys a b : Felt) (room : g.val + 10000 < 2^64)
    (run : Automatic.Run p c cert md r wrapper [[rc],[g],[sys],[a,b]] mem base s t) :
    ∃ ptr : Felt, (stackRef 6).eval mem t = some (result rc g sys a b |>.render ptr).flatten ∧
      (a ≠ b → mem ptr.val = some (Felt.ofInt MeteredLayout.trailing)) ∧ t.fp = s.fp := by
  obtain ⟨ok,whole⟩ := checkComplete_ok (AutomaticOutcome.complete h)
  obtain ⟨e,he,pc⟩ := run.entry
  obtain ⟨enabled,n,trace,ap,rcBound⟩ := run.trace
  rcases check_sound_placed ok whole fixed wrapper e he [[rc],[g],[sys],[a,b]] sizes mem base s t n
      run.loaded run.bound run.total pc run.frame run.params enabled trace run.ret run.fp ap rcBound with
    ⟨values,ret,stack,fp⟩ | bad
  · obtain ⟨ptr,rfl,word⟩ := recorded m rc g sys a b (by omega) on ret
    refine ⟨ptr,?_,word,fp⟩
    unfold result at stack ⊢
    split at stack <;> rename_i h <;> simp only [h, ↓reduceIte] <;> exact stack
  · exact False.elim ((entry m rc g sys a b (by omega)).safe bad.unrecorded)

end HairyCairoChecker.V1.MeteredWrapper
