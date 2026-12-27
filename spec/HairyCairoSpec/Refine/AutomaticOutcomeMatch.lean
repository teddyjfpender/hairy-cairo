import HairyCairoSpec.Refine.AutomaticOutcome

/-! # Continuing after a nested result-producing call

A successful callee returns exactly one raw value, and its continuation
may in turn allocate a panic payload. A failing callee may return any
allocation pointer. The error path must be deterministic for each such
pointer, preserve the same two cells and forward its range pointer.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

variable {P : Nat → Option PStmt} {H : RunContext} {i j entry r x good bad : Nat}
  {V : Env Value} {T : Env Ty} {args ps xs : List Nat} {vals vs : List Value}
  {out : Outcome} {ts : List Ty}

/-- A successful callee fixes the raw return. Every choice of a later
allocation therefore belongs to the continuation's exact family. -/
theorem Family.continueSuccess (hp : P i = some (.call entry ps args xs))
    (hv : V.get args = some vals) (callee : Family P H entry (Env.ofList ps vals) (.success vs))
    (len : vs.length = xs.length)
    (resume : Family P H (i+1) ((V.drop args).setAll xs vs) out) : Family P H i V out := by
  constructor
  · refine .call hp hv callee.allPaths ?_ ?_
    · intro _ r
      cases callee.success.mp r
      exact len
    · intro _ r
      cases callee.success.mp r
      exact resume.allPaths
  · intro ys
    rw [← resume.exact]
    constructor
    · intro done
      cases done with
      | call step get ret _ result =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans hv)
        cases callee.success.mp ret
        exact result
      | _ => simp [hp] at *
    · exact .call hp hv (callee.success.mpr rfl) len

/-- The caller consumes the unique data returned by a typed helper. The continuation can still allocate a fresh error payload. -/
def Flow.callOrdinary {goal : Post} {rs : List Ty}
    (hp : P i = some (.call entry ps args xs)) (ht : T.get args = some ts)
    (read : ts.all Ty.readable) (callee : Flow P entry (Env.ofList ps ts) (.ordinary rs))
    (len : rs.length = xs.length)
    (resume : Flow P (i+1) ((T.drop args).setAll xs rs) goal) :
    Flow P i T goal where
  run V :=
    match callee.run (Env.ofList ps ((V.get args).getD [])) with
    | .success values => resume.run ((V.drop args).setAll xs values)
    | _ => .payload
  valid := by
    intro V fit
    obtain ⟨inputs,got,typed⟩ := fit.get ht
    simp only [got, Option.getD_some]
    obtain ⟨admitted,run⟩ := callee.valid _ (typed.env ps)
    cases eq : callee.run (Env.ofList ps inputs) with
    | success values =>
      rw [eq] at admitted run
      have valid : Typed rs values := admitted
      obtain ⟨post,next⟩ := resume.valid _ ((fit.drop args).setAll xs valid)
      exact ⟨post, fun H => Family.continueSuccess hp got (run H) (valid.length.trans len) (next H)⟩
    | _ => rw [eq] at admitted; contradiction
  blind := by
    intro V W fit other same
    obtain ⟨inputs,got,typed⟩ := fit.get ht
    have admitted := (callee.valid _ (typed.env ps)).1
    rw [← same.get ht read, got]
    simp only [Option.getD_some]
    cases eq : callee.run (Env.ofList ps inputs) with
    | success outs =>
      rw [eq] at admitted
      have valid : Typed rs outs := admitted
      exact resume.blind ((fit.drop args).setAll xs valid) ((other.drop args).setAll xs valid)
        ((same.drop args).setAll xs valid.length valid.length .refl)
    | _ => rfl
  sites := joinSites callee.sites resume.sites
  says V :=
    match callee.run (Env.ofList ps ((V.get args).getD [])) with
    | .success values => resume.says ((V.drop args).setAll xs values)
    | _ => 0
  told := by
    intro V append H vs fit on run
    obtain ⟨inputs,read,typed⟩ := fit.get ht
    simp only [read, Option.getD_some]
    obtain ⟨admitted,all⟩ := callee.valid _ (typed.env ps)
    obtain ⟨_, zs, get, inner, _, tail⟩ := run.called hp
    cases read.symm.trans get
    cases eq : callee.run (Env.ofList ps inputs) with
    | success values =>
      rw [eq] at admitted all
      cases (all H).success.mp inner.unrecorded
      have valid : Typed rs zs := admitted
      exact resume.told ((fit.drop args).setAll xs valid) (joinSites_all on).2 tail
    | _ => rw [eq] at admitted; contradiction
  mute := by
    intro V W fit other same
    obtain ⟨inputs,got,typed⟩ := fit.get ht
    have admitted := (callee.valid _ (typed.env ps)).1
    rw [← same.get ht read, got]
    simp only [Option.getD_some]
    cases eq : callee.run (Env.ofList ps inputs) with
    | success outs =>
      rw [eq] at admitted
      have valid : Typed rs outs := admitted
      exact resume.mute ((fit.drop args).setAll xs valid) ((other.drop args).setAll xs valid)
        ((same.drop args).setAll xs valid.length valid.length .refl)
    | _ => rfl

/-- A certified two-arm match. The error is a panic marker and one array
represented by its two pointers. Each arm can have different padding. -/
def ResultMatch (P : Nat → Option PStmt) (i x good j bad w : Nat) : Prop :=
  P i = some (.invoke (fun _ => enumMatch2 (max w 2) w 2) [x] [(i+1,[good]),(j,[bad])])

private theorem removeHead {α : Type} (V : Env α) (x : Nat) (v : α) :
    (V.set x v).drop [x] = V.drop [x] := by
  simp [Env.drop, Env.set]

/-- Raw success passes exactly its payload, with all padding removed. -/
theorem ResultMatch.success {w : Nat} {v : Value} (test : ResultMatch P i x good j bad w)
    (length : v.length = w) (next : Family P H (i+1) ((V.drop [x]).set good v) out) :
    Family P H i (V.set x (0 :: (List.replicate (2-w) 0 ++ v))) out := by
  let tail := List.replicate (2-w) (0 : Felt) ++ v
  refine Family.invoke (vals := [0 :: tail]) (b := 0) (ys := [v]) test
    (by simp [Env.get, Env.find?_set, tail]) ⟨0, tail, rfl, ?_, .inl rfl⟩
    (enumMatch2_det _ _ _) ⟨0, tail, rfl, .inl ⟨rfl,rfl,?_⟩⟩ rfl rfl ?_
  · simp only [tail, List.length_append, List.length_replicate]
    omega
  · have eq : max w 2 - w = 2 - w := by omega
    simp [tail, eq]
  · rw [removeHead]
    exact next

/-- A recorded execution goes on with the same payload. -/
theorem ResultMatch.resumeSuccess {w : Nat} {v : Value} {append : Nat → Bool}
    (test : ResultMatch P i x good j bad w) (length : v.length = w)
    (run : Returns (Placed append P) H i (V.set x (0 :: (List.replicate (2-w) 0 ++ v))) vs) :
    Returns (Placed append P) H (i+1) ((V.drop [x]).set good v) vs := by
  obtain ⟨_, _, _, _, _, get, pre, rel, _, branch, _, tail⟩ := run.invoked test
  have known : (V.set x (0 :: (List.replicate (2-w) 0 ++ v))).get [x] =
      some [0 :: (List.replicate (2-w) 0 ++ v)] := by simp [Env.get, Env.find?_set]
  cases known.symm.trans get
  have eq : max w 2 - w = 2 - w := by omega
  have own : (enumMatch2 (max w 2) w 2).rel 0 [0 :: (List.replicate (2-w) 0 ++ v)] [v] :=
    ⟨0, _, rfl, .inl ⟨rfl,rfl,by simp [eq]⟩⟩
  obtain ⟨rfl, rfl⟩ := enumMatch2_det _ _ _ _ _ _ _ _ pre own rel
  cases branch
  rwa [removeHead] at tail

/-- Raw failure passes the actual payload, preserving the free address even
when the second pointer wraps to zero in the field. -/
theorem ResultMatch.failure {w : Nat} {p : Felt} (test : ResultMatch P i x good j bad w)
    (next : Total P H j ((V.drop [x]).set bad [p,p+1]) vs) :
    Total P H i (V.set x (1 :: (List.replicate (w-2) 0 ++ [p,p+1]))) vs := by
  let tail := List.replicate (w-2) 0 ++ [p,p+1]
  refine Total.invoke (vals := [1 :: tail]) (b := 1) (outs := [[p,p+1]]) test
    (by simp [Env.get, Env.find?_set, tail]) ⟨1, tail, rfl, ?_, .inr rfl⟩
    (enumMatch2_det _ _ _) ⟨1, tail, rfl, .inr ⟨rfl,rfl,?_⟩⟩ rfl rfl ?_
  · simp only [tail, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  · have eq : max w 2 - 2 = w - 2 := by omega
    simp [tail, eq]
  · rw [removeHead]
    exact next

/-- A checked failure continuation valid for every permissible pointer and
every value of the remaining live bindings. -/
def FailurePath (P : Nat → Option PStmt) (i : Nat) (T : Env Ty) (r bad pad : Nat) : Prop :=
  ∀ (V : Env Value) (q p : Felt), Fits T V → V.find? r = some [q] → ∀ H,
    Total P H i (V.set bad [p,p+1]) (Outcome.render p (.failure (some q) pad))

/-- Rewrap the two original pointer cells on the caller's error arm. -/
theorem FailurePath.wrap {y pad : Nat} (w : Wrap P i bad y pad (some r)) :
    FailurePath P i (resources (some r)) r bad pad := by
  intro V q p fit read H
  have ht := w.total (H := H) fit p
  change Total P H i _ (Outcome.render p (.failure (some (part ((V.find? r).getD []) 0)) pad)) at ht
  rw [read] at ht
  exact ht

/-- Drop one explicitly identified saved value before rewrapping the
payload. Both the returning range pointer and the payload must be distinct
from the consumed binding. The checker resolves the drop permission. -/
theorem FailurePath.dropSaved {pad z : Nat} {t : Ty}
    (hp : P i = some (.invoke (fun _ => dropValue) [z] [(i+1,[])]))
    (saved : T.find? z = some t) (resource : r ≠ z) (payload : bad ≠ z)
    (tail : FailurePath P (i+1) (T.drop [z]) r bad pad) : FailurePath P i T r bad pad := by
  intro V q p fit read H
  obtain ⟨v,hv,_⟩ := fit z t saved
  refine Total.invoke (vals := [v]) (b := 0) (outs := []) hp
    (by simp [Env.get, Env.find?_set, Ne.symm payload, hv])
    ⟨v,rfl⟩ dropValue_det ⟨rfl,⟨v,rfl⟩,rfl⟩ rfl rfl ?_
  have same : ((V.set bad [p,p+1]).drop [z]) = (V.drop [z]).set bad [p,p+1] := by
    simp [Env.set, Env.drop, payload]
  rw [same]
  exact tail _ q p (fit.drop [z]) (by simp [Env.find?_drop, resource, read]) H

/-- The error arm starts at the specified branch alignment. -/
theorem FailurePath.align {pad : Nat}
    (hp : P i = some (.invoke (fun _ => nothing) [] [(i+1,[])]))
    (tail : FailurePath P (i+1) T r bad pad) : FailurePath P i T r bad pad := by
  intro V q p fit read H
  refine Total.invoke (vals := []) (b := 0) (outs := []) hp rfl rfl nothing_det
    ⟨rfl,rfl,rfl⟩ rfl rfl ?_
  have unchanged : (V.set bad [p,p+1]).drop [] = V.set bad [p,p+1] :=
    List.filter_eq_self.mpr (by simp)
  rw [unchanged]
  exact tail V q p fit read H

/-- The called function consumes its arguments. Its range-check result is
live on both arms, and the matched enum reference has been consumed. -/
def afterMatch {α : Type} (V : Env α) (args : List Nat) (r x : Nat) (rc : α) : Env α :=
  ((V.drop args).set r rc).drop [x]

private theorem liveRc (fit : Fits T V) (args : List Nat) (r x : Nat) (q : Felt) :
    Fits (afterMatch T args r x (scalar .rc)) (afterMatch V args r x [q]) := by
  have valid : Typed [scalar .rc] [[q]] := .cons (.cons trivial .nil) .nil
  exact ((fit.drop args).setAll [r] valid).drop [x]

/-- Match a result returned by a nested call. The successful data is checked
against its actual domain before resuming. Errors can only follow a proven
path preserving their original address choice, lengths, padding and RC. -/
def Flow.matchResult {child parent : Nat} {data result : Ty}
    (hp : P i = some (.call entry ps args [r,x])) (ht : T.get args = some ts)
    (read : ts.all Ty.readable) (callee : Flow P entry (Env.ofList ps ts) (.result child data true))
    (distinct : r ≠ x) (flat : data.flat)
    (test : ResultMatch P (i+1) x good j bad data.cells.length)
    (success : Flow P (i+2) ((afterMatch T args r x (scalar .rc)).set good data)
      (.result parent result true))
    (failure : FailurePath P j (afterMatch T args r x (scalar .rc)) r bad (result.cells.length-2)) :
    Flow P i T (.result parent result true) where
  run V :=
    match callee.run (Env.ofList ps ((V.get args).getD [])) with
    | .success [[q], raw] =>
      let dataCells := raw.tail.drop (2-data.cells.length)
      success.run ((afterMatch V args r x [q]).set good dataCells)
    | .failure rc _ => .failure rc (result.cells.length-2)
    | _ => .payload
  valid := by
    intro V fit
    obtain ⟨vs,hv,typed⟩ := fit.get ht
    simp only [hv, Option.getD_some]
    obtain ⟨admitted,run⟩ := callee.valid _ (typed.env ps)
    cases eq : callee.run (Env.ofList ps vs) with
    | payload =>
      rw [eq] at admitted
      contradiction
    | panic | emptySpan =>
      rw [eq] at admitted
      contradiction
    | success values =>
      rw [eq] at admitted run
      obtain ⟨rc,cells,present,legal,raw⟩ := admitted.success
      cases rc with
      | none => contradiction
      | some q =>
        subst values
        have proper : Typed [data] [cells] := .cons (Ty.ofFlat flat legal) .nil
        have guard := (liveRc fit args r x q).setAll [good] proper
        obtain ⟨post,cont⟩ := success.valid _ guard
        simp
        refine ⟨post, fun H => Family.continueSuccess hp hv (run H) rfl ?_⟩
        exact test.success legal.length (cont H)
    | failure rc pad =>
      rw [eq] at admitted run
      obtain ⟨present, rfl⟩ := (show rc.isSome = true ∧ pad = data.cells.length - 2 from admitted)
      cases rc with
      | none => contradiction
      | some q =>
        refine ⟨⟨rfl,rfl⟩, fun H => Family.call hp hv (run H) (fun _ => rfl) (fun p => ?_)⟩
        have read : (afterMatch V args r x [q]).find? r = some [q] := by
          simp [afterMatch, Env.find?_drop, Env.find?_set, distinct]
        exact test.failure (failure _ q p (liveRc fit args r x q) read H)
  blind := by
    intro V W fit other same
    obtain ⟨vs,hv,typed⟩ := fit.get ht
    have admitted := (callee.valid _ (typed.env ps)).1
    rw [← same.get ht read, hv]
    simp only [Option.getD_some]
    cases eq : callee.run (Env.ofList ps vs) with
    | payload => rfl
    | failure _ _ => rfl
    | panic | emptySpan => rfl
    | success values =>
      rw [eq] at admitted
      obtain ⟨rc,cells,present,legal,raw⟩ := admitted.success
      cases rc with
      | none => contradiction
      | some q =>
        subst values
        have proper : Typed [data] [cells] := .cons (Ty.ofFlat flat legal) .nil
        have guard := (liveRc fit args r x q).setAll [good] proper
        simp
        exact success.blind guard ((liveRc other args r x q).setAll [good] proper)
          ((((same.drop args).set _ _ fun _ => rfl).drop [x]).set _ _ fun _ => rfl)
  sites := joinSites callee.sites success.sites
  says V :=
    match callee.run (Env.ofList ps ((V.get args).getD [])) with
    | .success [[q], raw] =>
      success.says ((afterMatch V args r x [q]).set good (raw.tail.drop (2-data.cells.length)))
    | .failure _ _ => callee.says (Env.ofList ps ((V.get args).getD []))
    | _ => 0
  told := by
    intro V append H vs fit on run
    obtain ⟨inputs,hv,typed⟩ := fit.get ht
    simp only [hv, Option.getD_some]
    obtain ⟨admitted,all⟩ := callee.valid _ (typed.env ps)
    obtain ⟨_, zs, get, inner, _, tail⟩ := run.called hp
    cases hv.symm.trans get
    cases eq : callee.run (Env.ofList ps inputs) with
    | payload =>
      rw [eq] at admitted
      contradiction
    | panic | emptySpan =>
      rw [eq] at admitted
      contradiction
    | success values =>
      rw [eq] at admitted all
      cases (all H).success.mp inner.unrecorded
      obtain ⟨rc,cells,present,legal,raw⟩ := admitted.success
      cases rc with
      | none => contradiction
      | some q =>
        subst zs
        have proper : Typed [data] [cells] := .cons (Ty.ofFlat flat legal) .nil
        have next := test.resumeSuccess legal.length tail
        simp
        exact success.told ((liveRc fit args r x q).setAll [good] proper) (joinSites_all on).2 next
    | failure rc pad =>
      have word := callee.told (typed.env ps) (joinSites_all on).1 inner
      rw [eq] at admitted word
      obtain ⟨present, rfl⟩ := (show rc.isSome = true ∧ pad = data.cells.length - 2 from admitted)
      cases rc with
      | none => contradiction
      | some q =>
        obtain ⟨p, rfl, word⟩ := word
        have read : (afterMatch V args r x [q]).find? r = some [q] := by
          simp [afterMatch, Env.find?_drop, Env.find?_set, distinct]
        exact ⟨p, (test.failure (failure _ q p (liveRc fit args r x q) read H)).unique tail.unrecorded, word⟩
  mute := by
    intro V W fit other same
    obtain ⟨vs,hv,typed⟩ := fit.get ht
    have admitted := (callee.valid _ (typed.env ps)).1
    rw [← same.get ht read, hv]
    simp only [Option.getD_some]
    cases eq : callee.run (Env.ofList ps vs) with
    | payload => rfl
    | failure _ _ => rfl
    | panic | emptySpan => rfl
    | success values =>
      rw [eq] at admitted
      obtain ⟨rc,cells,present,legal,raw⟩ := admitted.success
      cases rc with
      | none => contradiction
      | some q =>
        subst values
        have proper : Typed [data] [cells] := .cons (Ty.ofFlat flat legal) .nil
        have guard := (liveRc fit args r x q).setAll [good] proper
        simp
        exact success.mute guard ((liveRc other args r x q).setAll [good] proper)
          ((((same.drop args).set _ _ fun _ => rfl).drop [x]).set _ _ fun _ => rfl)

end HairyCairoSpec.Refine.TypedFlow
