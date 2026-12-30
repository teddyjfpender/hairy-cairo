import HairyCairoChecker.SierraCasm.AutomaticSafe
import HairyCairoChecker.Starknet.Given

/-! # The explicit price argument of `withdraw_gas_all`

A price table in the runtime does not bound the prices read through an arbitrary pointer.
The plan below names at most one Sierra variable at each statement. The check requires *every*
incoming edge to establish that this variable contains the pointer returned by
`get_builtin_costs`. A call and its continuation both start without such a claim.

`guarded` restricts a rule to those values at its invocation. The two execution lemmas show
that all executions, including those reaching a bad invocation, survive that restriction.
No additional condition is imposed on memory, input or replies. -/

namespace HairyCairoChecker.V1.Starknet.PricePath

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (RunContext ExecSem)

local notation "Value" => HairyCairoSpec.Sierra.Value

/-- The price pointer, if tracked, is held in this variable before the statement. -/
abbrev Plan := Nat → Option Nat

/-- A candidate plan. Track the result of a load across in-place stores. The check below
also examines branches that do not follow this textual order. -/
def propose (p : Sierra) (md : Meta) : Array (Option Nat) :=
  let (_, marks) := (List.range p.stmts.size).foldl (init := (none, #[])) fun (m, marks) i =>
    let after := match sourceAt p md i with
      | some (.getBuiltinCosts _, _, [⟨none, [x]⟩]) => some x
      | some (.storeTemp, [x], [⟨none, [y]⟩]) => if x == y then m else none
      | _ => none
    (after, marks.push m)
  marks

/-- What a mark asserts. -/
def Holds (m : Option Nat) (H : RunContext) (V : Refine.Env Value) : Prop :=
  ∀ x, m = some x → V.find? x = some [H.priceTable]

/-- A function entry needs no incoming pointer. -/
theorem clear {m : Option Nat} {H : RunContext} {V : Refine.Env Value}
    (e : m = none) : Holds m H V := by
  subst m
  intro _ h
  cases h

/-- How a branch can establish the mark at its destination. -/
def edge (src : Option (Impl × List Nat × List SBranch)) (before after : Option Nat)
    (xs : List Nat) : Bool :=
  match after with
  | none => true
  | some x =>
    match src with
    | some (.getBuiltinCosts _, _, _) => xs == [x]
    | some (.storeTemp, [y], _) => before == some x && xs == [y]
    | _ => false

/-- Check all branches, call sites and return continuations. -/
def row (p : Sierra) (md : Meta) (m : Plan) (i : Nat) : Bool :=
  match strictMeaning p md i with
  | some (.invoke _ _ brs) => brs.all fun (t, xs) => edge (sourceAt p md i) (m i) (m t) xs
  | some (.call entry ..) => (m entry).isNone && (m (i+1)).isNone
  | _ => true

/-- Verify the entire plan. -/
def checks (p : Sierra) (md : Meta) (m : Plan) : Bool :=
  (List.range p.stmts.size).all (row p md m)

/-- The plan excludes all function entries. If a proposal is invalid, use no marks. -/
def plan (p : Sierra) (md : Meta) :
    {m : Plan // checks p md m ∧ ∀ f ∈ p.funcs, m f.entry = none} :=
  let empty : {m : Plan // checks p md m ∧ ∀ f ∈ p.funcs, m f.entry = none} :=
    ⟨fun _ => none, by
      apply List.all_eq_true.mpr
      intro i _
      unfold row
      split <;> simp [edge]
    , fun _ _ => rfl⟩
  if md.usages.isEmpty then empty else
    -- Build the array once, before looking up marks along the control-flow edges.
    let marks := propose p md
    let m : Plan := fun i => (marks[i]?).join
    if ok : checks p md m ∧ p.funcs.all (fun f => (m f.entry).isNone) then
      ⟨m, ok.1, fun f mem => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok.2 f mem)⟩
    else empty

variable {p : Sierra} {md : Meta} {m : Plan} {i : Nat} {H : RunContext}
    {V : Refine.Env Value} {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    {vs ys : List Value} {b t : Nat} {xs : List Nat}

private theorem verified (ok : checks p md m) (i : Nat) : row p md m i := by
  by_cases lt : i < p.stmts.size
  · exact List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  · have no := Array.getElem?_eq_none (show p.stmts.size ≤ i from Nat.le_of_not_lt lt)
    simp [row, strictMeaning, exportsAt, arithmeticMeaning, withInversion, deferredAt, meaning,
      sourceAt, no]

private theorem invoke (ok : checks p md m) (here : Holds (m i) H V)
    (code : strictMeaning p md i = some (.invoke sem args brs))
    (get : V.get args = some vs) (rel : (sem H).rel b vs ys) (at' : brs[b]? = some (t,xs)) :
    Holds (m t) H ((V.drop args).setAll xs ys) := by
  have edges := verified ok i
  simp only [row, code, List.all_eq_true] at edges
  have found := edges (t,xs) (List.mem_of_getElem? at')
  intro x hx
  simp only [edge, hx] at found
  split at found
  · rename_i _ _ _ src
    cases Option.some.inj (code.symm.trans (Automatic.ordinary src
      (by simp only [deferredAt, src]) (by nofun)))
    obtain ⟨_, _, rfl⟩ := rel
    cases beq_iff_eq.mp found
    simp [Refine.Env.setAll, Refine.Env.find?_set]
  · rename_i y _ src
    cases Option.some.inj (code.symm.trans (Automatic.ordinary src
      (by simp only [deferredAt, src]) (by nofun)))
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    obtain ⟨hm, rfl⟩ := found
    obtain ⟨_, v, rfl, rfl⟩ := rel
    have held := here x hm
    by_cases eq : x = y
    · subst y
      simp [Refine.Env.get, held] at get
      simp [Refine.Env.setAll, Refine.Env.find?_set, ← get]
    · simp [Refine.Env.setAll, Refine.Env.find?_set, Refine.Env.find?_drop, eq, held]
  · cases found

private theorem call (ok : checks p md m) {entry : Nat} {ps : List Nat}
    (code : strictMeaning p md i = some (.call entry ps args xs)) :
    m entry = none ∧ m (i+1) = none := by
  have good := verified ok i
  simpa only [row, code, Bool.and_eq_true, Option.isNone_iff_eq_none] using good

/-- The third operand is the runtime pointer when its variable has this mark. -/
def Required (mark : Option Nat) (args : List Nat) (vs : List Value) (H : RunContext) : Prop :=
  ∀ a b x, args = [a,b,x] → mark = some x → vs[2]? = some [H.priceTable]

private theorem required (here : Holds (m i) H V) (get : V.get args = some vs) :
    Required (m i) args vs H := by
  rintro a b x rfl hx
  simp [Refine.Env.get, here x hx] at get
  cases ha : V.find? a <;> cases hb : V.find? b <;> simp [ha, hb] at get
  cases get
  rfl

/-- Restrict a rule to executions with the proved pointer. -/
def guard (mark : Option Nat) (args : List Nat) (sem : ExecSem) : ExecSem := fun H =>
  { branches := (sem H).branches
    pre := fun vs => Required mark args vs H → (sem H).pre vs
    rel := fun b vs ys => Required mark args vs H ∧ (sem H).rel b vs ys }

private def protect (mark : Option Nat) : PStmt → PStmt
  | .invoke sem args brs => .invoke (guard mark args sem) args brs
  | st => st

/-- Use the pointer fact only at the statement where the plan proves it. -/
def guarded (m : Plan) (P : Nat → Option PStmt) (i : Nat) : Option PStmt :=
  (P i).map (protect (m i))

private theorem atGuard {P : Nat → Option PStmt} {st : PStmt} (h : P i = some st) :
    guarded m P i = some (protect (m i) st) := by simp only [guarded, h, Option.map_some]

private def guardRule (mark : Option Nat) (args : List Nat)
    (r : RuleUnder (fun _ _ _ => True) sem) : RuleUnder (fun _ _ _ => True) (guard mark args sem) where
  inputs := r.inputs
  outputs := r.outputs
  valid n lt vs H _ all :=
    ⟨fun _ => (r.valid n lt vs H trivial all).1, fun b ys ⟨_, rel⟩ => (r.valid n lt vs H trivial all).2 b ys rel⟩

/-- Existing rules do not require the additional fact. -/
theorem localGuard {P : Nat → Option PStmt} {tab : Table} {f : Fun} {T : Refine.Env Shape}
    (h : Local P tab i f T) : Local (guarded m P) tab i f T := by
  cases h with
  | ret a b c => exact .ret (atGuard a) b c
  | invoke r a b c d => exact .invoke (guardRule _ _ r) (atGuard a) b c d
  | call d a b c e f g h => exact .call d (atGuard a) b c e f g h

variable {K : RunContext → Prop}

private theorem atBoth {P : Nat → Option PStmt} {st : PStmt} (h : P i = some st) :
    guarded m (given K P) i = some (protect (m i) (st.given K)) := by
  simp only [guarded, given, h, Option.map_some]

/-- Every return remains a return. -/
theorem returns (ok : checks p md m) (hk : K H) (r : Returns (strictMeaning p md) H i V vs)
    (here : Holds (m i) H V) : Returns (guarded m (given K (strictMeaning p md))) H i V vs := by
  induction r with
  | ret a b => exact .ret (atBoth a) b
  | invoke a b c d e f _ ih =>
    exact .invoke (atBoth a) b (fun _ _ => c) ⟨required here b, hk, d⟩ e f (ih (invoke ok here a b d e))
  | call a b _ d _ ih ih' =>
    have h := call ok a
    exact .call (atBoth a) b (ih (clear h.1)) d (ih' (clear h.2))

/-- Reaching a bad invocation cannot be concealed by the guard. -/
theorem illTyped (ok : checks p md m) (hk : K H) (bad : IllTyped (strictMeaning p md) H i V)
    (here : Holds (m i) H V) : IllTyped (guarded m (given K (strictMeaning p md))) H i V := by
  induction bad with
  | here a b no => exact .here (atBoth a) b fun pre => no (pre (required here b) hk)
  | invoke a b c d e f _ ih =>
    exact .invoke (atBoth a) b (fun _ _ => c) ⟨required here b, hk, d⟩ e f (ih (invoke ok here a b d e))
  | callIn a b _ ih => exact .callIn (atBoth a) b (ih (clear (call ok a).1))
  | callRet a b ret len _ ih =>
    have h := call ok a
    exact .callRet (atBoth a) b (returns ok hk ret (clear h.1)) len (ih (clear h.2))

/-- With an explicit, tracked pointer we can reuse the proof of implicit withdrawals.
Neither the counter bound nor the price ceiling is inferred from the pointer. -/
def explicit {r g x k a : Nat} {counts : List Nat} (table : ∀ H, K H → PriceTable H)
    (small : ceiling k counts < limit) :
    SRule (guard (some x) [r,g,x] (within K (Impl.withdrawGasAll k counts).sem)) where
  inputs := [.cells 1, .gas a, .cells 1]
  outputs := [[.cells 1, .gas (a+k)], [.cells 1, .gas a]]
  valid n lt _ H h := by
    cases h with | cons hr t =>
    cases t with | cons hg t =>
    obtain ⟨_, rfl, hp⟩ := Safe.one t
    obtain ⟨v, rfl⟩ := cell hp
    obtain ⟨rc, rfl⟩ := cell hr
    obtain ⟨z, rfl, hz⟩ := hg
    obtain ⟨pre, all⟩ := (chargedWithdraw (a := a) table small).valid n lt [[rc], [z]] H
      (.cons hr (.cons ⟨z, rfl, hz⟩ .nil))
    have atPrice : Required (some x) [r,g,x] [[rc], [z], [v]] H → v = H.priceTable := by
      intro needs
      exact (List.cons.inj (Option.some.inj (needs r g x rfl rfl))).1
    constructor
    · intro needs htable
      have bound : n < 2 ^ 128 := lt
      exact ⟨rc, z, v, rfl, by omega, by rw [atPrice needs]; exact (pre htable).2⟩
    · rintro b ys ⟨needs, htable, _, _, _, e, rel⟩
      cases e
      rw [atPrice needs] at rel
      exact all b ys ⟨htable, rel⟩

end HairyCairoChecker.V1.Starknet.PricePath
