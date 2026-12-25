import HairyCairoChecker.Trust.Host

/-! # One linear pointer through a whole execution

A contract gets one System pointer. Every system call takes the current pointer and returns the next
one, and the entry point returns the last. If that holds for a program, the calls it made are one
chain, and a reader can find them from the first and the last pointer alone.

`Plan` says which variable holds the pointer at each statement, and `stmtOk` checks one statement of
it. The plan is untrusted. `Traced.linked` turns the check into a fact about every execution: loops,
recursion and calls included. The same argument serves the pointer of any builtin segment. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)
open HairyCairoChecker.V1.Host (Traced Guard Inst)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-- Where the pointer is. -/
structure Place where
  /-- The variable that holds it, or `none` in a function that has no such pointer. -/
  var : Option Nat
  /-- Its position in the results of the function. -/
  out : Nat
  deriving DecidableEq, Repr

/-- The place at each reachable statement. -/
abbrev Plan := Nat → Option Place

/-- Statements that use the pointer, by its position in the operands. The new pointer has the same
position in the results. -/
abbrev Port := Nat → Option Nat

/-- Statements that only move a value: operand position to result position. -/
abbrev Keep := Nat → Nat → Option Nat

/-- What the names mean for the relations of the program. -/
structure Port.Means (port : Port) (keep : Keep) (P : Nat → Option PStmt) (H : RunContext) : Prop where
  /-- A use reads one pointer and returns one. -/
  uses : ∀ {i k sem args brs}, port i = some k → P i = some (.invoke sem args brs) →
    ∀ {b vals outs}, (sem H).rel b vals outs → ∃ p q, vals[k]? = some [p] ∧ outs[k]? = some [q]
  /-- A move returns the value it got. -/
  moves : ∀ {i k j sem args brs}, keep i k = some j → P i = some (.invoke sem args brs) →
    ∀ {b vals outs}, (sem H).rel b vals outs → outs[j]? = vals[k]?

/-! ## The check of one statement -/

/-- The variable at position `k`, if no later position overwrites it. -/
def bound (xs : List Nat) (k : Nat) : Option Nat :=
  xs[k]?.bind fun y => if (xs.drop (k + 1)).contains y then none else some y

private def lands (F : Plan) (t : Nat) (var : Option Nat) (out : Nat) : Bool := F t == some ⟨var, out⟩

private def branch (F : Plan) (out k : Nat) (b : Nat × List Nat) : Bool :=
  match bound b.2 k with
  | some y => lands F b.1 (some y) out
  | none => false

/-- One statement keeps to the plan. -/
def stmtOk (F : Plan) (port : Port) (keep : Keep) (i : Nat) (here : Place) : PStmt → Bool
  | .ret args => match here.var with
    | none => true
    | some x => args[here.out]? == some x
  | .invoke _ args brs => match port i, here.var with
    | some k, some x => args[k]? == some x && brs.all (branch F here.out k)
    | some _, none => false
    | none, none => brs.all fun b => lands F b.1 none here.out
    | none, some x =>
      if args.contains x then
        match keep i (args.idxOf x) with
        | some j => brs.all (branch F here.out j)
        | none => false
      else brs.all fun b => !b.2.contains x && lands F b.1 (some x) here.out
  | .call entry ps args xs => match here.var, F entry with
    | none, some ⟨none, _⟩ => lands F (i + 1) none here.out
    | some x, some ⟨callee, o⟩ =>
      if args.contains x then
        callee.isSome && bound ps (args.idxOf x) == callee && branch F here.out o (i + 1, xs)
      else callee == none && !xs.contains x && lands F (i + 1) (some x) here.out
    | _, _ => false

/-! ## Values of variables -/

private theorem get_at {V : Refine.Env Value} : ∀ {xs : List Nat} {vs : List Value} {k x : Nat},
    V.get xs = some vs → xs[k]? = some x → vs[k]? = V.find? x
  | [], _, _, _, _, h => by simp at h
  | y :: xs, _, k, x, h, hx => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, ws, rest, rfl⟩ := h
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx ⊢; rw [← hx, hv]
    | succ k => simpa using get_at (xs := xs) rest (by simpa using hx)

private theorem other {α : Type} : ∀ {xs : List Nat} {vs : List α} {V : Refine.Env α} {x : Nat},
    x ∉ xs → (V.setAll xs vs).find? x = V.find? x
  | [], _, _, _, _ => by simp [Refine.Env.setAll]
  | _ :: _, [], _, _, _ => rfl
  | y :: xs, v :: vs, V, x, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Refine.Env.setAll, other h.2, Refine.Env.find?_set]
    simp [h.1]

/-- The value at a position whose variable is not overwritten. -/
theorem set_at {α : Type} : ∀ {xs : List Nat} {vs : List α} {V : Refine.Env α} {k y : Nat} {v : α},
    bound xs k = some y → vs[k]? = some v → (V.setAll xs vs).find? y = some v
  | [], _, _, _, _, _, h, _ => by simp [bound] at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | x :: xs, w :: vs, V, 0, y, v, h, hv => by
    simp only [bound, List.getElem?_cons_zero, Option.bind_some, Nat.zero_add, List.drop_succ_cons,
      List.drop_zero, Option.ite_none_left_eq_some, Option.some.injEq] at h hv
    obtain ⟨last, rfl⟩ := h
    rw [Refine.Env.setAll, other (by simpa using last), Refine.Env.find?_set, hv]
    simp
  | x :: xs, w :: vs, V, k + 1, y, v, h, hv => by
    refine set_at (xs := xs) (k := k) ?_ (by simpa using hv)
    simpa [bound] using h

private theorem unused {V : Refine.Env Value} {args : List Nat} {x : Nat} (h : x ∉ args) :
    (V.drop args).find? x = V.find? x := by
  rw [Refine.Env.find?_drop]; simp [h]

private theorem index {args : List Nat} {x : Nat} (h : args.contains x = true) :
    args[args.idxOf x]? = some x := by
  have mem : x ∈ args := by simpa using h
  have lt := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]

/-! ## The chain -/

variable {port : Port} {keep : Keep} {F : Plan} {P : Nat → Option PStmt} {g : Nat → Option Guard}
  {H : RunContext}

/-- The uses in a log, each at the pointer that the one before it returned. -/
inductive Linked (port : Port) : Felt → List Inst → Felt → Prop where
  /-- Nothing more. -/
  | nil {p : Felt} : Linked port p [] p
  /-- An entry that is no use. -/
  | skip {p q : Felt} {x : Inst} {L : List Inst} : port x.1 = none → Linked port p L q →
      Linked port p (x :: L) q
  /-- A use. -/
  | step {p q r : Felt} {k : Nat} {x : Inst} {L : List Inst} : port x.1 = some k →
      x.2.2.1[k]? = some [p] → x.2.2.2[k]? = some [q] → Linked port q L r → Linked port p (x :: L) r

theorem Linked.append {p q r : Felt} {L M : List Inst} (h : Linked port p L q) (m : Linked port q M r) :
    Linked port p (L ++ M) r := by
  induction h with
  | nil => exact m
  | skip no _ ih => exact .skip no (ih m)
  | step on a b _ ih => exact .step on a b (ih m)

private theorem quiet {L : List Inst} (h : ∀ x ∈ L, port x.1 = none) (p : Felt) : Linked port p L p := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    exact .skip (h x List.mem_cons_self) (ih fun y m => h y (List.mem_cons_of_mem _ m))

/-- What the plan promises for an execution from a statement at `here`. -/
def Kept (port : Port) (here : Place) (V : Refine.Env Value) (vs : List Value) (L : List Inst) : Prop :=
  match here.var with
  | none => ∀ x ∈ L, port x.1 = none
  | some x => ∀ p, V.find? x = some [p] → ∃ q, vs[here.out]? = some [q] ∧ Linked port p L q

private theorem lands_eq {t out : Nat} {var : Option Nat} (h : lands F t var out = true) :
    F t = some ⟨var, out⟩ := by simpa [lands] using h

private theorem branch_eq {t out k : Nat} {xs : List Nat} (h : branch F out k (t, xs) = true) :
    ∃ y, bound xs k = some y ∧ F t = some ⟨some y, out⟩ := by
  unfold branch at h
  split at h
  · next y e => exact ⟨y, e, lands_eq h⟩
  · cases h

/-- **One chain.** In every execution of a program that keeps to a plan, the uses of the pointer form
one chain from the pointer that went in to the pointer that came out. No use is missing from the
log, and none is out of order. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.linked
    (ok : ∀ i here st, F i = some here → P i = some st → stmtOk F port keep i here st = true)
    (means : port.Means keep P H) (logs : ∀ i, (port i).isSome → (g i).isSome)
    {i : Nat} {V : Refine.Env Value} {vs : List Value} {L : List Inst} (t : Traced P g H i V vs L) :
    ∀ here, F i = some here → Kept port here V vs L := by
  induction t with
  | @ret i V args vs stmt get =>
    intro here at_
    have h := ok _ _ _ at_ stmt
    simp only [stmtOk] at h
    unfold Kept
    split at h
    · intro x m; cases m
    · intro p hp
      exact ⟨p, by rw [get_at get (by simpa using h), hp], .nil⟩
  | @invoke i V sem args brs b vals outs t xs vs L stmt get _ rel target _ _ ih =>
    intro here at_
    have h := ok _ _ _ at_ stmt
    have mem : (t, xs) ∈ brs := List.mem_of_getElem? target
    have same : ∀ {p q : Felt}, port i = none → Linked port p L q →
        Linked port p ((if (g i).isSome then [(i, b, vals, outs)] else []) ++ L) q := by
      intro p q no l
      split
      · exact .skip no l
      · exact l
    simp only [stmtOk] at h
    split at h
    · next k x use var =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨y, last, next⟩ := branch_eq (h.2 _ mem)
      obtain ⟨p, q, hp, hq⟩ := means.uses use stmt rel
      have kept := ih _ next
      unfold Kept at kept ⊢
      rw [var]
      intro p' hp'
      rw [get_at get h.1, hp'] at hp
      cases hp
      obtain ⟨r, last, link⟩ := kept q (set_at last hq)
      refine ⟨r, last, ?_⟩
      rw [ite_eq_left (logs i (by rw [use]; rfl))]
      exact .step use (by rw [get_at get h.1, hp']) hq link
    · cases h
    · next no var =>
      have kept := ih _ (lands_eq (List.all_eq_true.mp h _ mem))
      unfold Kept at kept ⊢
      rw [var]
      intro x m
      rcases List.mem_append.mp m with m | m
      · split at m
        · cases List.mem_singleton.mp m; exact no
        · cases m
      · exact kept x m
    · next x no var =>
      unfold Kept
      rw [var]
      intro p hp
      split at h
      · next inside =>
        split at h
        · next j move =>
          obtain ⟨y, last, next⟩ := branch_eq (List.all_eq_true.mp h _ mem)
          have out := means.moves move stmt rel
          rw [get_at get (index inside), hp] at out
          obtain ⟨r, last, link⟩ := ih _ next p (set_at last out)
          exact ⟨r, last, same no link⟩
        · cases h
      · next outside =>
        have h := List.all_eq_true.mp h _ mem
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
        obtain ⟨r, last, link⟩ := ih _ (lands_eq h.2) p
          (by rw [other h.1, unused (by simpa using outside), hp])
        exact ⟨r, last, same no link⟩
  | @call i V entry ps args xs vals rets vs L₁ L₂ stmt get _ _ _ callee rest =>
    intro here at_
    have h := ok _ _ _ at_ stmt
    simp only [stmtOk] at h
    split at h
    · next var enter =>
      have first := callee _ enter
      have second := rest _ (lands_eq h)
      unfold Kept at first second ⊢
      rw [var]
      intro x m
      exact (List.mem_append.mp m).elim (first x) (second x)
    · next x c o var enter =>
      have first := callee _ enter
      unfold Kept
      rw [var]
      intro p hp
      split at h
      · next inside =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
        obtain ⟨⟨⟨y, rfl⟩, formal⟩, h⟩ := h
        obtain ⟨z, last, next⟩ := branch_eq h
        obtain ⟨q, back, link⟩ := first p (set_at formal (by rw [get_at get (index inside), hp]))
        obtain ⟨r, last, more⟩ := rest _ next q (set_at last back)
        exact ⟨r, last, link.append more⟩
      · next outside =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at h
        obtain ⟨⟨rfl, away⟩, next⟩ := h
        obtain ⟨r, last, more⟩ := rest _ (lands_eq next) p
          (by rw [other away, unused (by simpa using outside), hp])
        exact ⟨r, last, (quiet first p).append more⟩
    · cases h

end HairyCairoChecker.V1.Starknet
