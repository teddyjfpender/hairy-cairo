import HairyCairoSpec.Refine.AutomaticRelational
import HairyCairoSpec.Refine.Prefix

/-! # Safe typing of whole programs

This file proves the relational contract of `AutomaticRelational` for a program,
from one table of static types. The contract is weaker than one outcome: no
invocation is ill-typed, and every return has the declared types. It does not say
that a return exists, that it is unique, or what an array or a box points to.

Every statement is checked once, against the types that the table gives to its
successors and to the callee. A return is typed by induction on the execution that
reached it, so loops and recursion need no measure and no termination argument.

A shape describes the cells of one value. An array, a box or a dictionary is a
number of unconstrained cells: the Sierra relations do not say what its pointers
address. A rule that would need more than this does not exist here.
-/

namespace HairyCairoSpec.Refine.TypedFlow.Safe

open HairyCairoSpec.Sierra

/-- The cells of one value. An enum is a list of alternatives, each with its
selector, its padding and its payload. -/
inductive Shape where
  /-- A type of the deterministic fragment. -/
  | ty (t : Ty)
  /-- A gas counter that stays at least this far below the bound of its activation. -/
  | gas (spare : Nat)
  /-- Any cells, such as the pointers of an array, a box or a builtin. -/
  | cells (n : Nat)
  /-- No cells. -/
  | unit
  /-- Two values in a row. -/
  | pair (a b : Shape)
  /-- An enum without a variant. -/
  | none
  /-- One variant, and the rest of the enum. -/
  | alt (selector : Felt) (pad : Nat) (payload rest : Shape)
  deriving DecidableEq

/-- Number of cells. For an enum, that of the first variant. -/
def Shape.size : Shape → Nat
  | .ty t => t.cells.length
  | .gas _ => 1
  | .cells n => n
  | .unit | .none => 0
  | .pair a b => a.size + b.size
  | .alt _ pad x _ => 1 + pad + x.size

/-- The values of a shape, in an activation with the gas bound `n`. -/
def Shape.Valid (n : Nat) : Shape → Value → Prop
  | .ty t, v => t.Valid v
  | .gas a, v => ∃ g : Felt, v = [g] ∧ g.val + a ≤ n
  | .cells k, v => v.length = k
  | .unit, v => v = []
  | .pair a b, v => ∃ x y, v = x ++ y ∧ a.Valid n x ∧ b.Valid n y
  | .none, _ => False
  | .alt s pad x rest, v =>
    (∃ q w, q.length = pad ∧ v = s :: (q ++ w) ∧ x.Valid n w) ∨ rest.Valid n v

/-- Every value has exactly `size` cells. -/
def Shape.uniform : Shape → Bool
  | .pair a b => a.uniform && b.uniform
  | .alt _ pad x rest => x.uniform && rest.uniform && (rest == .none || rest.size == 1 + pad + x.size)
  | _ => true

theorem Shape.Valid.length {n : Nat} : ∀ {s : Shape} {v : Value}, s.uniform → s.Valid n v →
    v.length = s.size
  | .ty _, _, _, h => h.good.length
  | .gas _, _, _, ⟨_, h, _⟩ => by rw [h]; rfl
  | .cells _, _, _, h => h
  | .unit, _, _, h => by rw [show _ = [] from h]; rfl
  | .pair a b, _, u, ⟨x, y, h, hx, hy⟩ => by
    simp only [uniform, Bool.and_eq_true] at u
    rw [h, List.length_append, hx.length u.1, hy.length u.2]; rfl
  | .alt s pad x rest, v, u, h => by
    simp only [uniform, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at u
    rcases h with ⟨q, w, hq, rfl, hw⟩ | h
    · simp only [List.length_cons, List.length_append, hq, hw.length u.1.1, size]; omega
    · rcases u.2 with e | e
      · rw [e] at h; exact h.elim
      · rw [h.length u.1.2, e]; rfl

/-- Any cells of the right number form a value. -/
def Shape.free : Shape → Bool
  | .ty (.mk _ cs) => cs.all fun | .field | .rc | .handle _ | .hole => true | _ => false
  | .cells _ | .unit => true
  | .pair a b => a.free && b.free
  | _ => false

theorem Shape.free_valid {n : Nat} : ∀ {s : Shape} {v : Value}, s.free → v.length = s.size →
    s.Valid n v
  | .ty (.mk _ cs), v, f, h => by
    change Good cs v
    simp only [free, size, Ty.cells] at f h
    induction cs generalizing v with
    | nil => cases List.eq_nil_of_length_eq_zero h; exact .nil
    | cons c cs ih =>
      cases v with
      | nil => cases h
      | cons x v =>
        rw [List.all_cons, Bool.and_eq_true] at f
        refine .cons ?_ (ih _ f.2 (Nat.succ.inj h))
        cases c <;> first | trivial | exact absurd f.1 Bool.false_ne_true
  | .cells _, _, _, h => h
  | .unit, _, _, h => List.eq_nil_of_length_eq_zero h
  | .pair a b, v, f, h => by
    simp only [free, Bool.and_eq_true] at f
    simp only [size] at h
    exact ⟨v.take a.size, v.drop a.size, (List.take_append_drop ..).symm,
      free_valid f.1 (by rw [List.length_take]; omega), free_valid f.2 (by rw [List.length_drop]; omega)⟩

/-- No gas counter, so the bound of the activation does not matter. -/
def Shape.closed : Shape → Bool
  | .gas _ => false
  | .pair a b => a.closed && b.closed
  | .alt _ _ x rest => x.closed && rest.closed
  | _ => true

theorem Shape.closed_valid {n m : Nat} : ∀ {s : Shape} {v : Value}, s.closed → s.Valid n v →
    s.Valid m v
  | .ty _, _, _, h | .cells _, _, _, h | .unit, _, _, h => h
  | .none, _, _, h => h
  | .pair _ _, _, c, ⟨x, y, e, hx, hy⟩ => by
    simp only [closed, Bool.and_eq_true] at c
    exact ⟨x, y, e, closed_valid c.1 hx, closed_valid c.2 hy⟩
  | .alt _ _ _ _, _, c, h => by
    simp only [closed, Bool.and_eq_true] at c
    rcases h with ⟨q, w, hq, e, hw⟩ | h
    · exact .inl ⟨q, w, hq, e, closed_valid c.1 hw⟩
    · exact .inr (closed_valid c.2 h)

/-- A larger bound admits more. -/
theorem Shape.Valid.mono {n m : Nat} (le : n ≤ m) : ∀ {s : Shape} {v : Value}, s.Valid n v →
    s.Valid m v
  | .ty _, _, h | .cells _, _, h | .unit, _, h => h
  | .gas _, _, ⟨g, e, h⟩ => ⟨g, e, Nat.le_trans h le⟩
  | .none, _, h => h
  | .pair _ _, _, ⟨x, y, e, hx, hy⟩ => ⟨x, y, e, hx.mono le, hy.mono le⟩
  | .alt _ _ _ _, _, h => h.imp (fun ⟨q, w, hq, e, hw⟩ => ⟨q, w, hq, e, hw.mono le⟩) (·.mono le)

/-- Inclusion without looking inside a pair or a variant. -/
def Shape.covers (s t : Shape) : Bool :=
  s == t || (match s, t with | .gas a, .gas b => decide (b ≤ a) | _, _ => false) ||
    (t.free && s.uniform && s.size == t.size)

theorem Shape.covers_valid {n : Nat} {s t : Shape} {v : Value} (h : s.covers t) (hv : s.Valid n v) :
    t.Valid n v := by
  simp only [covers, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (rfl | h) | h
  · exact hv
  · split at h
    · obtain ⟨g, e, le⟩ := hv
      have := of_decide_eq_true h
      exact ⟨g, e, by omega⟩
    · cases h
  · exact free_valid h.1.1 ((hv.length h.1.2).trans h.2)

/-- Every value of the first shape is a value of the second. -/
def Shape.sub : Shape → Shape → Bool
  | .pair a b, .pair c d => (a.sub c && b.sub d) || (Shape.pair a b).covers (.pair c d)
  | .alt s p x a, .alt t q y b => s == t && p == q && x.sub y && a.sub b
  | s, t => s.covers t

theorem Shape.sub_valid {n : Nat} : ∀ {s t : Shape} {v : Value}, s.sub t → s.Valid n v →
    t.Valid n v := by
  intro s
  induction s with
  | pair a b iha ihb =>
    intro t v h hv
    cases t with
    | pair c d =>
      simp only [sub, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · obtain ⟨x, y, e, hx, hy⟩ := hv
        exact ⟨x, y, e, iha h.1 hx, ihb h.2 hy⟩
      · exact covers_valid h hv
    | _ => exact covers_valid h hv
  | alt s p x a ihx iha =>
    intro t v h hv
    cases t with
    | alt u q y b =>
      simp only [sub, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hx⟩, ha⟩ := h
      exact hv.imp (fun ⟨q, w, hq, e, hw⟩ => ⟨q, w, hq, e, ihx hx hw⟩) (iha ha)
    | _ => exact covers_valid h hv
  | _ => intro t v h hv; exact covers_valid h hv

/-- Whether the shape has a value at all, for bounds that cover its gas. -/
def Shape.lives : Shape → Bool
  | .none => false
  | .pair a b => a.lives && b.lives
  | .alt _ _ x rest => x.lives || rest.lives
  | .gas a => a == 0
  | _ => true

theorem Shape.inhabited (n : Nat) : ∀ {s : Shape}, s.lives → ∃ v, s.Valid n v
  | .ty t, _ => by
    obtain ⟨_, h⟩ := Typed.inhabited [t]
    cases h with | cons h _ => exact ⟨_, h⟩
  | .gas a, h => by
    simp only [lives, beq_iff_eq] at h
    exact ⟨[0], 0, rfl, by rw [h]; exact Nat.zero_le _⟩
  | .cells k, _ => ⟨List.replicate k 0, List.length_replicate ..⟩
  | .unit, _ => ⟨[], rfl⟩
  | .pair _ _, h => by
    simp only [lives, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := inhabited n h.1
    obtain ⟨y, hy⟩ := inhabited n h.2
    exact ⟨x ++ y, x, y, rfl, hx, hy⟩
  | .alt s pad _ _, h => by
    simp only [lives, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨w, hw⟩ := inhabited n h
      exact ⟨s :: (List.replicate pad 0 ++ w), .inl ⟨_, w, List.length_replicate .., rfl, hw⟩⟩
    · obtain ⟨v, hv⟩ := inhabited n h
      exact ⟨v, .inr hv⟩

/-- One value for each shape. -/
abbrev All (n : Nat) := Aligned (Shape.Valid n)

/-- Pointwise inclusion with equal length. -/
def subs : List Shape → List Shape → Bool
  | [], [] => true
  | s :: ss, t :: ts => s.sub t && subs ss ts
  | _, _ => false

theorem subs_valid {n : Nat} : ∀ {ss ts : List Shape} {vs : List Value}, subs ss ts → All n ss vs →
    All n ts vs
  | [], [], _, _, h => h
  | _ :: _, _ :: _, _, h, .cons hv rest => by
    simp only [subs, Bool.and_eq_true] at h
    exact .cons (Shape.sub_valid h.1 hv) (subs_valid h.2 rest)

theorem all_mono {n m : Nat} (le : n ≤ m) {ss : List Shape} {vs : List Value} (h : All n ss vs) :
    All m ss vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono le) ih

theorem all_inhabited (n : Nat) : ∀ {ss : List Shape}, ss.all Shape.lives → ∃ vs, All n ss vs
  | [], _ => ⟨[], .nil⟩
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := Shape.inhabited n h.1
    obtain ⟨vs, hs⟩ := all_inhabited n h.2
    exact ⟨v :: vs, .cons hv hs⟩

/-! ## Environments -/

/-- The tracked variables exist and have their shapes. -/
def Fits (n : Nat) (T : Env Shape) (V : Env Value) : Prop :=
  ∀ x s, T.find? x = some s → ∃ v, V.find? x = some v ∧ s.Valid n v

variable {n : Nat} {T U : Env Shape} {V : Env Value} {ss : List Shape} {vs : List Value}

theorem Fits.drop (h : Fits n T V) (xs : List Nat) : Fits n (T.drop xs) (V.drop xs) := by
  intro x s hs
  rw [Env.find?_drop] at hs ⊢
  split at hs
  · cases hs
  · rename_i hx; simp only [hx]; exact h x s hs

theorem Fits.setAll (h : Fits n T V) (xs : List Nat) (g : All n ss vs) :
    Fits n (T.setAll xs ss) (V.setAll xs vs) := by
  induction g generalizing T V xs with
  | nil => cases xs <;> exact h
  | @cons s _ v _ hv _ ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      apply ih
      intro y u hu
      rw [Env.find?_set] at hu ⊢
      split at hu
      · subst y; cases hu; exact ⟨v, by simp, hv⟩
      · rename_i hy; simp only [hy]; exact h y u hu

theorem env (h : All n ss vs) (xs : List Nat) : Fits n (Env.ofList xs ss) (Env.ofList xs vs) :=
  Fits.setAll (T := []) (V := []) (by intro x t ht; cases ht) xs h

theorem Fits.get (h : Fits n T V) : ∀ {xs : List Nat} {us : List Shape} {vs : List Value},
    T.get xs = some us → V.get xs = some vs → All n us vs
  | [], _, _, ht, hv => by cases ht; cases hv; exact .nil
  | x :: xs, _, _, ht, hv => by
    obtain ⟨s, _, hs, hss, rfl⟩ := mapM_cons_some.mp ht
    obtain ⟨v, _, hv₀, hvs, rfl⟩ := mapM_cons_some.mp hv
    obtain ⟨w, hw, ok⟩ := h x s hs
    cases Option.some.inj (hw.symm.trans hv₀)
    exact .cons ok (Fits.get h (xs := xs) hss hvs)

/-- The first environment promises no more than the second. -/
def below (T U : Env Shape) : Bool := T.all fun (x,t) => (U.find? x).any (·.sub t)

theorem Fits.below (h : Fits n U V) (w : below T U) : Fits n T V := by
  intro x t ht
  have m := List.all_eq_true.mp w _ (Env.mem_of_find? ht)
  simp only [Option.any_eq_true] at m
  obtain ⟨u, hu, sub⟩ := m
  obtain ⟨v, hv, ok⟩ := h x u hu
  exact ⟨v, hv, Shape.sub_valid sub ok⟩

/-! ## Rules -/

/-- The bound of every activation stays in the range of `withdraw_gas`. -/
abbrev limit : Nat := 2 ^ 128

/-- Typed operands meet the precondition, and every permitted outcome is typed. This
is `RRule` for shapes. A rule may leave out a branch only if no outcome takes it. -/
structure SRule (sem : ExecSem) where
  /-- Operand shapes. -/
  inputs : List Shape
  /-- Result shapes on each branch. -/
  outputs : List (List Shape)
  /-- For every bound, every operand vector and every context. -/
  valid : ∀ n, n < limit → ∀ vs H, All n inputs vs → (sem H).pre vs ∧
    ∀ b ys, (sem H).rel b vs ys → ∃ ts, outputs[b]? = some ts ∧ All n ts ys

/-- A local condition on a particular instruction, its actual inputs and the
execution context. No return or well-typed invocation is assumed. -/
abbrev Condition := ExecSem → List Value → RunContext → Prop

/-- The condition must hold at every invocation reached by any finite
execution prefix, including inside a callee and after any of its returns. -/
def OnPrefixes (K : Condition) (P : Nat → Option PStmt) (H : RunContext)
    (i : Nat) (V : Env Value) : Prop :=
  ∀ ⦃j W sem args brs vals⦄, Prefix P H i V j W → P j = some (.invoke sem args brs) →
    W.get args = some vals → K sem vals H

theorem OnPrefixes.after {P : Nat → Option PStmt} {H : RunContext} {K : Condition}
    {i j : Nat} {V W : Env Value} (h : OnPrefixes K P H i V) (path : Prefix P H i V j W) :
    OnPrefixes K P H j W :=
  fun _ _ _ _ _ _ rest => h (path.trans rest)

theorem OnPrefixes.unconditional {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} :
    OnPrefixes (fun _ _ _ => True) P H i V :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-- A rule can require a condition at its own invocation. It never
changes the precondition or the outcomes of the instruction. -/
structure RuleUnder (K : Condition) (sem : ExecSem) where
  /-- Operand shapes. -/
  inputs : List Shape
  /-- Result shapes on each branch. -/
  outputs : List (List Shape)
  /-- Every permitted outcome in every context meeting the stated condition. -/
  valid : ∀ n, n < limit → ∀ vs H, K sem vs H → All n inputs vs → (sem H).pre vs ∧
    ∀ b ys, (sem H).rel b vs ys → ∃ ts, outputs[b]? = some ts ∧ All n ts ys

/-- Unconditional rules require no context evidence. -/
def SRule.under {sem : ExecSem} (r : SRule sem) (K : Condition) : RuleUnder K sem :=
  ⟨r.inputs, r.outputs, fun n hn vs H _ => r.valid n hn vs H⟩

/-- One declared function. -/
structure Fun where
  /-- Entry statement. -/
  entry : Nat
  /-- Parameter variables. -/
  params : List Nat
  /-- Parameter shapes. A gas parameter carries the gas that callers prepay. -/
  ins : List Shape
  /-- Result shapes. -/
  outs : List Shape
  deriving DecidableEq

/-- One argument of a call that keeps `d` units of gas in the caller. -/
def passes (d : Nat) : Shape → Shape → Bool
  | .gas a, .gas c => decide (c + d ≤ a)
  | s, t => t.closed && s.sub t

/-- All arguments of a call. -/
def passed (d : Nat) : List Shape → List Shape → Bool
  | [], [] => true
  | s :: ss, t :: ts => passes d s t && passed d ss ts
  | _, _ => false

/-- Gas is kept only when a counter is passed that contains it. -/
def keeps (d : Nat) (ss : List Shape) : Bool :=
  d == 0 || ss.any fun | .gas a => decide (d ≤ a) | _ => false

/-- The shape of a result in the caller. -/
def lift (d : Nat) : Shape → Shape
  | .gas a => .gas (a + d)
  | s => if s.closed then s else .none

/-- Every result is a counter or independent of the bound. -/
def liftable : Shape → Bool
  | .gas _ => true
  | s => s.closed

theorem passes_valid {d : Nat} {s t : Shape} {v : Value} (h : passes d s t) (hv : s.Valid n v) :
    t.Valid (n-d) v := by
  unfold passes at h
  split at h
  · obtain ⟨g, e, le⟩ := hv
    have := of_decide_eq_true h
    exact ⟨g, e, by omega⟩
  · simp only [Bool.and_eq_true] at h
    exact Shape.closed_valid h.1 (Shape.sub_valid h.2 hv)

theorem passed_valid {d : Nat} : ∀ {ss ts : List Shape} {vs : List Value}, passed d ss ts →
    All n ss vs → All (n-d) ts vs
  | [], [], _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, _, h, .cons hv rest => by
    simp only [passed, Bool.and_eq_true] at h
    exact .cons (passes_valid h.1 hv) (passed_valid h.2 rest)

theorem keeps_le {d : Nat} (h : keeps d ss) (hv : All n ss vs) : d ≤ n := by
  simp only [keeps, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.zero_le _
  · induction hv with
    | nil => simp at h
    | cons hv _ ih =>
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        · obtain ⟨g, _, le⟩ := hv
          have := of_decide_eq_true h
          omega
        · cases h
      · exact ih h

theorem lift_valid {d : Nat} (le : d ≤ n) (ok : ss.all liftable) (h : All (n-d) ss vs) :
    All n (ss.map (lift d)) vs := by
  induction h with
  | nil => exact .nil
  | @cons s _ _ _ hv _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    refine .cons ?_ (ih ok.2)
    cases s with
    | gas a =>
      obtain ⟨g, e, h⟩ := hv
      exact ⟨g, e, by omega⟩
    | _ =>
      have c := ok.1
      simp only [liftable] at c
      simp only [lift, c, ite_true]
      exact Shape.closed_valid c hv

/-! ## The table -/

/-- The function and the static types of each reachable statement. -/
abbrev Table := Nat → Option (Fun × Env Shape)

/-- The table has types for this statement that the given environment meets. -/
def Next (tab : Table) (i : Nat) (f : Fun) (T : Env Shape) : Prop :=
  ∃ U, tab i = some (f,U) ∧ below U T

/-- One statement of `f` agrees with the table. -/
inductive Local (P : Nat → Option PStmt) (tab : Table) (i : Nat) (f : Fun) (T : Env Shape)
    (K : Condition := fun _ _ _ => True) : Prop
  /-- The returned values have the declared shapes. -/
  | ret {args : List Nat} {ss : List Shape} : P i = some (.ret args) → T.get args = some ss →
      subs ss f.outs → Local P tab i f T K
  /-- The operands meet a rule, and each of its branches agrees with the table. -/
  | invoke {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} {ss : List Shape}
      (r : RuleUnder K sem) : P i = some (.invoke sem args brs) → T.get args = some ss → subs ss r.inputs →
      (∀ (b : Nat) ts, r.outputs[b]? = some ts → ∀ t xs, brs[b]? = some (t,xs) →
        Next tab t f ((T.drop args).setAll xs ts)) → Local P tab i f T K
  /-- The callee is entered with its declared shapes, and its results are used with theirs. -/
  | call {g : Fun} {args xs : List Nat} {ss : List Shape} (d : Nat) :
      P i = some (.call g.entry g.params args xs) → T.get args = some ss → passed d ss g.ins →
      keeps d ss → g.outs.all liftable → Next tab g.entry g (Env.ofList g.params g.ins) →
      Next tab (i+1) f ((T.drop args).setAll xs (g.outs.map (lift d))) → Local P tab i f T K

/-- Every statement in the table agrees with it. -/
def Consistent (P : Nat → Option PStmt) (tab : Table)
    (K : Condition := fun _ _ _ => True) : Prop :=
  ∀ i f T, tab i = some (f,T) → Local P tab i f T K

variable {K : Condition} {P : Nat → Option PStmt} {H : RunContext} {tab : Table} {i : Nat} {f : Fun}

/-- An invocation is admissible, and the table covers the target of each branch it takes. -/
theorem Consistent.invoked {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} {vals : List Value}
    (ok : Consistent P tab K) (law : OnPrefixes K P H i V) (hp : P i = some (.invoke sem args brs))
    (hv : V.get args = some vals) {n : Nat} {T : Env Shape} (small : n < limit) (at' : tab i = some (f,T))
    (fits : Fits n T V) : (sem H).pre vals ∧ ∀ {b outs t xs}, (sem H).rel b vals outs → brs[b]? = some (t,xs) →
      ∃ U, tab t = some (f,U) ∧ Fits n U ((V.drop args).setAll xs outs) := by
  cases ok _ _ _ at' with
  | invoke r hp' ht sub next =>
    cases Option.some.inj (hp.symm.trans hp')
    obtain ⟨pre, all⟩ := r.valid n small _ _ (law .here hp hv) (subs_valid sub (fits.get ht hv))
    refine ⟨pre, fun rel br => ?_⟩
    obtain ⟨ts, hb, typed⟩ := all _ _ rel
    obtain ⟨U, there, w⟩ := next _ _ hb _ _ br
    exact ⟨U, there, ((fits.drop _).setAll _ typed).below w⟩
  | ret hp' | call _ hp' => cases Option.some.inj (hp.symm.trans hp')

/-- The table covers the callee of a call, and what follows a return with the declared shapes. -/
theorem Consistent.called {entry : Nat} {ps args xs : List Nat} {vals : List Value}
    (ok : Consistent P tab K) (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some vals)
    {n : Nat} {T : Env Shape} (small : n < limit) (at' : tab i = some (f,T)) (fits : Fits n T V) :
    ∃ m g U, m < limit ∧ tab entry = some (g,U) ∧ Fits m U (Env.ofList ps vals) ∧ ∀ {rets}, All m g.outs rets →
      ∃ W, tab (i+1) = some (f,W) ∧ Fits n W ((V.drop args).setAll xs rets) := by
  cases ok _ _ _ at' with
  | call d hp' ht pass keep lifts enter next =>
    cases Option.some.inj (hp.symm.trans hp')
    have typed := fits.get ht hv
    obtain ⟨U, there, w⟩ := enter
    obtain ⟨W, after, w'⟩ := next
    exact ⟨n - d, _, U, by omega, there, (env (passed_valid pass typed) _).below w, fun outs =>
      ⟨W, after, ((fits.drop _).setAll _ (lift_valid (keeps_le keep typed) lifts outs)).below w'⟩⟩
  | ret hp' | invoke _ hp' => cases Option.some.inj (hp.symm.trans hp')

/-- Every return of a checked program has the declared shapes. -/
theorem Consistent.returns (ok : Consistent P tab K) (law : OnPrefixes K P H i V) (r : Returns P H i V vs) :
    ∀ {n f T}, n < limit → tab i = some (f,T) → Fits n T V → All n f.outs vs := by
  induction r with
  | ret hp hv =>
    intro n f T _ at' fits
    cases ok _ _ _ at' with
    | ret hp' ht sub =>
      cases Option.some.inj (hp.symm.trans hp')
      exact subs_valid sub (fits.get ht hv)
    | invoke _ hp' | call _ hp' => cases Option.some.inj (hp.symm.trans hp')
  | invoke hp hv pre rel br len _ ih =>
    intro n f T small at' fits
    obtain ⟨_, there, fits⟩ := (ok.invoked law hp hv small at' fits).2 rel br
    exact ih (law.after (.step hp hv pre rel br len)) small there fits
  | call hp hv returned len _ callee resume =>
    intro n f T small at' fits
    obtain ⟨_, _, _, small', there, enters, next⟩ := ok.called hp hv small at' fits
    obtain ⟨_, after, fits⟩ := next (callee (law.after (.callIn hp hv .here)) small' there enters)
    exact resume (law.after (.callRet hp hv returned len .here)) small after fits

/-- No execution of a checked program reaches an ill-typed invocation. -/
theorem Consistent.safe (ok : Consistent P tab K) (law : OnPrefixes K P H i V) (bad : IllTyped P H i V) :
    ∀ {n f T}, n < limit → tab i = some (f,T) → ¬ Fits n T V := by
  induction bad with
  | here hp hv no => exact fun small at' fits => no (ok.invoked law hp hv small at' fits).1
  | invoke hp hv pre rel br len _ ih =>
    intro n f T small at' fits
    obtain ⟨_, there, fits⟩ := (ok.invoked law hp hv small at' fits).2 rel br
    exact ih (law.after (.step hp hv pre rel br len)) small there fits
  | callIn hp hv _ ih =>
    intro n f T small at' fits
    obtain ⟨_, _, _, small', there, enters, _⟩ := ok.called hp hv small at' fits
    exact ih (law.after (.callIn hp hv .here)) small' there enters
  | callRet hp hv ret len _ ih =>
    intro n f T small at' fits
    obtain ⟨_, _, _, small', there, enters, next⟩ := ok.called hp hv small at' fits
    obtain ⟨_, after, fits⟩ := next (ok.returns (law.after (.callIn hp hv .here)) ret small' there enters)
    exact ih (law.after (.callRet hp hv ret len .here)) small after fits

/-- The relational contract of a function, on every argument vector that meets its
shapes under some bound. -/
theorem Consistent.sound (ok : Consistent P tab) (small : n < limit)
    (enter : Next tab f.entry f (Env.ofList f.params f.ins)) (typed : All n f.ins vs) :
    SafeTypedReturns P f.entry (Env.ofList f.params vs) (All n f.outs) := by
  obtain ⟨U, there, w⟩ := enter
  have fits := (env typed f.params).below w
  exact fun H => ⟨fun bad => ok.safe .unconditional bad small there fits,
    fun _ r => ok.returns .unconditional r small there fits⟩

end HairyCairoSpec.Refine.TypedFlow.Safe
