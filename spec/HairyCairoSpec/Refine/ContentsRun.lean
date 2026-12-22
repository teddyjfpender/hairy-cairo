import HairyCairoSpec.Refine.Contents
import HairyCairoSpec.Refine.Recorded

/-! # One rule per operation, one induction for all programs

The address-free program (`AStmt`) has the control flow of a Sierra program and
works on typed values (`TVal`), which hold no address. `Eval` is its big-step
meaning.

`Rule S sem f` relates one Sierra operation to its address-free step `f`: in
**every** admitted memory, inputs that read as the values `as` are well typed for
the operation, and whatever outcome its relation allows is the branch and the
values that `f` gives. A rule is proved once, in `Refine/ContentsRules.lean`, and
never for a program.

`simulate` puts the rules together by one induction over the address-free
evaluation. Loops, recursion, calls and any number of allocations are included.
There is no allocator, no freshness and no map between addresses in it.
`selects_of_matches` states the result for a function, in the form `Selects`.

`Selects` says nothing about whether a run exists. It is the Sierra side of the
sound half of the exact-contents contract, and nothing more.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra

/-! ## Memories and typed values -/

/-- What is fixed for a whole run besides its memory. -/
structure Frame where
  /-- The declared types. -/
  decls : Decls
  /-- The most cells an array or a builtin segment may have. -/
  cap : Nat
  /-- The premises on memory beyond `Admits.total` and `Admits.field`, such as builtin contracts. -/
  hold : RunContext → Prop

/-- How a frame reads one memory. `start` locates the builtin pointers of the call. -/
def Frame.view (S : Frame) (start : Nat → Option Felt) (H : RunContext) : View := ⟨S.decls, S.cap, start, H.heap⟩

/-- **The premises on memory.** They hold for every prover, honest or not. An
allocation contract must never be put into `hold`. -/
structure Frame.Admits (S : Frame) (H : RunContext) : Prop where
  /-- Every address has a value. -/
  total : ∀ a, (H.heap a).isSome
  /-- Addresses are field elements. -/
  field : FieldMemory H.heap
  /-- The printed premises. -/
  hold : S.hold H

/-- A value with its declared type. -/
abbrev TVal := Nat × AVal

/-- Pair values with their types. -/
def typed (ts : List Nat) (vs : List AVal) : List TVal := ts.zip vs

/-- The groups of cells `gs` read as the typed values `as`. -/
def Carries (W : View) (as : List TVal) (gs : List Value) : Prop := Shown W (as.map Prod.snd) (as.map Prod.fst) gs

variable {S : Frame} {W : View} {a : TVal} {as bs : List TVal} {g : Value} {gs hs : List Value}

@[simp] theorem Carries.nil : Carries W [] [] := Shown.nil

@[simp] theorem Carries.cons_iff : Carries W (a :: as) (g :: gs) ↔ Reads W a.2 a.1 g ∧ Carries W as gs := Shown.cons_iff

theorem Carries.nil_left (h : Carries W [] gs) : gs = [] := by
  simp only [Carries, List.map_nil, Shown, true_and] at h
  exact h

theorem Carries.cons_left (h : Carries W (a :: as) gs) : ∃ g rest, gs = g :: rest ∧ Reads W a.2 a.1 g ∧ Carries W as rest := by
  cases gs with
  | nil => simp [Carries, Shown] at h
  | cons g rest => exact ⟨g, rest, rfl, Carries.cons_iff.mp h⟩

theorem Carries.length : ∀ {as : List TVal} {gs : List Value}, Carries W as gs → gs.length = as.length
  | [], _, h => by rw [h.nil_left]; rfl
  | _ :: _, _, h => by
    obtain ⟨_, _, rfl, _, rest⟩ := h.cons_left
    simp [rest.length]

/-- Values of the right number, paired with their types, are what `Shown` speaks of. -/
theorem carries_typed {ts : List Nat} {vs : List AVal} (len : vs.length = ts.length) :
    Carries W (typed ts vs) gs ↔ Shown W vs ts gs := by
  unfold Carries typed
  rw [List.map_snd_zip (Nat.le_of_eq len), List.map_fst_zip (Nat.le_of_eq len.symm)]

/-! ## A larger memory shows the same values -/

/-- Every cell of `H` is in `K`. -/
def Within (H K : Heap) : Prop := ∀ a x, H a = some x → K a = some x

theorem Within.read {H K : Heap} (le : Within H K) {p : Felt} {n : Nat} {v : Value} (h : H.read p n = some v) :
    K.read p n = some v := by
  unfold Heap.read at h ⊢
  revert v
  induction List.range n with
  | nil => exact fun h => h
  | cons i is ih =>
    intro v h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    exact ⟨x, le _ _ hx, xs, ih hxs, rfl⟩

theorem Within.elems {H K : Heap} (le : Within H K) {n : Nat} : ∀ {xs : List Value} {a : Felt},
    WriteOnce.Elems H n a xs → WriteOnce.Elems K n a xs
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨le.read h.1, le.elems h.2⟩

mutual
/-- What a caller placed in memory before a run still reads the same after it. -/
theorem Reads.within {H K : Heap} {D : Decls} {cap : Nat} {start : Nat → Option Felt} (le : Within H K) :
    ∀ {v : AVal} {t : Nat} {c : Value}, Reads ⟨D, cap, start, H⟩ v t c → Reads ⟨D, cap, start, K⟩ v t c
  | .num _, _, _, h => by simpa only [Reads] using h
  | .used _, _, _, h => by simpa only [Reads] using h
  | .struct _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, ts, gs, n, len, z, e, all⟩ := h
    exact ⟨nz, ts, gs, n, len, z, e, Shown.within le all⟩
  | .variant _ _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, ts, few, u, g, n, len, z, at_, e, one⟩ := h
    exact ⟨nz, ts, few, u, g, n, len, z, at_, e, Reads.within le one⟩
  | .box _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, g, n, len, z, e, cells, one⟩ := h
    exact ⟨nz, u, a, g, n, len, z, e, le.read cells, Reads.within le one⟩
  | .arr _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, b, gs, n, len, z, e, pos, cells, small, all⟩ := h
    exact ⟨nz, u, a, b, gs, n, len, z, e, pos, ⟨le.elems cells.1, cells.2⟩, small, Shown.within le all⟩
  | .words _, _, _, h => by simpa only [Reads] using h
  | .null, _, _, h => by simpa only [Reads] using h
  | .junk, _, _, h => by simpa only [Reads] using h
  | .full _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, g, n, len, z, e, ne, cells, one⟩ := h
    exact ⟨nz, u, a, g, n, len, z, e, ne, le.read cells, Reads.within le one⟩
/-- The same for several values. -/
theorem Shown.within {H K : Heap} {D : Decls} {cap : Nat} {start : Nat → Option Felt} (le : Within H K) :
    ∀ {vs : List AVal} {ts : List Nat} {gs : List Value}, Shown ⟨D, cap, start, H⟩ vs ts gs →
      Shown ⟨D, cap, start, K⟩ vs ts gs
  | [], _, _, h => by simpa only [Shown] using h
  | _ :: _, _, _, h => by
    simp only [Shown] at h ⊢
    obtain ⟨t, ts, g, gs, e, e', one, rest⟩ := h
    exact ⟨t, ts, g, gs, e, e', Reads.within le one, Shown.within le rest⟩
end

/-! ## Address-free programs -/

/-- The step of an operation: a branch and its results. `none` means that the
address-free program is undefined there, for example past `cap`. -/
abbrev Step := List TVal → Option (Nat × List TVal)

/-- A statement over values without addresses. -/
inductive AStmt where
  /-- An operation, with the branches of the Sierra statement. -/
  | invoke (f : Step) (args : List Nat) (branches : List (Nat × List Nat))
  /-- `return(args)`. -/
  | ret (args : List Nat)
  /-- A call of the function at `entry`. -/
  | call (entry : Nat) (params args xs : List Nat)

/-- Evaluation of an address-free program. It mentions no memory. -/
inductive Eval (Q : Nat → Option AStmt) : Nat → Env TVal → List TVal → Prop where
  /-- `return(args)`. -/
  | ret {i V args vs} : Q i = some (.ret args) → V.get args = some vs → Eval Q i V vs
  /-- An operation, then the rest. -/
  | invoke {i V f args brs b vals outs t xs vs} : Q i = some (.invoke f args brs) → V.get args = some vals →
      f vals = some (b, outs) → brs[b]? = some (t, xs) → outs.length = xs.length →
      Eval Q t ((V.drop args).setAll xs outs) vs → Eval Q i V vs
  /-- A call, then the rest. -/
  | call {i V entry ps args xs vals rets vs} : Q i = some (.call entry ps args xs) → V.get args = some vals →
      Eval Q entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Eval Q (i + 1) ((V.drop args).setAll xs rets) vs → Eval Q i V vs

/-- An address-free program has one result. -/
theorem Eval.unique {Q : Nat → Option AStmt} {i : Nat} {V : Env TVal} (h : Eval Q i V as) :
    ∀ {bs}, Eval Q i V bs → as = bs := by
  induction h with
  | ret q g =>
    intro bs h
    cases h with
    | ret q' g' => cases q.symm.trans q'; exact Option.some.inj (g.symm.trans g')
    | invoke q' => cases q.symm.trans q'
    | call q' => cases q.symm.trans q'
  | invoke q g f b _ _ ih =>
    intro bs h
    cases h with
    | ret q' => cases q.symm.trans q'
    | invoke q' g' f' b' _ rest =>
      cases q.symm.trans q'; cases g.symm.trans g'; cases f.symm.trans f'; cases b.symm.trans b'
      exact ih rest
    | call q' => cases q.symm.trans q'
  | call q g _ _ _ ihc ihr =>
    intro bs h
    cases h with
    | ret q' => cases q.symm.trans q'
    | invoke q' => cases q.symm.trans q'
    | call q' g' c _ rest =>
      cases q.symm.trans q'; cases g.symm.trans g'; cases ihc c
      exact ihr rest

/-! ## Rules -/

/-- **The rule of one operation.** In every admitted memory, inputs that read as
`as` meet the precondition, and every outcome the relation allows takes the
branch of `f` and reads as its results. -/
def Rule (S : Frame) (sem : ExecSem) (f : Step) : Prop :=
  ∀ H start, S.Admits H → ∀ vals as, Carries (S.view start H) as vals → ∀ b bs, f as = some (b, bs) →
    (sem H).pre vals ∧ ∀ b' outs, (sem H).rel b' vals outs → b' = b ∧ Carries (S.view start H) bs outs

/-- A Sierra statement and its address-free counterpart. -/
inductive Match (S : Frame) : PStmt → AStmt → Prop where
  /-- An operation that has a rule. -/
  | invoke {sem f args brs} : Rule S sem f → Match S (.invoke sem args brs) (.invoke f args brs)
  /-- Returns are the same. -/
  | ret {args} : Match S (.ret args) (.ret args)
  /-- Calls are the same. -/
  | call {entry ps args xs} : Match S (.call entry ps args xs) (.call entry ps args xs)

/-- Every statement of the address-free program has its Sierra statement. -/
def Matches (S : Frame) (P : Nat → Option PStmt) (Q : Nat → Option AStmt) : Prop :=
  ∀ i st, Q i = some st → ∃ ps, P i = some ps ∧ Match S ps st

/-- Environments agree by contents. -/
def Alike (W : View) (V : Env Value) (E : Env TVal) : Prop :=
  ∀ x a, E.find? x = some a → ∃ v, V.find? x = some v ∧ Reads W a.2 a.1 v

variable {V : Env Value} {E : Env TVal}

theorem Alike.nil : Alike W [] [] := fun _ _ e => by cases e

theorem Alike.get (h : Alike W V E) : ∀ {xs : List Nat} {as : List TVal}, E.get xs = some as →
    ∃ vs, V.get xs = some vs ∧ Carries W as vs
  | [], _, e => by cases e; exact ⟨[], rfl, .nil⟩
  | x :: xs, as, e => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨a, ha, bs, hb, rfl⟩ := e
    obtain ⟨v, hv, r⟩ := h x a ha
    obtain ⟨vs, hvs, rs⟩ := Alike.get h (xs := xs) hb
    refine ⟨v :: vs, ?_, Carries.cons_iff.mpr ⟨r, rs⟩⟩
    simp only [Env.get] at hvs ⊢
    simp [hv, hvs]

theorem Alike.drop (h : Alike W V E) (xs : List Nat) : Alike W (V.drop xs) (E.drop xs) := by
  intro x a
  rw [Env.find?_drop, Env.find?_drop]
  split
  · intro e; cases e
  · exact h x a

theorem Alike.setAll : ∀ {xs : List Nat} {V : Env Value} {E : Env TVal} {as : List TVal} {vs : List Value},
    Alike W V E → Carries W as vs → Alike W (V.setAll xs vs) (E.setAll xs as)
  | [], _, _, _, _, h, _ => h
  | _ :: _, _, _, [], _, h, r => by rw [r.nil_left]; exact h
  | x :: xs, V, E, a :: as, _, h, r => by
    obtain ⟨g, rest, rfl, one, more⟩ := r.cons_left
    refine Alike.setAll (xs := xs) (V := V.set x g) (E := E.set x a) (fun y b => ?_) more
    rw [Env.find?_set, Env.find?_set]
    split
    · intro e; cases e; exact ⟨_, rfl, one⟩
    · exact h y b

/-- **Main theorem.** If the address-free program evaluates, then in every admitted
memory no step is ill typed, and every return reads as its result. -/
theorem simulate {P : Nat → Option PStmt} {Q : Nat → Option AStmt} (m : Matches S P Q) {H : RunContext}
    {start : Nat → Option Felt} (ok : S.Admits H) {i : Nat} {E : Env TVal} {rs : List TVal} (e : Eval Q i E rs) :
    ∀ {V : Env Value}, Alike (S.view start H) V E →
      ¬IllTyped P H i V ∧ ∀ vs, Returns P H i V vs → Carries (S.view start H) rs vs := by
  induction e with
  | ret q g =>
    intro V h
    obtain ⟨_, hp, st⟩ := m _ _ q
    cases st
    obtain ⟨vs, hv, r⟩ := h.get g
    constructor
    · intro bad
      cases bad with
      | here a => cases hp.symm.trans a
      | invoke a => cases hp.symm.trans a
      | callIn a => cases hp.symm.trans a
      | callRet a => cases hp.symm.trans a
    · intro ws run
      cases run with
      | ret a b => cases hp.symm.trans a; cases hv.symm.trans b; exact r
      | invoke a => cases hp.symm.trans a
      | call a => cases hp.symm.trans a
  | invoke q g fx br _ _ ih =>
    intro V h
    obtain ⟨_, hp, st⟩ := m _ _ q
    cases st with | invoke rule =>
    obtain ⟨vals, hv, r⟩ := h.get g
    obtain ⟨pre, post⟩ := rule H start ok _ _ r _ _ fx
    constructor
    · intro bad
      cases bad with
      | here a b no => cases hp.symm.trans a; cases hv.symm.trans b; exact no pre
      | invoke a b _ rel br' _ rest =>
        cases hp.symm.trans a; cases hv.symm.trans b
        obtain ⟨rfl, rs⟩ := post _ _ rel
        cases br.symm.trans br'
        exact (ih ((h.drop _).setAll rs)).1 rest
      | callIn a => cases hp.symm.trans a
      | callRet a => cases hp.symm.trans a
    · intro ws run
      cases run with
      | ret a => cases hp.symm.trans a
      | invoke a b _ rel br' _ rest =>
        cases hp.symm.trans a; cases hv.symm.trans b
        obtain ⟨rfl, rs⟩ := post _ _ rel
        cases br.symm.trans br'
        exact (ih ((h.drop _).setAll rs)).2 _ rest
      | call a => cases hp.symm.trans a
  | call q g _ _ _ ihc ihr =>
    intro V h
    obtain ⟨_, hp, st⟩ := m _ _ q
    cases st
    obtain ⟨vals, hv, r⟩ := h.get g
    have callee := ihc (Alike.nil.setAll r)
    constructor
    · intro bad
      cases bad with
      | here a => cases hp.symm.trans a
      | invoke a => cases hp.symm.trans a
      | callIn a b c => cases hp.symm.trans a; cases hv.symm.trans b; exact callee.1 c
      | callRet a b c _ d =>
        cases hp.symm.trans a; cases hv.symm.trans b
        exact (ihr ((h.drop _).setAll (callee.2 _ c))).1 d
    · intro ws run
      cases run with
      | ret a => cases hp.symm.trans a
      | invoke a => cases hp.symm.trans a
      | call a b c _ d =>
        cases hp.symm.trans a; cases hv.symm.trans b
        exact (ihr ((h.drop _).setAll (callee.2 _ c))).2 _ d

/-! ## The sound half of a function, at the Sierra level -/

/-- A declared function, as the contract sees it. -/
structure Face where
  /-- The entry statement. -/
  entry : Nat
  /-- The parameter variables. -/
  params : List Nat
  /-- The declared argument types. -/
  ins : List Nat
  /-- The declared result types. -/
  outs : List Nat

/-- **What a function selects.** Take any input `xs` in the domain, any admitted
memory, and any cells that read there as `xs`. Then nothing is ill typed, and
whatever the function returns reads as `spec xs`. It does not say that the
function returns. `hold` and `start` may depend on the argument cells. -/
def Selects (D : Decls) (cap : Nat) (hold : List Value → RunContext → Prop) (start : List Value → Nat → Option Felt)
    (P : Nat → Option PStmt) (F : Face) (dom : List AVal → Prop) (spec : List AVal → List AVal) : Prop :=
  ∀ xs, dom xs → ∀ H args, Frame.Admits ⟨D, cap, hold args⟩ H → Shown ⟨D, cap, start args, H.heap⟩ xs F.ins args →
    ¬IllTyped P H F.entry (Env.ofList F.params args) ∧
    ∀ ys, Returns P H F.entry (Env.ofList F.params args) ys → Shown ⟨D, cap, start args, H.heap⟩ (spec xs) F.outs ys

variable {D : Decls} {cap : Nat} {hold : List Value → RunContext → Prop} {start : List Value → Nat → Option Felt}
  {P : Nat → Option PStmt} {F : Face} {dom : List AVal → Prop} {spec spec' : List AVal → List AVal}

/-- **Rules give the sound half**, for every input on which the address-free
program evaluates to `spec`. -/
theorem selects_of_matches {Q : Nat → Option AStmt} (m : ∀ args, Matches ⟨D, cap, hold args⟩ P Q)
    (ev : ∀ xs, dom xs → (spec xs).length = F.outs.length ∧
      Eval Q F.entry (Env.ofList F.params (typed F.ins xs)) (typed F.outs (spec xs))) :
    Selects D cap hold start P F dom spec := by
  intro xs d H args ok shown
  obtain ⟨len, e⟩ := ev xs d
  have r := (carries_typed shown.lengths.1).mpr shown
  obtain ⟨safe, rets⟩ := simulate (m args) (start := start args) ok e (Alike.nil.setAll r)
  exact ⟨safe, fun ys run => (carries_typed len).mp (rets ys run)⟩

/-- Selection carries over to a program with fewer executions. -/
theorem Selects.mono {P' : Nat → Option PStmt} (h : Selects D cap hold start P F dom spec)
    (rets : ∀ H V vs, Returns P' H F.entry V vs → Returns P H F.entry V vs)
    (bad : ∀ H V, IllTyped P' H F.entry V → IllTyped P H F.entry V) : Selects D cap hold start P' F dom spec :=
  fun xs d H args ok shown =>
    ⟨fun b => (h xs d H args ok shown).1 (bad _ _ b), fun ys run => (h xs d H args ok shown).2 ys (rets _ _ _ run)⟩

/-- **One return in one admitted memory fixes the specification.** So a wrong
result is refused as soon as the function can return at all. -/
theorem Selects.agree (field : cap < PRIME) (h : Selects D cap hold start P F dom spec)
    (h' : Selects D cap hold start P F dom spec') {xs : List AVal} (d : dom xs) {H : RunContext} {args ys : List Value}
    (ok : Frame.Admits ⟨D, cap, hold args⟩ H) (shown : Shown ⟨D, cap, start args, H.heap⟩ xs F.ins args)
    (run : Returns P H F.entry (Env.ofList F.params args) ys) : spec xs = spec' xs :=
  Shown.unique (W := ⟨D, cap, start args, H.heap⟩) field ((h xs d H args ok shown).2 ys run)
    ((h' xs d H args ok shown).2 ys run)

end HairyCairoSpec.Refine.Contents
