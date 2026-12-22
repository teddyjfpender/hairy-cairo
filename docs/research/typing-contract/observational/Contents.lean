import HairyCairoSpec.Refine.Recorded
import HairyCairoSpec.Refine.ArrayFlow
import HairyCairoSpec.Sierra.Libfuncs.Felt252
/-! # The observational contract: definitions, libfunc rules, one induction.
Uses the project's own `Heap`, `Holds`, `Returns`, `IllTyped`, `recordSem`. -/
namespace Obs
open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.WriteOnce
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Types, as far as a reader needs them. No constructor carries an address. -/
inductive Ty where
  | felt | pair (a b : Ty) | box (t : Ty) | arr (t : Ty) | sum (a b : Ty)
  deriving DecidableEq

@[reducible] def Ty.den : Ty → Type
  | .felt => Felt | .pair a b => a.den × b.den | .box t => t.den | .arr t => List t.den
  | .sum a b => a.den ⊕ b.den

def Ty.size : Ty → Nat
  | .felt => 1 | .pair a b => a.size + b.size | .box _ => 1 | .arr _ => 2
  | .sum a b => 1 + max a.size b.size

theorem Ty.pos : ∀ t : Ty, 0 < t.size
  | .felt | .box _ | .arr _ => by simp [Ty.size]
  | .pair a b => by have := a.pos; simp only [Ty.size]; omega
  | .sum _ _ => by simp only [Ty.size]; omega

/-- **The reader.** Total and executable. It follows pointers in the final memory. Anything it cannot
read is `none`, which a platform reports as malformed. `cap` bounds the cells of one array. -/
def read (cap : Nat) (H : Heap) : (t : Ty) → Sierra.Value → Option t.den
  | .felt, c => match c with | [x] => some x | _ => none
  | .pair a b, c => (read cap H a (c.take a.size)).bind fun x =>
      (read cap H b (c.drop a.size)).map fun y => (x, y)
  | .box t, c => match c with | [p] => (H.read p t.size).bind (read cap H t) | _ => none
  | .arr t, c => match c with
    | [s, e] => if (e - s).val % t.size = 0 ∧ (e - s).val ≤ cap then
        (List.range ((e - s).val / t.size)).mapM fun i =>
          (H.read (s + Felt.ofNat' (i * t.size)) t.size).bind (read cap H t)
        else none
    | _ => none
  | .sum a b, c => match c with
    | sel :: rest =>
      if sel = 0 then
        if rest.take (max a.size b.size - a.size) = List.replicate (max a.size b.size - a.size) 0
        then (read cap H a (rest.drop (max a.size b.size - a.size))).map .inl else none
      else if sel = 1 then
        if rest.take (max a.size b.size - b.size) = List.replicate (max a.size b.size - b.size) 0
        then (read cap H b (rest.drop (max a.size b.size - b.size))).map .inr else none
      else none
    | _ => none

/-- No pointer inside, so memory plays no part. -/
def Ty.plain : Ty → Bool
  | .felt => true | .pair a b | .sum a b => a.plain && b.plain | _ => false

theorem read_plain {cap : Nat} {H K : Heap} : ∀ {t : Ty} {c : Sierra.Value}, t.plain = true →
    read cap H t c = read cap K t c
  | .felt, _, _ => rfl
  | .pair a b, _, h => by
    simp only [Ty.plain, Bool.and_eq_true] at h
    simp only [read, read_plain (H := H) (K := K) h.1, read_plain (H := H) (K := K) h.2]
  | .sum a b, c, h => by
    simp only [Ty.plain, Bool.and_eq_true] at h
    cases c with
    | nil => rfl
    | cons s r => simp only [read, read_plain (H := H) (K := K) h.1, read_plain (H := H) (K := K) h.2]

/-! ## Reading arrays: what the project already proved is enough -/

theorem mapM_range {α : Type} {f : Nat → Option α} : ∀ {xs : List α},
    (∀ i (h : i < xs.length), f i = some xs[i]) → (List.range xs.length).mapM f = some xs := by
  intro xs
  induction xs generalizing f with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, h 0 (by simp),
      show (f ∘ Nat.succ) = fun i => f (i + 1) from rfl,
      ih (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by simpa using hi)]
    rfl

theorem dist (a : Felt) {k : Nat} (h : k < PRIME) : (a + Felt.ofNat' k - a).val = k := by
  rw [add_sub_self, val_small h]

/-- **Bridge.** `Holds` (existing, proved without freshness) gives what the reader returns. -/
theorem read_of_holds {cap : Nat} {H : Heap} {t : Ty} {a b : Felt} {vs : List Sierra.Value} {xs : List t.den}
    (h : Holds H t.size a b vs) (len : vs.length = xs.length) (small : vs.length * t.size ≤ cap)
    (field : cap < PRIME) (each : ∀ i (h : i < vs.length) (g : i < xs.length), read cap H t vs[i] = some xs[i]) :
    read cap H (.arr t) [a, b] = some xs := by
  obtain ⟨cells, rfl⟩ := h
  have d := dist a (Nat.lt_of_le_of_lt small field)
  simp only [read, d, Nat.mul_mod_left, small, and_self, ite_true, Nat.mul_div_cancel _ t.pos]
  rw [len]
  exact mapM_range fun i hi => by
    rw [cells.get (len ▸ hi), Option.bind_some]; exact each i (len ▸ hi) hi

theorem read_new {cap : Nat} {H : Heap} {t : Ty} (p : Felt) : read cap H (.arr t) [p, p] = some [] := by
  have : (p - p).val = 0 := by have := dist p (k := 0) (by rw [PRIME_eq]; omega); rwa [add_zero'] at this
  simp [read, this]

/-- **Append, with no freshness premise.** Whatever else the cells are used for, the array now reads
as the old list and the new element. -/
theorem read_append {cap : Nat} {H : Heap} {t : Ty} {a b : Felt} {v : Sierra.Value} {xs : List t.den} {x : t.den}
    (h : read cap H (.arr t) [a, b] = some xs) (stored : H.read b t.size = some v)
    (hx : read cap H t v = some x) (small : (xs.length + 1) * t.size ≤ cap) (field : cap < PRIME) :
    read cap H (.arr t) [a, b + Felt.ofNat' t.size] = some (xs ++ [x]) := by
  simp only [read] at h
  split at h
  case isFalse => cases h
  case isTrue ok =>
    have len : xs.length = (b - a).val / t.size := by
      have : ∀ {k : Nat} {f : Nat → Option t.den} {ys}, (List.range k).mapM f = some ys → ys.length = k := by
        intro k f ys e
        have : ∀ {js : List Nat} {ys}, js.mapM f = some ys → ys.length = js.length := by
          intro js
          induction js with
          | nil => intro ys e; cases e; rfl
          | cons j js ih =>
            intro ys e
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at e
            obtain ⟨_, _, w, hw, rfl⟩ := e
            simp [ih hw]
        rw [this e, List.length_range]
      exact this h
    have whole : xs.length * t.size = (b - a).val := by
      rw [len]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ok.1)
    have eb : b = a + Felt.ofNat' (xs.length * t.size) := by
      apply Fin.ext
      have := a.isLt; have := b.isLt
      rw [whole, Felt.val_add, Felt.val_ofNat', Felt.val_sub]
      generalize a.val = x at *; generalize b.val = y at *
      simp only [PRIME_eq] at *; omega
    have d : (b + Felt.ofNat' t.size - a).val = (xs.length + 1) * t.size := by
      have : b + Felt.ofNat' t.size = a + Felt.ofNat' ((xs.length + 1) * t.size) := by
        rw [eb, Felt.add_assoc', ← ofNat'_add, Nat.succ_mul]
      rw [this]; exact dist a (Nat.lt_of_le_of_lt small field)
    simp only [read, d, Nat.mul_mod_left, small, and_self, ite_true, Nat.mul_div_cancel _ t.pos]
    rw [List.range_succ, List.mapM_append, len, h, ← len]
    simp [← eb, stored, hx]

/-! ## The contract -/

/-- Facts that hold for every prover: memory is total and indexed by field elements. Allocation
contracts must never be added here. -/
structure Enforced (H : RunContext) : Prop where
  total : ∀ a, (H.heap a).isSome
  field : FieldMemory H.heap

/-- **The observational contract of one call.** `spec` contains no address. -/
structure Observes (cap : Nat) (P : Nat → Option PStmt) (entry : Nat) (V : Env Sierra.Value) (t : Ty)
    (spec : t.den) : Prop where
  /-- No enforced memory leads to an ill-typed step. -/
  safe : ∀ H, Enforced H → ¬ IllTyped P H entry V
  /-- In every enforced memory, whatever returns reads back as `spec`. -/
  shows : ∀ H, Enforced H → ∀ vs, Returns P H entry V vs → read cap H.heap t vs.flatten = some spec

/-- The other half. Reported on its own, because an honest allocator may be used here and only here. -/
def Realizable (P : Nat → Option PStmt) (entry : Nat) (V : Env Sierra.Value) : Prop :=
  ∃ H, Enforced H ∧ ∃ vs, Returns P H entry V vs

theorem Observes.unique {cap P entry V t} {x y : t.den} (hx : Observes cap P entry V t x)
    (hy : Observes cap P entry V t y) (r : Realizable P entry V) : x = y := by
  obtain ⟨H, ok, vs, run⟩ := r
  exact Option.some.inj ((hx.shows H ok vs run).symm.trans (hy.shows H ok vs run))

/-! ## Migration of the existing contracts -/

/-- `deterministic` receipts with pointer-free results carry over with nothing new to prove. -/
theorem Observes.of_unique {cap P entry V} {t : Ty} {vs : List Sierra.Value} {spec : t.den} (plain : t.plain = true)
    (exact : ∀ H, ¬ IllTyped P H entry V ∧ ∀ ys, Returns P H entry V ys ↔ ys = vs)
    (dec : read cap (fun _ => none) t vs.flatten = some spec) : Observes cap P entry V t spec where
  safe H _ := (exact H).1
  shows H _ ys run := by rw [((exact H).2 ys).mp run, read_plain plain (K := fun _ => none)]; exact dec

/-- `typed-family` receipts need one more fact: what the free pointer points to. -/
theorem Observes.of_family {cap P P' entry V} {t : Ty} {spec : t.den} {render : Felt → List Sierra.Value}
    (exact : ∀ H, ¬ IllTyped P H entry V ∧ ∀ ys, Returns P H entry V ys ↔ ∃ x, ys = render x)
    (ill : ∀ H, IllTyped P' H entry V → IllTyped P H entry V)
    (forget : ∀ H ys, Returns P' H entry V ys → Returns P H entry V ys)
    (contents : ∀ H, Enforced H → ∀ x, Returns P' H entry V (render x) →
      read cap H.heap t (render x).flatten = some spec) : Observes cap P' entry V t spec where
  safe H _ bad := (exact H).1 (ill H bad)
  shows H ok ys run := by
    obtain ⟨x, rfl⟩ := ((exact H).2 ys).mp (forget H ys run)
    exact contents H ok x run

/-! ## One rule for each libfunc, one induction for all programs -/

/-- A value with its type. -/
abbrev AVal := (t : Ty) × t.den
def Reads (cap : Nat) (H : Heap) (v : Sierra.Value) (a : AVal) : Prop :=
  v.length = a.1.size ∧ read cap H a.1 v = some a.2

/-- Pointwise. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.length {α β R} {as : List α} {bs : List β} (h : All2 R as bs) : as.length = bs.length := by
  induction h <;> simp_all

/-- The source program: the same control flow, over values without addresses. A step is a partial
function. `none` means that the source is undefined there, for example past `cap`. -/
inductive AStmt where
  | invoke (f : List AVal → Option (Nat × List AVal)) (args : List Nat) (brs : List (Nat × List Nat))
  | ret (args : List Nat)
  | call (entry : Nat) (params args xs : List Nat)

/-- Pure big-step evaluation. -/
inductive Eval (Q : Nat → Option AStmt) : Nat → Env AVal → List AVal → Prop where
  | ret {i V args vs} : Q i = some (.ret args) → V.get args = some vs → Eval Q i V vs
  | invoke {i V f args brs b vals outs t xs vs} : Q i = some (.invoke f args brs) → V.get args = some vals →
      f vals = some (b, outs) → brs[b]? = some (t, xs) → outs.length = xs.length →
      Eval Q t ((V.drop args).setAll xs outs) vs → Eval Q i V vs
  | call {i V entry ps args xs vals rets vs} : Q i = some (.call entry ps args xs) → V.get args = some vals →
      Eval Q entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Eval Q (i + 1) ((V.drop args).setAll xs rets) vs → Eval Q i V vs

/-- **The rule of a libfunc**, proved once. In every enforced memory, inputs that read as `as` satisfy the
precondition, and every outcome the relation allows takes the branch of `f` and reads as its result. -/
def Rule (cap : Nat) (sem : ExecSem) (f : List AVal → Option (Nat × List AVal)) : Prop :=
  ∀ H, Enforced H → ∀ vals as, All2 (Reads cap H.heap) vals as → ∀ b bs, f as = some (b, bs) →
    (sem H).pre vals ∧ ∀ b' outs, (sem H).rel b' vals outs → b' = b ∧ All2 (Reads cap H.heap) outs bs

/-- A statement against its source statement. -/
inductive Match (cap : Nat) : PStmt → AStmt → Prop where
  | invoke {sem f args brs} : Rule cap sem f → Match cap (.invoke sem args brs) (.invoke f args brs)
  | ret {args} : Match cap (.ret args) (.ret args)
  | call {entry ps args xs} : Match cap (.call entry ps args xs) (.call entry ps args xs)

/-- What a program needs: a match at every statement. -/
def Matches (cap : Nat) (P : Nat → Option PStmt) (Q : Nat → Option AStmt) : Prop :=
  ∀ i st, Q i = some st → ∃ ps, P i = some ps ∧ Match cap ps st

/-- Environments agree by content. -/
def Agree (cap : Nat) (H : Heap) (V : Env Sierra.Value) (W : Env AVal) : Prop :=
  ∀ x a, W.find? x = some a → ∃ v, V.find? x = some v ∧ Reads cap H v a

variable {cap : Nat} {H : Heap} {V : Env Sierra.Value} {W : Env AVal}

theorem Agree.get (h : Agree cap H V W) : ∀ {xs : List Nat} {as : List AVal}, W.get xs = some as →
    ∃ vs, V.get xs = some vs ∧ All2 (Reads cap H) vs as
  | [], _, e => by cases e; exact ⟨[], rfl, .nil⟩
  | x :: xs, as, e => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at e
    obtain ⟨a, ha, bs, hb, rfl⟩ := e
    obtain ⟨v, hv, r⟩ := h x a ha
    obtain ⟨vs, hvs, rs⟩ := Agree.get h (xs := xs) hb
    refine ⟨v :: vs, ?_, .cons r rs⟩
    simp only [Env.get] at hvs ⊢
    simp [hv, hvs]

theorem Agree.drop (h : Agree cap H V W) (xs : List Nat) : Agree cap H (V.drop xs) (W.drop xs) := by
  intro x a
  rw [Env.find?_drop, Env.find?_drop]
  split
  · intro e; cases e
  · exact h x a

theorem Agree.setAll : ∀ {xs : List Nat} {V : Env Sierra.Value} {W : Env AVal} {vs as}, Agree cap H V W →
    All2 (Reads cap H) vs as → Agree cap H (V.setAll xs vs) (W.setAll xs as)
  | [], _, _, _, _, h, _ => h
  | _ :: _, _, _, _, _, h, .nil => h
  | x :: xs, V, W, _, _, h, .cons r rs => by
    refine Agree.setAll (xs := xs) (V := V.set x _) (W := W.set x _) (fun y a => ?_) rs
    rw [Env.find?_set, Env.find?_set]
    split
    · intro e; cases e; exact ⟨_, rfl, r⟩
    · exact h y a

/-- **Main theorem.** If the source evaluates, then in every enforced memory no step is ill-typed and
every return reads as the source result. One induction. Loops, recursion and any number of
allocations are included. No allocator, no freshness, no map between addresses. -/
theorem simulate {P : Nat → Option PStmt} {Q : Nat → Option AStmt} (m : Matches cap P Q) {H : RunContext}
    (ok : Enforced H) {i : Nat} {W : Env AVal} {rs : List AVal} (e : Eval Q i W rs) :
    ∀ {V : Env Sierra.Value}, Agree cap H.heap V W →
      ¬ IllTyped P H i V ∧ ∀ vs, Returns P H i V vs → All2 (Reads cap H.heap) vs rs := by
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
    obtain ⟨pre, post⟩ := rule H ok _ _ r _ _ fx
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
    have none : Agree cap H.heap [] [] := fun _ _ e => by cases e
    have callee := ihc (none.setAll r)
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

/-- The contract for a function with one result, from the matches and the source value. -/
theorem Matches.observes {P : Nat → Option PStmt} {Q : Nat → Option AStmt} (m : Matches cap P Q) {i : Nat}
    {V : Env Sierra.Value} {W : Env AVal} {t : Ty} {x : t.den} (args : ∀ H, Enforced H → Agree cap H.heap V W)
    (e : Eval Q i W [⟨t, x⟩]) : Observes cap P i V t x where
  safe H ok := (simulate m ok e (args H ok)).1
  shows H ok vs run := by
    have := (simulate m ok e (args H ok)).2 vs run
    cases this with | cons r n => cases n; simpa using r.2

/-! ## Rules -/

theorem rule_const (cap : Nat) (c : Int) :
    Rule cap (fun _ => felt252Const c) (fun as => if as = [] then some (0, [⟨.felt, Felt.ofInt c⟩]) else none) := by
  intro H ok vals as r b bs e
  dsimp only at e
  split at e
  case isFalse => cases e
  case isTrue n =>
    subst n; cases r; cases e
    exact ⟨rfl, fun b' outs ⟨x, _, y⟩ => ⟨x, y ▸ .cons ⟨rfl, rfl⟩ .nil⟩⟩

theorem rule_new (cap : Nat) (t : Ty) :
    Rule cap (fun _ => arrayNew) (fun as => if as = [] then some (0, [⟨.arr t, []⟩]) else none) := by
  intro H ok vals as r b bs e
  dsimp only at e
  split at e
  case isFalse => cases e
  case isTrue n =>
    subst n; cases r; cases e
    refine ⟨rfl, ?_⟩
    rintro b' outs ⟨x, _, p, y⟩
    exact ⟨x, y ▸ .cons ⟨rfl, read_new p⟩ .nil⟩

/-- The source meaning of append. It is undefined past `cap`. -/
def appendF (cap : Nat) (t : Ty) : List AVal → Option (Nat × List AVal)
  | [⟨.arr u, xs⟩, ⟨w, x⟩] => if h : u = t ∧ w = t then
      if ((show List u.den from xs).length + 1) * t.size ≤ cap then
        some (0, [⟨.arr t, (h.1 ▸ xs : List t.den) ++ [(h.2 ▸ x : t.den)]⟩]) else none
      else none
  | _ => none

/-- **`array_append`, with the store that its code asserts.** The recorded relation is the project's. -/
theorem rule_append {cap : Nat} (field : cap < PRIME) (t : Ty) :
    Rule cap (recordSem fun _ => arrayAppend) (appendF cap t) := by
  intro H ok vals as r b bs e
  unfold appendF at e
  split at e
  case h_2 => cases e
  case h_1 u xs w x =>
    split at e
    case isFalse => cases e
    case isTrue h =>
      obtain ⟨rfl, rfl⟩ := h
      split at e
      case isFalse => cases e
      case isTrue small =>
        cases e
        cases r with | cons r₁ r =>
        cases r with | cons r₂ r =>
        cases r
        rename_i v₁ v₂
        obtain ⟨l₁, r₁⟩ := r₁
        obtain ⟨l₂, r₂⟩ := r₂
        match v₁, l₁ with
        | [p, q], _ =>
          refine ⟨⟨p, q, v₂, rfl⟩, ?_⟩
          rintro b' outs ⟨⟨x, a, b, v, e, y⟩, stored⟩
          cases e
          have s := (stored _ _ _ rfl).read ok.field
          simp only at l₂
          rw [l₂] at s y
          exact ⟨x, y ▸ .cons ⟨rfl, read_append r₁ s r₂ small field⟩ .nil⟩

/-- Source meaning of `into_box` and `unbox`: the content does not change. -/
def boxF (t : Ty) : List AVal → Option (Nat × List AVal)
  | [⟨u, x⟩] => if u = t then some (0, [⟨.box u, x⟩]) else none
  | _ => none
def unboxF (t : Ty) : List AVal → Option (Nat × List AVal)
  | [⟨.box u, x⟩] => if u = t then some (0, [⟨u, x⟩]) else none
  | _ => none

/-- `into_box`. The prover picks the address. The relation says what is there. -/
theorem rule_box (cap : Nat) (t : Ty) : Rule cap (HeapSem.atRun (intoBox t.size)) (boxF t) := by
  intro H ok vals as r b bs e
  unfold boxF at e
  split at e
  case h_2 => cases e
  case h_1 u x =>
    split at e
    case isFalse => cases e
    case isTrue h =>
      subst h; cases e
      cases r with | cons r₁ r =>
      cases r
      refine ⟨⟨_, rfl, r₁.1⟩, ?_⟩
      rintro b' outs ⟨y, xs, p, e, rfl, cells, _⟩
      cases e
      refine ⟨y, .cons ⟨rfl, ?_⟩ .nil⟩
      simp only [read, HeapSem.atRun] at cells ⊢
      rw [cells]; exact r₁.2

/-- `unbox`. This libfunc reads the heap, so no contract that quantifies over all heaps covers it. -/
theorem rule_unbox (cap : Nat) (t : Ty) : Rule cap (HeapSem.atRun (unbox t.size)) (unboxF t) := by
  intro H ok vals as r b bs e
  unfold unboxF at e
  split at e
  case h_2 => cases e
  case h_1 u x =>
    split at e
    case isFalse => cases e
    case isTrue h =>
      subst h; cases e
      cases r with | cons r₁ r =>
      cases r
      rename_i v
      obtain ⟨l, r₁⟩ := r₁
      match v, l with
      | [p], _ =>
        refine ⟨⟨p, rfl⟩, ?_⟩
        rintro b' outs ⟨y, q, w, e, cells, rfl⟩
        cases e
        simp only [read] at r₁
        rw [cells] at r₁
        exact ⟨y, .cons ⟨read_length cells, r₁⟩ .nil⟩

/-! ## One allocation and one panic word, on the project's Sierra semantics -/

/-- The payload helper of a panic: a new array, the word, an append. `rec` says whether the append
records its store, as `recordedProgram` does. -/
def panicCode (rec : Bool) (w : Int) : Nat → Option PStmt
  | 0 => some (.invoke (fun _ => arrayNew) [] [(1, [0])])
  | 1 => some (.invoke (fun _ => felt252Const w) [] [(2, [1])])
  | 2 => some (.invoke (if rec then recordSem fun _ => arrayAppend else fun _ => arrayAppend) [0, 1] [(3, [2])])
  | 3 => some (.ret [2])
  | _ => none

/-- The source. It contains no address. -/
def panicSource (cap : Nat) (w : Int) : Nat → Option AStmt
  | 0 => some (.invoke (fun as => if as = [] then some (0, [⟨.arr .felt, []⟩]) else none) [] [(1, [0])])
  | 1 => some (.invoke (fun as => if as = [] then some (0, [⟨.felt, Felt.ofInt w⟩]) else none) [] [(2, [1])])
  | 2 => some (.invoke (appendF cap .felt) [0, 1] [(3, [2])])
  | 3 => some (.ret [2])
  | _ => none

theorem panic_matches {cap : Nat} (field : cap < PRIME) (w : Int) :
    Matches cap (panicCode true w) (panicSource cap w) := by
  intro i st q
  match i with
  | 0 => cases q; exact ⟨_, rfl, .invoke (rule_new cap .felt)⟩
  | 1 => cases q; exact ⟨_, rfl, .invoke (rule_const cap w)⟩
  | 2 => cases q; exact ⟨_, rfl, .invoke (rule_append field .felt)⟩
  | 3 => cases q; exact ⟨_, rfl, .ret⟩
  | _ + 4 => cases q

theorem panic_eval {cap : Nat} (one : 1 ≤ cap) (w : Int) :
    Eval (panicSource cap w) 0 [] [⟨.arr .felt, [Felt.ofInt w]⟩] := by
  refine .invoke (outs := [⟨.arr .felt, []⟩]) rfl rfl rfl rfl rfl ?_
  refine .invoke (outs := [⟨.felt, Felt.ofInt w⟩]) rfl rfl rfl rfl rfl ?_
  refine .invoke (b := 0) (outs := [⟨.arr .felt, [Felt.ofInt w]⟩]) rfl rfl ?_ rfl rfl (.ret rfl rfl)
  simp [appendF, Ty.size, one]

/-- **The panic word is part of the claim**, for every memory and every address. -/
theorem panic_observes {cap : Nat} (one : 1 ≤ cap) (field : cap < PRIME) (w : Int) :
    Observes cap (panicCode true w) 0 [] (.arr .felt) [Felt.ofInt w] :=
  (panic_matches field w).observes (fun _ _ _ _ e => by cases e) (panic_eval one w)

private theorem allFive (x : Felt) : Enforced ⟨fun _ => some x, 0⟩ := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem readFive (x p : Felt) (n : Nat) (h : n = 1) : Heap.read (fun _ => some x) p n = some [x] := by
  subst h; rfl

theorem panic_returns (rec : Bool) (w : Int) (x p : Felt) (h : rec = true → x = Felt.ofInt w) :
    Returns (panicCode rec w) ⟨fun _ => some x, 0⟩ 0 [] [[p, p + Felt.ofNat' 1]] := by
  refine .invoke (outs := [[p, p]]) rfl rfl rfl ⟨rfl, rfl, p, rfl⟩ rfl rfl ?_
  refine .invoke (outs := [[Felt.ofInt w]]) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (vals := [[p, p], [Felt.ofInt w]]) (outs := [[p, p + Felt.ofNat' 1]]) rfl rfl ?_ ?_ rfl rfl (.ret rfl rfl)
  · cases rec <;> exact ⟨p, p, _, rfl⟩
  · cases rec with
    | false => exact ⟨rfl, p, p, _, rfl, rfl⟩
    | true =>
      refine ⟨⟨rfl, p, p, _, rfl, rfl⟩, fun a b v e => ?_⟩
      cases e
      exact ⟨p.val, ⟨(Nat.mod_eq_of_lt p.isLt).symm, Nat.lt_of_lt_of_le p.isLt (by decide)⟩, by rw [h rfl], trivial⟩

theorem panic_realizable (rec : Bool) (w : Int) : Realizable (panicCode rec w) 0 [] :=
  ⟨_, allFive (Felt.ofInt w), _, panic_returns rec w _ 0 fun _ => rfl⟩

/-- **The wrong panic word is refused.** -/
theorem wrong_word_refused {cap : Nat} (one : 1 ≤ cap) (field : cap < PRIME) {w w' : Int}
    (ne : Felt.ofInt w' ≠ Felt.ofInt w) : ¬ Observes cap (panicCode true w') 0 [] (.arr .felt) [Felt.ofInt w] := by
  intro h
  exact ne (List.cons.inj ((panic_observes one field w').unique h (panic_realizable true w'))).1

/-- **The raw relation of append is not a source for this contract.** Without the recorded store there is
no word at all that the program observes. So the change to Sierra's relation is needed, not optional. -/
theorem unrecorded_refused {cap : Nat} (one : 1 ≤ cap) (field : cap < PRIME) (w : Int) (xs : List Felt) :
    ¬ Observes cap (panicCode false w) 0 [] (.arr .felt) xs := by
  intro h
  have show_ : ∀ x : Felt, read cap (fun _ => some x) (.arr .felt) [0, 0 + Felt.ofNat' 1] = some [x] := by
    intro x
    have := read_append (cap := cap) (H := fun _ => some x) (t := .felt) (x := x) (read_new 0) (readFive x 0 1 rfl) rfl
      (by simpa [Ty.size] using one) field
    exact this
  have a := h.shows _ (allFive 0) _ (panic_returns false w 0 0 (by simp))
  have b := h.shows _ (allFive 1) _ (panic_returns false w 1 0 (by simp))
  have a' := (show_ 0).symm.trans (by simpa using a)
  have b' := (show_ 1).symm.trans (by simpa using b)
  have := (Option.some.inj a').trans (Option.some.inj b').symm
  exact absurd (List.cons.inj this).1 (by decide)

/-- **The current `typed-family` contract holds for every word**, right or wrong: its statement does not
contain `w` on the right. -/
theorem family_blind (w : Int) (H : RunContext) (ys : List Sierra.Value) :
    Returns (panicCode false w) H 0 [] ys ↔ ∃ p, ys = [[p, p + 1]] := by
  have one : Felt.ofNat' 1 = 1 := rfl
  constructor
  · intro run
    cases run with
    | ret a => cases a
    | call a => cases a
    | invoke a v _ rel br len run =>
      cases a; cases v; obtain ⟨rfl, _, p, rfl⟩ := rel; cases br
      cases run with
      | ret a => cases a
      | call a => cases a
      | invoke a v _ rel br len run =>
        cases a; cases v; obtain ⟨rfl, _, rfl⟩ := rel; cases br
        cases run with
        | ret a => cases a
        | call a => cases a
        | invoke a v _ rel br len run =>
          cases a; cases v; obtain ⟨rfl, _, _, _, e, rfl⟩ := rel; cases e; cases br
          cases run with
          | ret a v => cases a; cases v; exact ⟨p, by simp [one]⟩
          | call a => cases a
          | invoke a => cases a
  · rintro ⟨p, rfl⟩
    refine .invoke (outs := [[p, p]]) rfl rfl rfl ⟨rfl, rfl, p, rfl⟩ rfl rfl ?_
    refine .invoke (outs := [[Felt.ofInt w]]) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
    exact .invoke (b := 0) (vals := [[p, p], [Felt.ofInt w]]) (outs := [[p, p + 1]]) rfl rfl
      ⟨p, p, _, rfl⟩ ⟨rfl, p, p, _, rfl, rfl⟩ rfl rfl (.ret rfl rfl)

#print axioms simulate
#print axioms panic_observes
#print axioms wrong_word_refused
#print axioms unrecorded_refused
#print axioms family_blind
#print axioms read_of_holds
#print axioms rule_unbox
end Obs
