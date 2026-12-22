import HairyCairoSpec.Refine.AutomaticOutcomeMatch
import HairyCairoSpec.Refine.AutomaticRecursion

/-! # Outcomes of recursive programs from a checked measure

A book lists every function of a program with its types, its postcondition and a
measure. Each body is checked once, against the hypothesis that every call to a
strictly smaller measure is correct. Strong induction then gives the outcome of
every function on every admissible input, so a loop needs no unrolling bound.

The measure of a call is a weight. Its first component is the level of the callee
in the call graph. The second is the size of one argument, plus a fixed credit. The
third is a rank, for calls inside a cycle that do not spend anything.

* With gas, the size is the counter. A body tracks a variable `x` with `spare x a`:
  the counter plus `a` is at most the entry counter plus the credit. A withdrawal
  raises the spare amount, and a refund lowers it. The credit is what the callers
  prepay, so a body may refund more than it withdrew.
* Without gas, the size is an argument that falls, or its distance to a fixed top.

A panic allocates one array at a free address. Inside a body the value that holds
it is tracked apart from the typed values, by its cells and by the size of the
array. No value is ever computed from the address.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- The ordinary leading values of an outcome. On success these are all the values. -/
def Outcome.values : Outcome → List Value
  | .success vs | .panic vs _ _ => vs
  | _ => []

/-- The types of a successful return. -/
def Post.success? : Post → Option (List Ty)
  | .ordinary ts => some ts
  | .panicking ts (some (id,t)) => some (ts ++ [successTy id t])
  | _ => none

namespace Book

/-! ## Measures -/

/-- How the measured argument gets smaller. -/
inductive Gauge where
  /-- The remaining gas. -/
  | gas
  /-- An unsigned argument that falls. -/
  | falls
  /-- An unsigned argument that rises to at most `top`. -/
  | rises (top : Nat)
  deriving DecidableEq

/-- The size of a measured cell. -/
def Gauge.size : Gauge → Felt → Nat
  | .rises top, x => top - x.val
  | _, x => x.val

/-- Exclusive bound on a size plus its credit. -/
def Gauge.room : Gauge → Nat
  | .gas => 2 ^ 128
  | _ => PRIME

theorem Gauge.room_le (g : Gauge) : g.room ≤ PRIME := by
  cases g <;> simp only [Gauge.room] <;> decide

/-- What a body knows about a variable, besides its type. -/
inductive Fact where
  /-- The size of `x` plus `amount` is at most the bound of this activation. -/
  | spare (x amount : Nat)
  /-- `x` is this constant. -/
  | value (x : Nat) (v : Value)
  deriving DecidableEq

/-- The variable of a fact. -/
def Fact.var : Fact → Nat
  | .spare x _ | .value x _ => x

/-- The meaning of a fact under the bound `n`. -/
def Fact.Holds (G : Gauge) (n : Nat) (V : Env Value) : Fact → Prop
  | .spare x a => ∃ g : Felt, V.find? x = some [g] ∧ G.size g + a ≤ n
  | .value x v => V.find? x = some v

/-- All the listed facts. -/
def Known (G : Gauge) (n : Nat) (V : Env Value) (fs : List Fact) : Prop :=
  ∀ f ∈ fs, f.Holds G n V

/-- One declared function with its measure. -/
structure Sig where
  /-- Entry statement. -/
  entry : Nat
  /-- Parameter variables. -/
  params : List Nat
  /-- Parameter types. -/
  ins : List Ty
  /-- Postcondition. -/
  post : Post
  /-- The measured parameter. -/
  measure : Option (Nat × Gauge)
  /-- Gas that every caller prepays. -/
  credit : Nat
  /-- The returned gas counter, by position. -/
  refund : Option Nat
  /-- Position of the function's cycle in the call graph. -/
  level : Nat
  /-- Position inside the cycle, along calls that spend nothing. -/
  rank : Nat
  deriving DecidableEq

/-- The gauge of the measured argument. -/
def Sig.gauge (s : Sig) : Gauge := (s.measure.map Prod.snd).getD .gas

/-- The size of the measured argument. -/
def Sig.cost (s : Sig) (vs : List Value) : Nat :=
  match s.measure with
  | none => 0
  | some (k,g) => g.size (part (vs.getD k []) 0)

/-- Typed arguments whose measure stays in range. -/
def Sig.Legal (s : Sig) (vs : List Value) : Prop :=
  Typed s.ins vs ∧ s.cost vs + s.credit < s.gauge.room

/-- The lexicographic weight as one number. Sizes are below the prime, ranks below `R`. -/
def Sig.weight (R : Nat) (s : Sig) (n : Nat) : Nat := (s.level * PRIME + n) * R + s.rank

/-- An implementation of every function. -/
abbrev Dispatch := Sig → List Value → Outcome

/-- The postcondition, and a bound on the returned gas. -/
def Ends (s : Sig) (n : Nat) (out : Outcome) : Prop :=
  s.post.Admit out ∧ ∀ j, s.refund = some j → ∃ g : Felt, out.values[j]? = some [g] ∧ g.val ≤ n

/-- The outcome of one call, in every context. -/
def Correct (P : Nat → Option PStmt) (s : Sig) (vs : List Value) (out : Outcome) : Prop :=
  Ends s (s.cost vs + s.credit) out ∧
    ∀ H, Family P H s.entry (Env.ofList s.params vs) out

/-- `F` is correct on every legal call of weight below `N`. -/
def Below (P : Nat → Option PStmt) (book : List Sig) (R N : Nat) (F : Dispatch) : Prop :=
  ∀ s ∈ book, ∀ vs, s.Legal vs → s.weight R (s.cost vs + s.credit) < N → Correct P s vs (F s vs)

theorem Below.mono {P : Nat → Option PStmt} {book : List Sig} {R N M : Nat} {F : Dispatch}
    (h : Below P book R N F) (le : M ≤ N) : Below P book R M F :=
  fun s hs vs legal lt => h s hs vs legal (Nat.lt_of_lt_of_le lt le)

/-- The induction hypothesis of one activation of `s` with bound `n`. -/
structure Ready (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig) (n : Nat)
    (F : Dispatch) : Prop where
  /-- The bound stays in range. -/
  room : n < s.gauge.room
  /-- Every smaller call is correct. -/
  calls : Below P book R (s.weight R n) F

/-! ## States -/

/-- A value that holds the panic array. -/
structure Held where
  /-- Declared type. -/
  id : Nat
  /-- Padding of the error arm, or no selector at all. -/
  pad : Option Nat
  deriving DecidableEq

/-- What is known at a statement. -/
structure State where
  /-- Typed values. -/
  types : Env Ty
  /-- Facts about them. -/
  facts : List Fact
  /-- The value that holds the panic array, if one is allocated. -/
  held : Option (Nat × Held)
  deriving DecidableEq

/-- The two pointers of a panic value. -/
def ends (v : Value) : Felt × Felt := (part v (v.length - 2), part v (v.length - 1))

theorem ends_errorCells (pad : Option Nat) (a b : Felt) : ends (errorCells pad a b) = (a,b) := by
  cases pad with
  | none => rfl
  | some n =>
    have h1 : (List.replicate n (0 : Felt) ++ [a,b])[n]? = some a := by
      rw [List.getElem?_append_right (by simp)]; simp
    have h2 : (List.replicate n (0 : Felt) ++ [a,b])[n+1]? = some b := by
      rw [List.getElem?_append_right (by simp)]; simp
    have s1 : n + 2 + 1 - 2 = n + 1 := by omega
    have s2 : n + 2 + 1 - 1 = (n + 1) + 1 := by omega
    simp only [ends, errorCells, part, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, s1, s2, List.getElem?_cons_succ, h1, h2,
      Option.getD_some]

theorem size_of_ends (p k : Felt) : (p + k) - p = k := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add]
  have := p.isLt
  have := k.isLt
  simp only [PRIME_eq] at *
  omega

/-- The environment has the promised types, facts and panic value at address `p`. -/
structure State.Holds (G : Gauge) (n : Nat) (S : State) (p : Felt) (V : Env Value) : Prop where
  /-- Typed values. -/
  fits : Fits S.types V
  /-- Facts. -/
  known : Known G n V S.facts
  /-- The panic value. -/
  held : ∀ x h, S.held = some (x,h) → ∃ k, V.find? x = some (errorCells h.pad p (p + k))

/-- Two environments that differ only in unreadable values and in the address. -/
structure State.Same (S : State) (V W : Env Value) : Prop where
  /-- Readable values agree. -/
  alike : Alike S.types V W
  /-- The arrays have the same size. -/
  held : ∀ x h, S.held = some (x,h) → ∃ p q k,
    V.find? x = some (errorCells h.pad p (p + k)) ∧ W.find? x = some (errorCells h.pad q (q + k))

/-- Every path is safe, and the returns are exactly the renderings of one outcome:
at every address, or at the address that is already allocated. -/
def Claim (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value) (held : Bool)
    (p : Felt) (out : Outcome) : Prop :=
  AllPaths P H i V ∧ ∀ vs, Returns P H i V vs ↔ ∃ x, (held = true → x = p) ∧ vs = out.render x

theorem Claim.family {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} {p : Felt}
    {out : Outcome} (h : Claim P H i V false p out) : Family P H i V out :=
  ⟨h.1, fun vs => by simpa using h.2 vs⟩

/-- A checked suffix of the body of `s`. -/
structure Body (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig) (i : Nat)
    (S : State) where
  /-- The outcome, given an implementation of the calls. -/
  run : Dispatch → Env Value → Outcome
  /-- Correct in every state, given correct smaller calls. -/
  valid : ∀ n F, Ready P book R s n F → ∀ p V, S.Holds s.gauge n p V →
    Ends s n (run F V) ∧ ∀ H, Claim P H i V S.held.isSome p (run F V)
  /-- Neither unreadable values nor the address influence the outcome. -/
  blind : ∀ n F, Ready P book R s n F → ∀ {p q V W}, S.Holds s.gauge n p V →
    S.Holds s.gauge n q W → S.Same V W → run F V = run F W

/-- Suffixes for the first branches of a statement. The remaining ones are unreachable. -/
structure Arms (P : Nat → Option PStmt) (book : List Sig) (R : Nat) (s : Sig)
    (brs : List (Nat × List Nat)) (states : List State) where
  /-- The outcome of the selected branch. -/
  run : Dispatch → Nat → Env Value → Outcome
  /-- Every listed state has a checked suffix. -/
  valid : ∀ n F, Ready P book R s n F → ∀ {b p V S t xs}, states[b]? = some S →
    brs[b]? = some (t,xs) → S.Holds s.gauge n p V →
    Ends s n (run F b V) ∧ ∀ H, Claim P H t V S.held.isSome p (run F b V)
  /-- As for a suffix. -/
  blind : ∀ n F, Ready P book R s n F → ∀ {b p q V W S}, states[b]? = some S →
    S.Holds s.gauge n p V → S.Holds s.gauge n q W → S.Same V W → run F b V = run F b W

variable {P : Nat → Option PStmt} {book : List Sig} {R : Nat} {s c : Sig} {i t : Nat} {S : State}
  {brs : List (Nat × List Nat)} {states : List State} {args xs : List Nat} {ts : List Ty}

/-- No branch left to check. -/
def Arms.nil : Arms P book R s brs [] where
  run _ _ _ := .payload
  valid := by intro _ _ _ b _ _ _ _ _ h; cases b <;> cases h
  blind := by intros; rfl

/-- One branch and the rest. -/
def Arms.cons (head : Body P book R s t S) (tail : Arms P book R s brs states) :
    Arms P book R s ((t,xs) :: brs) (S :: states) where
  run F b V := match b with
    | 0 => head.run F V
    | b+1 => tail.run F b V
  valid := by
    rintro n F ready (_ | b) p V S t xs hs hb hv
    · cases hs; cases hb
      exact head.valid n F ready p V hv
    · exact tail.valid n F ready hs hb hv
  blind := by
    rintro n F ready (_ | b) p q V W S hs hv hw same
    · cases hs
      exact head.blind n F ready hv hw same
    · exact tail.blind n F ready hs hv hw same

/-! ## Facts across a statement -/

/-- Forget the facts about consumed and rebound variables. -/
def after (args xs : List Nat) (fs : List Fact) : List Fact :=
  fs.filter fun f => !args.contains f.var && !xs.contains f.var

theorem Known.append {G : Gauge} {n : Nat} {V : Env Value} {fs gs : List Fact}
    (h : Known G n V fs) (g : Known G n V gs) : Known G n V (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf
  · exact g f hf

theorem Known.nil {G : Gauge} {n : Nat} {V : Env Value} : Known G n V [] := by
  intro _ h; cases h

theorem Fact.Holds.congr {G : Gauge} {n : Nat} {V W : Env Value} {f : Fact}
    (h : f.Holds G n V) (eq : W.find? f.var = V.find? f.var) : f.Holds G n W := by
  cases f <;> simp only [Fact.Holds, Fact.var] at h eq ⊢ <;> rw [eq] <;> exact h

theorem Known.after {G : Gauge} {n : Nat} {V : Env Value} {fs : List Fact} (h : Known G n V fs)
    (args xs : List Nat) (ys : List Value) :
    Known G n ((V.drop args).setAll xs ys) (after args xs fs) := by
  intro f hf
  simp only [Book.after, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hf
  refine (h f hf.1).congr ?_
  rw [find?_setAll_of_not_mem _ _ _ hf.2.2, Env.find?_drop]
  simp [hf.2.1]

/-- The facts that hold on each branch, from the actual relation and the result types. -/
def Moves (sem : ExecSem) (G : Gauge) (ins : List Ty) (outs : List (List Ty)) (args : List Nat)
    (brs : List (Nat × List Nat)) (fs : List Fact) (gs : Nat → List Fact) : Prop :=
  ∀ n H V vs b ys ts t xs, V.get args = some vs → Typed ins vs → (sem H).rel b vs ys →
    outs[b]? = some ts → Typed ts ys → brs[b]? = some (t,xs) → ys.length = xs.length →
    Known G n V fs → Known G n ((V.drop args).setAll xs ys) (gs b)

/-- By default, facts about untouched variables survive. -/
theorem Moves.keep (sem : ExecSem) (G : Gauge) (ins : List Ty) (outs : List (List Ty))
    (args : List Nat) (brs : List (Nat × List Nat)) (fs : List Fact) :
    Moves sem G ins outs args brs fs fun b => after args ((brs[b]?.map Prod.snd).getD []) fs := by
  intro n H V vs b ys ts t xs _ _ _ _ _ hb _ h
  simp only [hb, Option.map_some, Option.getD_some]
  exact h.after args xs ys

/-! ## Ordinary statements -/

/-- Every result list has a branch of the same width. A rule may leave out branches
that its operands exclude. -/
def Cover : List (List Ty) → List (Nat × List Nat) → Prop
  | [], _ => True
  | ts :: sigs, br :: brs => ts.length = br.2.length ∧ Cover sigs brs
  | _ :: _, [] => False

instance Cover.dec : ∀ sigs brs, Decidable (Cover sigs brs)
  | [], _ => isTrue trivial
  | _ :: sigs, _ :: brs => have := Cover.dec sigs brs; inferInstanceAs (Decidable (_ ∧ _))
  | _ :: _, [] => isFalse id

/-- The states after a statement that consumes `args`. -/
def State.arms (S : State) (args : List Nat) : List (List Ty) → List (Nat × List Nat) →
    (Nat → List Fact) → List State
  | ts :: sigs, br :: brs, gs =>
    ⟨(S.types.drop args).setAll br.2 ts, gs 0, S.held⟩ :: S.arms args sigs brs fun b => gs (b+1)
  | _, _, _ => []

theorem State.arms_at (S : State) (args : List Nat) :
    ∀ {sigs : List (List Ty)} {brs : List (Nat × List Nat)} {gs : Nat → List Fact} {b : Nat}
      {ts : List Ty}, Cover sigs brs → sigs[b]? = some ts →
      ∃ t xs, brs[b]? = some (t,xs) ∧ ts.length = xs.length ∧
        (S.arms args sigs brs gs)[b]? = some ⟨(S.types.drop args).setAll xs ts, gs b, S.held⟩
  | [], _, _, b, _, _, h => by cases b <;> cases h
  | _ :: _, [], _, _, _, h, _ => h.elim
  | _ :: sigs, (t,xs) :: brs, gs, 0, _, h, hb => by cases hb; exact ⟨t,xs,rfl,h.1,rfl⟩
  | _ :: sigs, _ :: brs, gs, b+1, _, h, hb => S.arms_at args (sigs := sigs) (brs := brs) h.2 hb

/-- The panic value is not among these variables. -/
def State.Apart (S : State) (xs : List Nat) : Prop := ∀ x ∈ S.held.map Prod.fst, x ∉ xs

instance (S : State) (xs : List Nat) : Decidable (S.Apart xs) := by
  unfold State.Apart; infer_instance

variable {G : Gauge} {n : Nat} {p q : Felt} {V W : Env Value} {F : Dispatch}

/-- A variable that is neither consumed nor rebound keeps its value. -/
theorem untouched {x : Nat} (ys : List Value) (ha : x ∉ args) (hx : x ∉ xs) :
    ((V.drop args).setAll xs ys).find? x = V.find? x := by
  rw [find?_setAll_of_not_mem _ _ _ hx, Env.find?_drop]
  simp [ha]

theorem State.Holds.next (h : S.Holds G n p V) {ys : List Value} {fs : List Fact}
    (ha : S.Apart args) (hx : S.Apart xs) (typed : Typed ts ys)
    (known : Known G n ((V.drop args).setAll xs ys) fs) :
    State.Holds G n ⟨(S.types.drop args).setAll xs ts, fs, S.held⟩ p ((V.drop args).setAll xs ys) := by
  refine ⟨(h.fits.drop args).setAll xs typed, known, ?_⟩
  intro x k hs
  obtain ⟨z, hz⟩ := h.held x k hs
  exact ⟨z, by rw [untouched ys (ha x (by simp [show S.held = _ from hs]))
    (hx x (by simp [show S.held = _ from hs]))]; exact hz⟩

theorem State.Same.next (h : S.Same V W) {ys zs : List Value} {fs : List Fact}
    (ha : S.Apart args) (hx : S.Apart xs) (hy : ys.length = ts.length) (hz : zs.length = ts.length)
    (eq : TypedFlow.Same ts ys zs) :
    State.Same ⟨(S.types.drop args).setAll xs ts, fs, S.held⟩ ((V.drop args).setAll xs ys)
      ((W.drop args).setAll xs zs) := by
  refine ⟨(h.alike.drop args).setAll xs hy hz eq, ?_⟩
  intro x k hs
  obtain ⟨a, b, z, e, f⟩ := h.held x k hs
  have m1 := ha x (by simp [show S.held = _ from hs])
  have m2 := hx x (by simp [show S.held = _ from hs])
  exact ⟨a, b, z, by rw [untouched ys m1 m2]; exact e, by rw [untouched zs m1 m2]; exact f⟩

theorem State.Holds.same (h : S.Holds G n p V) : S.Same V V :=
  ⟨.refl, fun x k hs => let ⟨z, e⟩ := h.held x k hs; ⟨p, p, z, e, e⟩⟩

theorem State.Apart.branch (h : ∀ br ∈ brs, S.Apart br.2) {b : Nat} (hb : brs[b]? = some (t,xs)) :
    S.Apart xs := h _ (List.mem_of_getElem? hb)

/-- One statement whose operands are typed values. -/
def Body.take {sem : ExecSem} {gs : Nat → List Fact} (hp : P i = some (.invoke sem args brs))
    (r : Step sem) (ht : S.types.get args = some r.inputs) (cover : Cover r.outputs brs)
    (ha : S.Apart args) (hx : ∀ br ∈ brs, S.Apart br.2)
    (moves : Moves sem s.gauge r.inputs r.outputs args brs S.facts gs)
    (tail : Arms P book R s brs (S.arms args r.outputs brs gs)) : Body P book R s i S where
  run F V :=
    let o := r.eval ((V.get args).getD [])
    tail.run F o.1 ((V.drop args).setAll ((brs[o.1]?.map Prod.snd).getD []) o.2)
  valid := by
    intro n F ready p V hv
    obtain ⟨vs, he, hs⟩ := hv.fits.get ht
    simp only [he, Option.getD_some]
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs hs
    obtain ⟨t, xs, br, len, st⟩ := S.arms_at args (gs := gs) cover hb
    simp only [br, Option.map_some, Option.getD_some]
    have sep := State.Apart.branch hx br
    have hold (H : RunContext) (ys : List Value) (rel : (sem H).rel (r.eval vs).1 vs ys)
        (typed : Typed ts ys) := hv.next ha sep typed
      (moves n H V vs _ ys ts t xs he hs rel hb typed br (typed.length.trans len) hv.known)
    have here := hold ⟨fun _ => none, 0⟩ _ (h _).2.1 hy
    refine ⟨(tail.valid n F ready st br here).1, fun H => ⟨?_, fun out => ⟨?_, ?_⟩⟩⟩
    · refine .invoke hp he (h H).1 ⟨_, _, (h H).2.1⟩ ?_ ?_
      · intro b ys rel
        obtain ⟨rfl, typed, _⟩ := (h H).2.2 b ys rel
        exact ⟨t, xs, br, typed.length.trans len⟩
      · intro b ys t' xs' rel br'
        obtain ⟨rfl, typed, _⟩ := (h H).2.2 b ys rel
        cases Option.some.inj (br.symm.trans br')
        exact ((tail.valid n F ready st br (hold H ys rel typed)).2 H).1
    · intro done
      cases done with
      | invoke step get _ rel br' _ rest =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (get.symm.trans he)
        obtain ⟨rfl, typed, same⟩ := (h H).2.2 _ _ rel
        cases Option.some.inj (br.symm.trans br')
        have there := hold H _ rel typed
        rw [tail.blind n F ready st here there
          (hv.same.next ha sep hy.length typed.length same)]
        exact (((tail.valid n F ready st br there).2 H).2 out).mp rest
      | _ => simp [hp] at *
    · intro shown
      exact .invoke hp he (h H).1 (h H).2.1 br (hy.length.trans len)
        ((((tail.valid n F ready st br here).2 H).2 out).mpr shown)
  blind := by
    intro n F ready p q V W hv hw same
    obtain ⟨vs, he, hs⟩ := hv.fits.get ht
    obtain ⟨ws, hg, hr⟩ := hw.fits.get ht
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs hs
    obtain ⟨t, xs, br, len, st⟩ := S.arms_at args (gs := gs) cover hb
    have sep := State.Apart.branch hx br
    have eq := r.blind vs ws hs hr (same.alike.values ht he hg)
    simp only [he, hg, Option.getD_some, ← eq, br, Option.map_some]
    have rel := (h ⟨fun _ => none, 0⟩).2.1
    obtain ⟨_, _, _, h'⟩ := r.valid ws hr
    have rel' := (h' ⟨fun _ => none, 0⟩).2.1
    rw [← eq] at rel'
    exact tail.blind n F ready st
      (hv.next ha sep hy
        (moves n _ V vs _ _ ts t xs he hs rel hb hy br (hy.length.trans len) hv.known))
      (hw.next ha sep hy
        (moves n _ W ws _ _ ts t xs hg hr rel' hb hy br (hy.length.trans len) hw.known))
      (same.next ha sep hy.length hy.length .refl)

/-! ## The panic value -/

/-- Forget these variables, whatever they hold. -/
def State.without (S : State) (args xs : List Nat) (held : Option (Nat × Held)) : State :=
  ⟨S.types.drop (args ++ xs), after args xs S.facts, held⟩

private theorem dropTypes (h : Fits S.types V) (y : Nat) (v : Value) :
    Fits (S.types.drop (args ++ [y])) ((V.drop args).set y v) := by
  intro z t ht
  rw [Env.find?_drop] at ht
  split at ht
  · cases ht
  · rename_i hz
    simp only [List.contains_eq_mem, List.mem_append, List.mem_singleton, decide_eq_true_eq,
      not_or] at hz
    obtain ⟨w, hw, ok⟩ := h z t ht
    exact ⟨w, by rw [Env.find?_set, ite_eq_right hz.2, Env.find?_drop]; simp [hz.1, hw], ok⟩

private theorem dropAlike (h : Alike S.types V W) (y : Nat) (v w : Value) :
    Alike (S.types.drop (args ++ [y])) ((V.drop args).set y v) ((W.drop args).set y w) := by
  intro z t ht read
  rw [Env.find?_drop] at ht
  split at ht
  · cases ht
  · rename_i hz
    simp only [List.contains_eq_mem, List.mem_append, List.mem_singleton, decide_eq_true_eq,
      not_or] at hz
    simp only [Env.find?_set, ite_eq_right hz.2, Env.find?_drop]
    simp [hz.1, h z t ht read]

theorem State.Holds.hold (h : S.Holds G n p V) (y : Nat) (k : Held) (q z : Felt) :
    (S.without args [y] (some (y,k))).Holds G n q
      ((V.drop args).set y (errorCells k.pad q (q + z))) := by
  refine ⟨dropTypes h.fits y _, h.known.after args [y] [_], ?_⟩
  intro x j eq
  cases eq
  exact ⟨z, by rw [Env.find?_set, ite_eq_left rfl]⟩

theorem State.Same.hold (h : S.Same V W) (y : Nat) (k : Held) (a b z : Felt) :
    (S.without args [y] (some (y,k))).Same ((V.drop args).set y (errorCells k.pad a (a + z)))
      ((W.drop args).set y (errorCells k.pad b (b + z))) := by
  refine ⟨dropAlike h.alike y _ _, ?_⟩
  intro x j eq
  cases eq
  exact ⟨a, b, z, by rw [Env.find?_set, ite_eq_left rfl], by rw [Env.find?_set, ite_eq_left rfl]⟩

/-- Allocate the empty array. From here on its address is fixed. -/
def Body.allocate {y : Nat} (hp : P i = some (.invoke (fun _ => arrayNew) [] [(t,[y])]))
    (free : S.held = none) (id : Nat)
    (tail : Body P book R s t (S.without [] [y] (some (y,⟨id,none⟩)))) : Body P book R s i S where
  run F V := tail.run F ((V.drop []).set y (errorCells none 0 (0 + 0)))
  valid := by
    intro n F ready p V hv
    have go := fun q => tail.valid n F ready q _ (hv.hold (args := []) y ⟨id,none⟩ q 0)
    have eq := fun q => tail.blind n F ready (hv.hold (args := []) y ⟨id,none⟩ 0 0)
      (hv.hold (args := []) y ⟨id,none⟩ q 0) (hv.same.hold y ⟨id,none⟩ 0 q 0)
    refine ⟨(go 0).1, fun H => ⟨?_, fun out => ⟨?_, ?_⟩⟩⟩
    · refine .invoke (vals := []) hp rfl rfl ⟨0,[[0,0]],rfl,rfl,0,rfl⟩ ?_ ?_
      · rintro _ _ ⟨rfl,_,q,rfl⟩
        exact ⟨_,_,rfl,rfl⟩
      · rintro _ _ _ _ ⟨rfl,_,q,rfl⟩ br
        cases br
        have := ((go q).2 H).1
        simp only [errorCells, Fin.add_zero] at this
        exact this
    · intro done
      cases done with
      | invoke step get _ rel br _ rest =>
        cases Option.some.inj (step.symm.trans hp)
        obtain ⟨rfl,_,q,rfl⟩ := rel
        cases br
        have h := ((go q).2 H).2 out
        rw [← eq q] at h
        simp only [errorCells, Fin.add_zero] at h rest ⊢
        obtain ⟨x, _, e⟩ := h.mp rest
        exact ⟨x, by simp [free], e⟩
      | _ => simp [hp] at *
    · rintro ⟨q, _, rfl⟩
      refine .invoke (vals := []) (b := 0) (outs := [[q,q]]) hp rfl rfl ⟨rfl,rfl,q,rfl⟩ rfl rfl ?_
      have h := ((go q).2 H).2 (((tail.run F ((V.drop []).set y (errorCells none 0 (0 + 0))))).render q)
      rw [← eq q] at h
      have := h.mpr ⟨q, fun _ => rfl, rfl⟩
      simp only [errorCells, Fin.add_zero] at this ⊢
      exact this
  blind := by
    intro n F ready p q V W hv hw same
    exact tail.blind n F ready (hv.hold (args := []) y ⟨id,none⟩ 0 0)
      (hw.hold (args := []) y ⟨id,none⟩ 0 0) (same.hold y ⟨id,none⟩ 0 0 0)

/-- What a statement does with the panic value: forced, on one branch, and only its
cells move. The array may grow by a fixed number of cells. -/
structure Handles (sem : ExecSem) (b : Nat) (ls rs : List Ty) (h k : Held) (grow : Nat) : Prop where
  /-- The relation at every address and size. -/
  law : ∀ H a z us ws, Typed ls us → Typed rs ws →
    (sem H).pre (us ++ errorCells h.pad a z :: ws) ∧ (sem H).Deterministic ∧
    (sem H).rel b (us ++ errorCells h.pad a z :: ws) [errorCells k.pad a (z + Felt.ofNat' grow)]

theorem get_append {α : Type} {e : Env α} : ∀ {xs ys : List Nat} {as bs : List α},
    e.get xs = some as → e.get ys = some bs → e.get (xs ++ ys) = some (as ++ bs)
  | [], _, _, _, h, g => by cases h; exact g
  | x :: xs, ys, _, bs, h, g => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    have := get_append (e := e) (xs := xs) has g
    simp only [Env.get] at this
    simp [Env.get, ha, this]

theorem get_cons {α : Type} {e : Env α} {x : Nat} {ys : List Nat} {a : α} {bs : List α}
    (h : e.find? x = some a) (g : e.get ys = some bs) : e.get (x :: ys) = some (a :: bs) := by
  simp only [Env.get] at g
  simp [Env.get, h, g]

/-- One statement on the panic value, with typed operands on both sides. -/
def Body.handle {sem : ExecSem} {l r : List Nat} {ls rs : List Ty} {x y b grow : Nat} {h k : Held}
    (hp : P i = some (.invoke sem (l ++ x :: r) brs)) (held : S.held = some (x,h))
    (hl : S.types.get l = some ls) (hr : S.types.get r = some rs) (br : brs[b]? = some (t,[y]))
    (does : Handles sem b ls rs h k grow)
    (tail : Body P book R s t (S.without (l ++ x :: r) [y] (some (y,k)))) : Body P book R s i S where
  run F V :=
    let e := ends ((V.find? x).getD [])
    tail.run F ((V.drop (l ++ x :: r)).set y (errorCells k.pad e.1 (e.2 + Felt.ofNat' grow)))
  valid := by
    intro n F ready p V hv
    obtain ⟨z, hx⟩ := hv.held x h held
    obtain ⟨us, hu, tu⟩ := hv.fits.get hl
    obtain ⟨ws, hw, tw⟩ := hv.fits.get hr
    simp only [hx, Option.getD_some, ends_errorCells, Felt.add_assoc']
    obtain ⟨good, go⟩ := tail.valid n F ready p _ (hv.hold (args := l ++ x :: r) y k p (z + Felt.ofNat' grow))
    refine ⟨good, fun H => ?_⟩
    have get := get_append hu (get_cons hx hw)
    obtain ⟨pre, det, rel⟩ := does.law H p (p + z) us ws tu tw
    rw [Felt.add_assoc'] at rel
    refine ⟨.deterministic hp get pre det rel br rfl (go H).1, fun out => ?_⟩
    rw [held]
    refine Iff.trans ⟨?_, fun rest => .invoke hp get pre rel br rfl rest⟩ ((go H).2 out)
    intro done
    cases done with
    | invoke step get' _ rel' br' _ rest =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get'.symm.trans get)
      obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre rel rel'
      cases Option.some.inj (br.symm.trans br')
      exact rest
    | _ => simp [hp] at *
  blind := by
    intro n F ready p q V W hv hw same
    obtain ⟨a, b, z, e, f⟩ := same.held x h held
    simp only [e, f, Option.getD_some, ends_errorCells, Felt.add_assoc']
    exact tail.blind n F ready (hv.hold y k a _) (hw.hold y k b _) (same.hold y k a b _)

/-- Append one typed element. -/
theorem Handles.append {id : Nat} {e : Ty} :
    Handles (fun _ => arrayAppend) 0 [] [e] ⟨id,none⟩ ⟨id,none⟩ e.cells.length := by
  constructor
  intro H a z us ws hu hw
  cases hu
  obtain ⟨v, rfl, ok⟩ := oneValid hw
  exact ⟨⟨a, z, v, rfl⟩, arrayAppend_det, rfl, a, z, v, rfl, by simp [errorCells, ok.good.length]⟩

/-- Pair the empty panic marker with the array. -/
theorem Handles.tuple {id j : Nat} {m : Option Nat} :
    Handles (fun _ => structConstruct) 0 [.mk m []] [] ⟨id,none⟩ ⟨j,none⟩ 0 := by
  constructor
  intro H a z us ws hu hw
  obtain ⟨v, rfl, ok⟩ := one hu
  cases ok
  cases hw
  exact ⟨trivial, structConstruct_det, rfl, by simp [errorCells, Felt.ofNat']⟩

/-- Build the error arm. -/
theorem Handles.wrap {id j pad : Nat} :
    Handles (fun _ => enumInit 1 pad) 0 [] [] ⟨id,none⟩ ⟨j,some pad⟩ 0 := by
  constructor
  intro H a z us ws hu hw
  cases hu
  cases hw
  exact ⟨⟨_, rfl⟩, enumInit_det _ _, rfl, _, rfl, by simp [errorCells, Felt.ofNat']; rfl⟩

/-- Store or rename the value. -/
theorem Handles.move {h : Held} : Handles (fun _ => identity) 0 [] [] h h 0 := by
  constructor
  intro H a z us ws hu hw
  cases hu
  cases hw
  exact ⟨⟨_, rfl⟩, identity_det, rfl, _, rfl, by simp [Felt.ofNat']⟩

/-- Match the error arm of a failed call. The other arm is not taken. -/
theorem Handles.unwrap {id j w : Nat} :
    Handles (fun _ => enumMatch2 (max w 2) w 2) 1 [] [] ⟨id,some (w-2)⟩ ⟨j,none⟩ 0 := by
  constructor
  intro H a z us ws hu hw
  cases hu
  cases hw
  have eq : max w 2 - 2 = w - 2 := by omega
  refine ⟨⟨1, _, rfl, ?_, .inr rfl⟩, enumMatch2_det _ _ _, 1, _, rfl, .inr ⟨rfl, rfl, ?_⟩⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  · simp [errorCells, eq, Felt.ofNat']

/-- Match a call that is known to have succeeded. The other arm is not taken. -/
def openSuccess (id : Nat) (t : Ty) (flat : t.flat) :
    Rule (fun _ => enumMatch2 (max t.cells.length 2) t.cells.length 2) where
  inputs := [successTy id t]
  outputs := [[t]]
  eval vs := (0, [(vs.headD []).tail.drop (2 - t.cells.length)])
  valid := by
    intro vs h
    obtain ⟨v, rfl, ok⟩ := one h
    obtain ⟨u, rfl, good⟩ := success_iff.mp ok
    have eq : max t.cells.length 2 - t.cells.length = 2 - t.cells.length := by omega
    have len := good.length
    refine ⟨_, rfl, .cons (Ty.ofFlat flat (by simpa using good)) .nil, fun _ =>
      ⟨⟨0, _, rfl, ?_, .inl rfl⟩, enumMatch2_det _ _ _, 0, _, rfl, .inl ⟨rfl, rfl, by simp [eq]⟩⟩⟩
    simp only [List.length_append, List.length_replicate, len]
    omega

end Book

end HairyCairoSpec.Refine.TypedFlow
