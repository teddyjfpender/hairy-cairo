import HairyCairoSpec.Core.Lir
import HairyCairoSpec.Simulation.Lockstep
import HairyCairoSpec.Simulation.Sierra

/-! # Placed Lowered blocks as a machine

Small steps for the `Core.Lir` programs that `LirSierra.check` accepts. The states mirror those of
Sierra: routing a result to an edge and delivering a return are separate moves, so a missing edge
or a wrong arity is a stuck state. `lowered_twin` relates a resolved layout to the statements it was
resolved from, move by move. The old `forward`, `backward`, `forward_ill` and `backward_ill` follow
(`returns_iff`, `ill_iff`).
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source
open Sierra Refine Core.Lir

namespace Lowered

/-- A caller suspends after consuming the arguments. -/
structure Frame where
  /-- The names of the caller. -/
  scope : Scope
  /-- Where to resume. -/
  point : Point
  /-- The store after consuming the arguments. -/
  saved : Store
  /-- Bindings for the returned values. -/
  results : List Binder

/-- Configurations. -/
inductive State where
  /-- Execute the instruction at a point. -/
  | running (g : Scope) (i : Point) (s : Store) (stack : List Frame)
  /-- Route a permitted result to its edge. -/
  | select (edges : List (Point × List Binder)) (branch : Nat) (g : Scope) (saved : Store)
      (outputs : List Refine.Value) (stack : List Frame)
  /-- Deliver returned values to the caller, or finish at the empty stack. -/
  | reply (values : List Refine.Value) (stack : List Frame)

/-- One action. -/
inductive Step (code : Code) (H : RunContext) : State → State → Prop where
  /-- Read the returned variables. -/
  | finish {g i s xs vs k} : code g i = some (.finish xs) → read s xs = some vs →
      Step code H (.running g i s k) (.reply vs k)
  /-- Choose any permitted result before looking at the edges. -/
  | apply {g i s sem args edges ins b outs k} : code g i = some (.apply sem args edges) →
      read s args = some ins → (sem H).pre ins → (sem H).rel b ins outs →
      Step code H (.running g i s k) (.select edges b g (consume s args) outs k)
  /-- Take the edge and bind exactly its results. -/
  | select {edges : List (Point × List Binder)} {b : Nat} {dst xs g s outs k} :
      edges[b]? = some (dst, xs) → List.length outs = xs.length →
      Step code H (.select edges b g s outs k) (.running g dst (assign s xs outs) k)
  /-- Enter a fresh frame and suspend the caller. -/
  | call {g i s g' entry ps args xs next ins k} :
      code g i = some (.call g' entry ps args xs next) → read s args = some ins →
      Step code H (.running g i s k)
        (.running g' entry (parameters ps ins) (⟨g, next, consume s args, xs⟩ :: k))
  /-- Resume the caller. -/
  | resume {vs : List Refine.Value} {k} {f : Frame} : vs.length = f.results.length →
      Step code H (.reply vs (f :: k)) (.running f.scope f.point (assign f.saved f.results vs) k)

/-- The next instruction would be applied outside its precondition. -/
def IllAt (code : Code) (H : RunContext) : State → Prop
  | .running g i s _ => ∃ sem args edges ins, code g i = some (.apply sem args edges) ∧
      read s args = some ins ∧ ¬ (sem H).pre ins
  | _ => False

end Lowered

variable {P I E R : Type}

/-- Lowered blocks in one context. -/
def lowered (code : Code) (H : RunContext) (emit : Lowered.State → Lowered.State → List E)
    (decode : List Refine.Value → R → Prop) : Lts Lowered.State E R where
  step s e t := e = emit s t ∧ Lowered.Step code H s t
  final s r := ∃ vs, s = .reply vs [] ∧ decode vs r
  halted := by rintro s r e t ⟨_, rfl, _⟩ ⟨_, h⟩; cases h

/-- The Lowered level. Its heap belongs to the prover, as for Sierra. -/
def loweredMachine (legal : P → Prop) (code : P → Code)
    (entry : P → I → Option (Scope × Point × Store))
    (enforced reference : P → I → RunContext → Prop)
    (sub : ∀ {p i H}, reference p i H → enforced p i H)
    (emit : P → RunContext → Lowered.State → Lowered.State → List E)
    (decode : P → RunContext → List Refine.Value → R → Prop) : Machine P I E R where
  State := Lowered.State
  Choice := RunContext
  admissible := legal
  accepts := enforced
  honest := reference
  honest_accepts := sub
  start p i _ s := ∃ e, entry p i = some e ∧ s = .running e.1 e.2.1 e.2.2 []
  sys p _ H := lowered (code p) H (emit p H) (decode p H)

/-- Events of the same primitives, read from Lowered states. -/
def Events.lowered {E : Type} (ev : Events E) (code : Code) (H : RunContext) :
    Lowered.State → Lowered.State → List E
  | .running g i s _, .select _ b _ _ outs _ =>
    match code g i with
    | some (.apply _ args _) => match read s args with
      | some ins => ev H i.1 ins b outs
      | none => []
    | _ => []
  | _, _ => []

/-! ## Agreement with the big-step relations -/

section BigStep

variable {code : Code} {H : RunContext} {emit : Lowered.State → Lowered.State → List E}
  {decode : List Refine.Value → R → Prop}

/-- Reachability without events. -/
private def Reach (code : Code) (H : RunContext) (s t : Lowered.State) : Prop :=
  ∃ n es, (lowered (E := Empty) (R := Empty) code H (fun _ _ => []) (fun _ _ => False)).Steps n s es t

private theorem Reach.refl {s} : Reach code H s s := ⟨0, [], .refl s⟩

private theorem Reach.step {s t u} (a : Lowered.Step code H s t) (h : Reach code H t u) :
    Reach code H s u := by
  obtain ⟨n, es, p⟩ := h; exact ⟨n + 1, _, .cons ⟨rfl, a⟩ p⟩

private theorem Reach.trans {s t u} (h : Reach code H s t) (h' : Reach code H t u) :
    Reach code H s u := by
  obtain ⟨n, es, p⟩ := h; obtain ⟨k, es', q⟩ := h'; exact ⟨_, _, p.trans q⟩

private theorem Reach.steps {s t} (h : Reach code H s t) :
    ∃ n es, (lowered code H emit decode).Steps n s es t := by
  obtain ⟨n, es, p⟩ := h
  induction p with
  | refl s => exact ⟨0, [], .refl s⟩
  | cons a _ ih => obtain ⟨n, es, p⟩ := ih; exact ⟨n + 1, _, .cons ⟨rfl, a.2⟩ p⟩

private theorem realize {g i s vs} (h : Core.Lir.Returns code H g i s vs) (k : List Lowered.Frame) :
    Reach code H (.running g i s k) (.reply vs k) := by
  induction h generalizing k with
  | finish hp hv => exact .step (.finish hp hv) .refl
  | apply hp hv pre rel br len _ ih =>
    exact .step (.apply hp hv pre rel) (.step (.select br len) (ih k))
  | call hp hv _ len _ inner outer =>
    exact .step (.call hp hv) ((inner _).trans (.step (.resume len) (outer k)))

private theorem split : ∀ n {g i s k es t},
    (lowered code H emit decode).Steps n (.running g i s k) es t →
    (Lowered.IllAt code H t ∨ ∃ vs, t = .reply vs []) →
    (Lowered.IllAt code H t ∧ Core.Lir.IllTyped code H g i s) ∨
      ∃ vs m es', m < n ∧ Core.Lir.Returns code H g i s vs ∧
        (lowered code H emit decode).Steps m (.reply vs k) es' t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro g i s k es t run goal
  cases run with
  | refl =>
    rcases goal with h | ⟨_, h⟩
    · have ⟨_, _, _, _, hp, hv, bad⟩ := h
      exact .inl ⟨h, .here hp hv bad⟩
    · cases h
  | @cons n _ _ _ _ _ a run =>
    rcases a with ⟨_, a⟩
    cases a with
    | finish hp hv => exact .inr ⟨_, n, _, Nat.lt_succ_self n, .finish hp hv, run⟩
    | apply hp hv pre rel =>
      cases run with
      | refl => rcases goal with h | ⟨_, h⟩ <;> cases h
      | @cons n _ _ _ _ _ a run =>
        rcases a with ⟨_, a⟩
        cases a with
        | select br len =>
        rcases ih n (by omega) run goal with ⟨h, bad⟩ | ⟨vs, m, _, lt, ret, rest⟩
        · exact .inl ⟨h, .apply hp hv pre rel br len bad⟩
        · exact .inr ⟨vs, m, _, by omega, .apply hp hv pre rel br len ret, rest⟩
    | call hp hv =>
      rcases ih n (by omega) run goal with ⟨h, bad⟩ | ⟨rets, m, _, lt, inner, rest⟩
      · exact .inl ⟨h, .callIn hp hv bad⟩
      · cases rest with
        | refl => rcases goal with h | ⟨_, h⟩ <;> cases h
        | @cons m _ _ _ _ _ a rest =>
          rcases a with ⟨_, a⟩
          cases a with
          | resume len =>
          rcases ih m (by omega) rest goal with ⟨h, bad⟩ | ⟨vs, l, _, lt', outer, rest⟩
          · exact .inl ⟨h, .callRet hp hv inner len bad⟩
          · exact .inr ⟨vs, l, _, by omega, .call hp hv inner len outer, rest⟩

/-- Finished small-step runs are exactly the big-step returns. -/
theorem lowered_returns {g i s} (r : R) :
    (∃ n es, (lowered code H emit decode).Completes n (.running g i s []) ⟨es, r⟩) ↔
      ∃ vs, Core.Lir.Returns code H g i s vs ∧ decode vs r := by
  constructor
  · rintro ⟨n, es, _, p, vs, rfl, d⟩
    rcases split n p (.inr ⟨vs, rfl⟩) with ⟨h, _⟩ | ⟨vs', m, _, _, ret, rest⟩
    · exact h.elim
    · cases rest with
      | refl => exact ⟨vs, ret, d⟩
      | cons a _ => rcases a with ⟨_, a⟩; cases a
  · rintro ⟨vs, h, d⟩
    obtain ⟨n, es, p⟩ := (realize h []).steps (emit := emit) (decode := decode)
    exact ⟨n, es, _, p, vs, rfl, d⟩

private theorem ill_reaches {g i s} (h : Core.Lir.IllTyped code H g i s)
    (k : List Lowered.Frame) :
    ∃ t, Reach code H (.running g i s k) t ∧ Lowered.IllAt code H t := by
  induction h generalizing k with
  | here hp hv bad => exact ⟨_, .refl, _, _, _, _, hp, hv, bad⟩
  | apply hp hv pre rel br len _ ih =>
    obtain ⟨t, p, bad⟩ := ih k
    exact ⟨t, .step (.apply hp hv pre rel) (.step (.select br len) p), bad⟩
  | callIn hp hv _ ih =>
    obtain ⟨t, p, bad⟩ := ih _
    exact ⟨t, .step (.call hp hv) p, bad⟩
  | callRet hp hv ret len _ ih =>
    obtain ⟨t, p, bad⟩ := ih k
    exact ⟨t, .step (.call hp hv) ((realize ret _).trans (.step (.resume len) p)), bad⟩

/-- `IllTyped` is reachability of an ill-typed application, at any call depth. -/
theorem lowered_ill {g i s} : Core.Lir.IllTyped code H g i s ↔
    ∃ n es t, (lowered code H emit decode).Steps n (.running g i s []) es t ∧
      Lowered.IllAt code H t := by
  constructor
  · intro h
    obtain ⟨t, p, bad⟩ := ill_reaches h []
    obtain ⟨n, es, p⟩ := p.steps (emit := emit) (decode := decode)
    exact ⟨n, es, t, p, bad⟩
  · rintro ⟨n, es, t, p, bad⟩
    rcases split n p (.inl bad) with ⟨_, h⟩ | ⟨vs, m, _, _, _, rest⟩
    · exact h
    · cases rest with
      | refl => exact bad.elim
      | cons a _ => rcases a with ⟨_, a⟩; cases a

end BigStep

/-! ## Lowered and Sierra in step -/

namespace Lowered

-- These five facts are private in `Core.Lir`.
private theorem read_related (g : Scope) (v : Env Refine.Value) (xs : List Nat) :
    Core.Lir.read (related g v) (names g xs) = v.get xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have here : related g v (bindName g x) = v.find? x := by simp [related, bindName]
    simp only [Core.Lir.read, names, Env.get, List.map_cons, List.mapM_cons] at ih ⊢
    rw [here, ih]

private theorem consume_related (g : Scope) (v : Env Refine.Value) (xs : List Nat) :
    consume (related g v) (names g xs) = related g (v.drop xs) := by
  funext x
  unfold consume related
  rw [Env.find?_drop]
  by_cases same : x = bindName g x.1
  · have mem : x ∈ names g xs ↔ x.1 ∈ xs := by
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact hy
      · intro h
        exact List.mem_map.mpr ⟨x.1,h,same.symm⟩
    simp only [ite_eq_left same]
    simp [mem]
  · simp [same]

private theorem replace_related (g : Scope) (v : Env Refine.Value) (x : Nat) (a : Refine.Value) :
    (fun y => if y = bindName g x then some a else related g v y) =
      related g (v.set x a) := by
  funext y
  unfold related
  rw [Env.find?_set]
  by_cases h : y.1 = x
  · subst x
    by_cases e : y = bindName g y.1
    · simp only [ite_eq_left e, ↓reduceIte]
    · simp only [ite_eq_right e]
  · have neq : y ≠ bindName g x := fun e => h (congrArg Prod.fst e)
    simp [h,neq]

private theorem assign_related (g : Scope) (v : Env Refine.Value) (xs : List Nat)
    (vs : List Refine.Value) :
    assign (related g v) (names g xs) vs = related g (v.setAll xs vs) := by
  induction xs generalizing v vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons a vs =>
      simp only [names, List.map_cons, assign, Env.setAll, replace_related]
      exact ih _ _

private theorem mapped_edge {l : Layout} {g : Scope} {edges : List (Nat × List Nat)}
    {b : Nat} {dst : Point} {xs : List Binder}
    (e : (edges.map fun r => (l.point r.1,names g r.2))[b]? = some (dst,xs)) :
    ∃ pc vars, edges[b]? = some (pc, vars) ∧ dst = l.point pc ∧ xs = names g vars := by
  rw [List.getElem?_map] at e
  cases h : edges[b]? with
  | none => simp [h] at e
  | some pair =>
    rcases pair with ⟨pc, vars⟩
    rw [h] at e
    cases e
    exact ⟨pc, vars, rfl, rfl, rfl⟩

/-- One suspended caller on both sides. -/
def Twin.Frame (l : Layout) (f : Lowered.Frame) (f' : SierraSteps.Frame) : Prop :=
  f = ⟨f.scope, l.point f'.pc, related f.scope f'.saved, names f.scope f'.results⟩

/-- All suspended callers. -/
inductive Twin.Stack (l : Layout) : List Lowered.Frame → List SierraSteps.Frame → Prop
  /-- None. -/
  | nil : Stack l [] []
  /-- The most recent caller and the rest. -/
  | cons {f f' k k'} : Twin.Frame l f f' → Stack l k k' → Stack l (f :: k) (f' :: k')

/-- Related configurations: same place, same values under the resolved names. -/
inductive Twin.Rel (l : Layout) : State → SierraSteps.State → Prop
  /-- Between instructions. -/
  | running {g i s pc V k k'} : i = l.point pc → s = related g V → Twin.Stack l k k' →
      Rel l (.running g i s k) (.running pc V k')
  /-- Routing the same result. -/
  | select {g edges brs b s V outs k k'} :
      edges = brs.map (fun e => (l.point e.1, names g e.2)) → s = related g V →
      Twin.Stack l k k' → Rel l (.select edges b g s outs k) (.select brs b V outs k')
  /-- Returning the same values. -/
  | reply {vs k k'} : Twin.Stack l k k' → Rel l (.reply vs k) (.reply vs k')

variable {l : Layout} {p : Nat → Option PStmt} {H : RunContext}

private theorem at_point {g pc} : resolve l p g (l.point pc) = match p pc with
    | some (.ret xs) => some (.finish (names g xs))
    | some (.invoke sem args edges) =>
        some (.apply sem (names g args) (edges.map fun e => (l.point e.1, names g e.2)))
    | some (.call entry ps args xs) =>
        some (.call (l.scope entry) (l.point entry) (names (l.scope entry) ps)
          (names g args) (names g xs) (l.point (pc + 1)))
    | none => none := rfl

theorem Twin.Rel.right {x y y'} (m : Twin.Rel l x y) (a : SierraSteps.Step p H y y') :
    ∃ x', Lowered.Step (resolve l p) H x x' ∧ Twin.Rel l x' y' := by
  cases m with
  | running hi hs st =>
    subst hi hs
    cases a with
    | ret hp hv =>
      exact ⟨_, .finish (by rw [at_point, hp]) (by rw [read_related, hv]), .reply st⟩
    | invoke hp hv pre rel =>
      exact ⟨_, .apply (by rw [at_point, hp]) (by rw [read_related, hv]) pre rel,
        .select rfl (consume_related ..) st⟩
    | call hp hv =>
      exact ⟨_, .call (by rw [at_point, hp]) (by rw [read_related, hv]),
        .running rfl (parameters_related ..) (.cons (by rw [Twin.Frame, consume_related]) st)⟩
  | select he hs st =>
    subst he hs
    cases a with
    | select br len =>
      exact ⟨_, .select (by rw [List.getElem?_map, br]; rfl) (by simpa [names] using len),
        .running rfl (assign_related ..) st⟩
  | reply st =>
    cases a with
    | resume len =>
      cases st with
      | cons h st =>
        rw [h]
        exact ⟨_, .resume (by simpa [names] using len), .running rfl (assign_related ..) st⟩

theorem Twin.Rel.left {x y x'} (m : Twin.Rel l x y) (a : Lowered.Step (resolve l p) H x x') :
    ∃ y', SierraSteps.Step p H y y' ∧ Twin.Rel l x' y' := by
  cases m with
  | running hi hs st =>
    subst hi hs
    cases a with
    | finish hp hv =>
      rw [at_point] at hp
      split at hp <;> cases hp
      rw [read_related] at hv
      exact ⟨_, .ret (by assumption) hv, .reply st⟩
    | apply hp hv pre rel =>
      rw [at_point] at hp
      split at hp <;> cases hp
      rw [read_related] at hv
      exact ⟨_, .invoke (by assumption) hv pre rel, .select rfl (consume_related ..) st⟩
    | call hp hv =>
      rw [at_point] at hp
      split at hp <;> cases hp
      rw [read_related] at hv
      exact ⟨_, .call (by assumption) hv,
        .running rfl (parameters_related ..) (.cons (by rw [Twin.Frame, consume_related]) st)⟩
  | select he hs st =>
    subst he hs
    cases a with
    | select br len =>
      obtain ⟨pc, vars, br', rfl, rfl⟩ := mapped_edge br
      exact ⟨_, .select br' (by simpa [names] using len), .running rfl (assign_related ..) st⟩
  | reply st =>
    cases a with
    | resume len =>
      cases st with
      | cons h st =>
        rw [h] at len ⊢
        exact ⟨_, .resume (by simpa [names] using len), .running rfl (assign_related ..) st⟩

theorem Twin.Rel.ill {x y} (m : Twin.Rel l x y) :
    IllAt (resolve l p) H x ↔ Simulation.IllAt p H y := by
  cases m with
  | running hi hs st =>
    subst hi hs
    constructor
    · rintro ⟨_, _, _, _, hp, hv, bad⟩
      rw [at_point] at hp
      split at hp <;> cases hp
      rw [read_related] at hv
      exact ⟨_, _, _, _, by assumption, hv, bad⟩
    · rintro ⟨_, _, _, _, hp, hv, bad⟩
      exact ⟨_, _, _, _, by rw [at_point, hp], by rw [read_related, hv], bad⟩
  | _ => exact Iff.rfl

theorem Twin.Rel.emit {x y x' y'} (m : Twin.Rel l x y) (m' : Twin.Rel l x' y')
    (ev : Events E) :
    ev.lowered (resolve l p) H x x' = ev.sierra p H y y' := by
  cases m with
  | running hi hs _ =>
    subst hi hs
    cases m' with
    | select =>
      simp only [Events.lowered, Events.sierra, at_point]
      cases h : p _ with
      | none => rfl
      | some st =>
        cases st with
        | invoke => simp only [read_related]; split <;> simp_all [Layout.point]
        | _ => rfl
    | _ => rfl
  | _ => cases m' <;> rfl

/-- **Every move in step**, for any layout, any primitive relations and any recursion depth. -/
theorem lockstep {ev : Events E} {decode : List Refine.Value → R → Prop} :
    Lockstep (lowered (resolve l p) H (ev.lowered (resolve l p) H) decode)
      (sierra p H (ev.sierra p H) decode) (Twin.Rel l) where
  final m := by
    constructor
    · rintro ⟨vs, rfl, d⟩; cases m with | reply st => cases st; exact ⟨vs, rfl, d⟩
    · rintro ⟨vs, rfl, d⟩; cases m with | reply st => cases st; exact ⟨vs, rfl, d⟩
  left := by
    rintro x y e x' m ⟨rfl, a⟩
    obtain ⟨y', a', m'⟩ := m.left a
    exact ⟨y', ⟨m.emit m' ev, a'⟩, m'⟩
  right := by
    rintro x y e y' m ⟨rfl, a⟩
    obtain ⟨x', a', m'⟩ := m.right a
    exact ⟨x', ⟨(m.emit m' ev).symm, a'⟩, m'⟩

/-- `Core.Lir.forward` and `Core.Lir.backward`, obtained from the step relation. -/
theorem returns_iff {g : Scope} {pc : Nat} {V : Env Refine.Value} {vs : List Refine.Value} :
    Core.Lir.Returns (resolve l p) H g (l.point pc) (related g V) vs ↔
      Refine.Returns p H pc V vs := by
  let ev : Events Empty := fun _ _ _ _ _ => []
  have step := lockstep (l := l) (p := p) (H := H) (ev := ev) (decode := Eq)
  have m : Twin.Rel l (.running g (l.point pc) (related g V) []) (.running pc V []) :=
    .running rfl rfl .nil
  have a := lowered_returns (code := resolve l p) (H := H) (g := g) (i := l.point pc)
    (s := related g V) (emit := ev.lowered (resolve l p) H) (decode := Eq) vs
  have b := sierra_returns (P := p) (H := H) (i := pc) (V := V) (emit := ev.sierra p H)
    (decode := Eq) vs
  simp only [exists_eq_right] at a b
  rw [← a, ← b]
  constructor
  · rintro ⟨n, es, run⟩; obtain ⟨j, run⟩ := step.completes m run; exact ⟨j, es, run⟩
  · rintro ⟨n, es, run⟩; obtain ⟨j, run⟩ := step.flip.completes m run; exact ⟨j, es, run⟩

/-- `Core.Lir.forward_ill` and `Core.Lir.backward_ill`, obtained from the step relation. -/
theorem ill_iff {g : Scope} {pc : Nat} {V : Env Refine.Value} :
    Core.Lir.IllTyped (resolve l p) H g (l.point pc) (related g V) ↔
      Refine.IllTyped p H pc V := by
  let ev : Events Empty := fun _ _ _ _ _ => []
  have step := lockstep (l := l) (p := p) (H := H) (ev := ev) (decode := Eq)
  have m : Twin.Rel l (.running g (l.point pc) (related g V) []) (.running pc V []) :=
    .running rfl rfl .nil
  rw [lowered_ill (emit := ev.lowered (resolve l p) H) (decode := Eq),
    sierra_ill (emit := ev.sierra p H) (decode := Eq)]
  constructor
  · rintro ⟨n, es, t, run, bad⟩
    obtain ⟨u, run, m⟩ := step.steps run m
    exact ⟨n, es, u, run, m.ill.mp bad⟩
  · rintro ⟨n, es, t, run, bad⟩
    obtain ⟨u, run, m⟩ := step.flip.steps run m
    exact ⟨n, es, u, run, m.ill.mpr bad⟩

end Lowered

/-! ## The pass -/

variable {P Q I E R : Type}

/-- An invocation: entry statement, parameter variables and arguments. -/
abbrev Entry := Nat × List Nat × List Refine.Value

/-- **A resolved layout and its Sierra program have the same meaning.** The premise `image` says
that the Lowered code was resolved from exactly the statements of the target. A checker
establishes it. The invocation, the prover's context, events and outcomes are shared. -/
theorem lowered_twin {legal : P → Prop} {legal' : Q → Prop} {code : P → Code}
    {code' : Q → Nat → Option PStmt} {layout : P → Layout}
    {entry : P → I → Option Entry} {entry' : Q → I → Option Entry}
    {enforced reference : I → RunContext → Prop} {sub : ∀ {i H}, reference i H → enforced i H}
    {ev : Events E} {decode : RunContext → List Refine.Value → R → Prop} {p : P} {q : Q}
    (image : code p = resolve (layout p) (code' q)) (invoked : entry p = entry' q) :
    Twin
      (loweredMachine legal code (fun p i => (entry p i).map fun e =>
          let g := (layout p).scope e.1
          (g, (layout p).point e.1, parameters (names g e.2.1) e.2.2))
        (fun _ => enforced) (fun _ => reference) sub (fun p => ev.lowered (code p))
        fun _ => decode)
      (sierraMachine legal' code'
        (fun q i => (entry' q i).map fun e => (e.1, Env.ofList e.2.1 e.2.2))
        (fun _ => enforced) (fun _ => reference) sub (fun q => ev.sierra (code' q)) fun _ => decode)
      p q (fun _ v w => v = w) (fun _ _ _ => Lowered.Twin.Rel (layout p)) where
  accepts_left _ v h := ⟨v, h, rfl⟩
  accepts_right _ w h := ⟨w, h, rfl⟩
  honest_left _ v h := ⟨v, h, rfl⟩
  honest_right _ w h := ⟨w, h, rfl⟩
  start_left := by
    rintro i v w x rfl ⟨_, h', rfl⟩
    obtain ⟨e, h, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨_, ⟨_, by simp only [← invoked, h, Option.map_some]; rfl, rfl⟩,
      .running rfl (parameters_related ..) .nil⟩
  start_right := by
    rintro i v w y rfl ⟨_, h', rfl⟩
    obtain ⟨e, h, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨_, ⟨_, by simp only [invoked, h, Option.map_some]; rfl, rfl⟩,
      .running rfl (parameters_related ..) .nil⟩
  step := by
    rintro i v w rfl
    show Lockstep (lowered (code p) v (ev.lowered (code p) v) (decode v)) _ _
    rw [image]
    exact Lowered.lockstep

end HairyCairoSpec.Simulation
