import HairyCairoSpec.Improve.Shapes

/-!
# Equations between operations

An optimization rule says that an operation has a known outcome because of what ran before it, such
as `(a - b) + b = a` after a subtraction without borrow. `Equation` is such a statement together
with its proof. `Equation.move` lets one program run the operation alone where the statement
applies. The checker takes a list of equations (`Graph.accepts`), and its theorem holds for every
list, so a new equation needs its own proof and nothing else.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd

/-! ## Parts of names -/

/-- The second expression is the first one or a part of it. -/
def Ex.has : Ex → Ex → Bool
  | .cons x y, e => .cons x y = e || x.has e || y.has e
  | .app h n j x, e => .app h n j x = e || x.has e
  | x, e => x = e

theorem Ex.has_eval {o : Others} {φ : Nat → Val} {e : Ex} : ∀ {x : Ex} {v : Val},
    x.has e = true → x.eval o φ = some v → ∃ w, e.eval o φ = some w
  | .cls _, _, h, ev | .lit _, _, h, ev | .nil, _, h, ev => by
    simp only [has, decide_eq_true_eq] at h; exact ⟨_, h ▸ ev⟩
  | .cons x y, _, h, ev => by
    simp only [has, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | h) | h
    · exact ⟨_, ev⟩
    · obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp ev
      exact has_eval h ha
    · obtain ⟨a, _, ev⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp ev
      exact has_eval h hb
  | .app .., _, h, ev => by
    simp only [has, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact ⟨_, ev⟩
    · obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp ev
      exact has_eval h ha

theorem Ex.has_under {n : Nat} {e : Ex} : ∀ {x : Ex}, x.has e = true → x.under n = true →
    e.under n = true
  | .cls _, h, u | .lit _, h, u | .nil, h, u => by
    simp only [has, decide_eq_true_eq] at h; exact h ▸ u
  | .cons x y, h, u => by
    simp only [has, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | h) | h
    · exact u
    · simp only [under, Bool.and_eq_true] at u; exact has_under h u.1
    · simp only [under, Bool.and_eq_true] at u; exact has_under h u.2
  | .app .., h, u => by
    simp only [has, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact u
    · exact has_under h u

theorem Ex.pair_under {n : Nat} {x y : Ex} (h : x.under n = true) (g : y.under n = true) :
    (x.pair y).under n = true := by
  unfold pair; split
  · rfl
  · simp only [under, h, g, Bool.and_self]

theorem Ex.apply_under {n k j : Nat} {h : Head} {x : Ex} (u : x.under n = true) :
    (Ex.apply h k j x).under n = true := by
  unfold apply; split
  · rfl
  · exact u

theorem Ex.subst_under {n : Nat} {f : Nat → Option Ex} (small : ∀ c d, f c = some d → d.under n = true) :
    ∀ {e e' : Ex}, e.subst f = some e' → e'.under n = true
  | .cls c, _, h => small c _ h
  | .lit _, _, h | .nil, _, h => by cases h; rfl
  | .cons x y, _, h => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact pair_under (subst_under small ha) (subst_under small hb)
  | .app .., _, h => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    exact apply_under (subst_under small ha)

/-- If every expression that was put in has the value of its class, the result has the same value. -/
theorem Ex.eval_subst {o : Others} {φ ψ : Nat → Val} {f : Nat → Option Ex}
    (same : ∀ c d, f c = some d → d.eval o φ = some (ψ c)) :
    ∀ {e e' : Ex} {v : Val}, e.subst f = some e' → e.eval o ψ = some v → e'.eval o φ = some v
  | .cls c, _, _, h, ev => by cases ev; exact same c _ h
  | .lit _, _, _, h, ev | .nil, _, _, h, ev => by cases h; exact ev
  | .cons x y, _, _, h, ev => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u, hu, ev⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ev
    rw [pair_eval]
    simp [eval_subst same ha hu, eval_subst same hb hw]
  | .app .., _, _, h, ev => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u, hu, ev⟩ := Option.bind_eq_some_iff.mp ev
    rw [apply_eval]
    simp only [eval, eval_subst same ha hu]
    exact ev

/-! ## The statement -/

/-- Where the operations in `known` ran with the branches that they name and the operands of `op`
are `args`, the operation runs, takes `branch` and gives `results`. The classes stand for any values.
Builtin cursors do not occur. -/
def Follows (op : Op) (known args : List Ex) (branch : Nat) (results : List Ex) : Prop :=
  ∀ (o : Others) (ψ : Nat → Val) (vs : List Val), (∀ e ∈ known, ∃ v, e.eval o ψ = some v) →
    args.map (·.eval o ψ) = vs.map some →
    ∃ ys, op.run (.replicate op.cursors .token ++ vs) =
        some (branch, .replicate op.cursors .token ++ ys) ∧ results.map (·.eval o ψ) = ys.map some

/-- A proved equation. One without a proof cannot be written down. -/
structure Equation where
  /-- The operation whose outcome is known. -/
  op : Op
  /-- Earlier results that have to be there. -/
  known : List Ex := []
  /-- Its operands after the cursors. -/
  args : List Ex
  /-- The branch that it takes. -/
  branch : Nat
  /-- Its results after the cursors. -/
  results : List Ex
  /-- The proof. -/
  sound : Follows op known args branch results
  /-- The prover has no choice. -/
  settled : op.settled = true := by rfl

/-! ## The move -/

/-- A live value records that this operation ran with this branch. -/
def Names.ran (ns : Names) : Ex → Bool
  | .app h n j x => j < n && ns.any (·.2.knows h n x)
  | _ => false

variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

theorem Names.ran_sound {e : Ex} (hold : ns.Hold o φ) (h : ns.ran e = true) :
    ∃ v, e.eval o φ = some v := by
  unfold ran at h; split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨lt, h⟩ := h
    obtain ⟨x, m, k⟩ := List.any_eq_true.mp h
    obtain ⟨a, ys, ha, hy, len⟩ := Ex.knows_sound k (hold x m)
    rw [← len] at lt
    exact ⟨_, by simp only [Ex.eval, ha, Option.bind_some, hy, len, ite_true]
                 exact List.getElem?_eq_getElem lt⟩
  · cases h

/-- Put expressions for the classes of all. -/
def Ex.substAll (f : Nat → Option Ex) (es : List Ex) : Option (List Ex) := es.mapM (·.subst f)

/-- What the classes of an equation stand for at operands with these names. Only a proposal. -/
def Equation.holes (q : Equation) (args : List Ex) : List (Nat × Ex) :=
  (q.args.zip args).foldl (fun μ x => x.1.unify μ x.2) []

/-- The branch and the results of an operation on the classes `cs`, if the equation applies. -/
def Equation.outcome (q : Equation) (d : Decl) (cs : List Nat) (ns : Names) : Option (Nat × List Ex) :=
  let args := (cs.drop q.op.cursors).map ns.of
  let μ := q.holes args
  if d = .known q.op ∧ q.op.cursors ≤ cs.length ∧ Ex.substAll (μ.lookup ·) q.args = some args ∧
      (μ.all fun x => args.any (·.has x.2)) ∧
      q.known.all fun e => ((e.subst (μ.lookup ·)).map ns.ran).getD false then
    (Ex.substAll (μ.lookup ·) q.results).map (q.branch, ·)
  else none

/-- The first equation that applies, as in `Decl.move`. -/
def Decl.follow (eqs : List Equation) (d : Decl) (cs : List Nat) (ns : Names) (fresh : Nat) :
    Option (Nat × List Nat × Names × Facts) :=
  eqs.findSome? fun q => (q.outcome d cs ns).map fun r =>
    let new := ns.place fresh r.2
    (r.1, cs.take q.op.cursors ++ new.1, new.2, [])

private theorem substAll_iff {f : Nat → Option Ex} : ∀ {es es' : List Ex},
    Ex.substAll f es = some es' ↔ es.map (·.subst f) = es'.map some
  | [], [] | [], _ :: _ => by simp [Ex.substAll]
  | e :: es, es' => by
    simp only [Ex.substAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      List.map_cons]
    constructor
    · rintro ⟨a, ha, bs, hb, h⟩
      cases h
      simp only [List.map_cons, ha, (substAll_iff (f := f) (es := es)).mp hb]
    · intro h
      match es', h with
      | a :: bs, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨a, h.1, bs, substAll_iff.mpr h.2, rfl⟩

private theorem mapped {α : Type} {f g : Ex → Option α} {s : Ex → Option Ex} (vs : List α)
    (each : ∀ e e' v, s e = some e' → g e' = some v → f e = some v) :
    ∀ {es es' : List Ex}, es.map s = es'.map some → es'.map g = vs.map some →
      es.map f = vs.map some := by
  induction vs with
  | nil =>
    intro es es' h k
    have : es' = [] := by simpa using k
    subst this
    have : es = [] := by simpa using h
    subst this; rfl
  | cons v vs ih =>
    intro es es' h k
    cases es' with
    | nil => cases k
    | cons e' es' => cases es with
      | nil => cases h
      | cons e es =>
        simp only [List.map_cons, List.cons.injEq] at h k ⊢
        exact ⟨each _ _ _ h.1 k.1, ih h.2 k.2⟩

private theorem forward {f g : Ex → Option Val} {s : Ex → Option Ex}
    (each : ∀ e e' v, s e = some e' → f e = some v → g e' = some v) :
    ∀ {es es' : List Ex} {vs : List Val}, es.map s = es'.map some → es.map f = vs.map some →
      es'.map g = vs.map some
  | [], [], [], _, _ => rfl
  | e :: es, e' :: es', v :: vs, h, k => by
    simp only [List.map_cons, List.cons.injEq] at h k ⊢
    exact ⟨each _ _ _ h.1 k.1, forward each h.2 k.2⟩

/-- **The operation runs alone and gives values that are known.** -/
theorem Equation.outcome_sound {q : Equation} {d : Decl} {lib : Nat} {cs : List Nat}
    {r : Nat × List Ex} (hd : decl lib = some d) (h : q.outcome d cs ns = some r)
    (hold : ns.Hold o φ) (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act ys, model o decl lib = some act ∧
      act.Gives (cs.map φ) r.1 ((cs.take q.op.cursors).map φ ++ ys) ∧
      r.2.map (·.eval o φ) = ys.map some ∧ ∀ e ∈ r.2, e.under fresh = true := by
  unfold outcome at h
  simp only at h
  generalize hargs : (cs.drop q.op.cursors).map ns.of = args at h
  generalize q.holes args = μ at h
  split at h
  case isFalse => cases h
  rename_i ok
  obtain ⟨rfl, le, hsub, hall, hgiven⟩ := ok
  obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
  have argEval : args.map (·.eval o φ) = ((cs.drop q.op.cursors).map φ).map some := by
    rw [← hargs, List.map_map, List.map_map]
    exact List.map_congr_left fun c _ => Names.of_eval hold c
  have argUnder : ∀ e ∈ args, e.under fresh = true := by
    intro e m
    rw [← hargs] at m
    obtain ⟨c, mc, rfl⟩ := List.mem_map.mp m
    exact Names.of_under below (small c (List.mem_of_mem_drop mc))
  let ψ (c : Nat) : Val := ((μ.lookup c).bind (·.eval o φ)).getD .token
  -- What is put in for a class is a part of an operand, so it has a value.
  have hole c e (hc : μ.lookup c = some e) : ∃ x ∈ args, x.has e = true := by
    have m : (c, e) ∈ μ := by
      obtain ⟨l1, l2, k, _⟩ := List.lookup_eq_some_iff.mp hc
      rw [k]; simp
    obtain ⟨x, mx, hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall _ m)
    exact ⟨x, mx, hx⟩
  have value c e (hc : μ.lookup c = some e) : e.eval o φ = some (ψ c) := by
    obtain ⟨x, mx, hx⟩ := hole c e hc
    obtain ⟨v, _, hv⟩ : ∃ v ∈ (cs.drop q.op.cursors).map φ, x.eval o φ = some v := by
      have : x.eval o φ ∈ args.map (·.eval o φ) := List.mem_map.mpr ⟨x, mx, rfl⟩
      rw [argEval] at this
      obtain ⟨v, mv, e⟩ := List.mem_map.mp this
      exact ⟨v, mv, e.symm⟩
    obtain ⟨w, hw⟩ := Ex.has_eval hx hv
    simp only [ψ, hc, Option.bind_some, hw, Option.getD_some]
  have back {e e' : Ex} {v : Val} (hs : e.subst (μ.lookup ·) = some e') (ev : e'.eval o φ = some v) :
      e.eval o ψ = some v :=
    Ex.subst_eval (fun c d v hc hv => Option.some.inj ((value c d hc).symm.trans hv)) hs ev
  obtain ⟨ys, run, res⟩ := q.sound o ψ ((cs.drop q.op.cursors).map φ)
    (fun e m => by
      have := List.all_eq_true.mp hgiven e m
      cases hs : e.subst (μ.lookup ·) with
      | none => simp [hs] at this
      | some e' =>
        simp only [hs, Option.map_some, Option.getD_some] at this
        obtain ⟨v, hv⟩ := Names.ran_sound hold this
        exact ⟨v, back hs hv⟩)
    (mapped _ (fun _ _ _ hs ev => back hs ev) (substAll_iff.mp hsub) argEval)
  obtain ⟨zs, eq, ran⟩ := Op.cursors_run q.settled (List.length_replicate ..)
    (pre' := (cs.take q.op.cursors).map φ) (by simp [le]) run
  cases List.append_cancel_left eq
  rw [← List.map_append, List.take_append_drop] at ran
  refine ⟨q.op.act, ys, by simp only [model, hd], ?_, ?_, ?_⟩
  · rw [Op.settled_act q.settled]
    exact ⟨ran, fun b outs g => by cases ran.symm.trans g; exact ⟨rfl, rfl⟩⟩
  · exact forward (fun _ _ _ hs ev => Ex.eval_subst value hs ev) (substAll_iff.mp hes) res
  · intro e m
    have : some e ∈ es.map some := List.mem_map.mpr ⟨e, m, rfl⟩
    rw [← substAll_iff.mp hes] at this
    obtain ⟨e0, _, hs⟩ := List.mem_map.mp this
    exact Ex.subst_under (fun c d hc => by
      obtain ⟨x, mx, hx⟩ := hole c d hc
      exact Ex.has_under hx (argUnder x mx)) hs

/-- **A move of one program is possible and gives values that are known**, by an equation. -/
theorem Decl.follow_sound {eqs : List Equation} {d : Decl} {lib b : Nat} {cs rs : List Nat}
    {new : Names} {more : Facts} (hd : decl lib = some d)
    (h : d.follow eqs cs ns fresh = some (b, rs, new, more)) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act outs ψ, model o decl lib = some act ∧ act.Gives (cs.map φ) b outs ∧ rs.map ψ = outs ∧
      (∀ c < fresh, ψ c = φ c) ∧ new.Hold o ψ ∧ more.Hold ψ := by
  obtain ⟨q, _, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  obtain ⟨act, ys, hact, gives, ev, under⟩ := q.outcome_sound hd hr hold small below
  obtain ⟨res, names⟩ := Names.place_sound hold below under ev
  refine ⟨act, _, extend φ fresh ys, hact, gives, ?_, fun c lt => extend_old lt, names, Facts.hold_nil⟩
  rw [List.map_append, res]
  congr 1
  exact List.map_congr_left fun c m => extend_old (small c (List.mem_of_mem_take m))

/-- A move of one program: `Decl.move`, or by one of the equations. -/
def Decl.moves (eqs : List Equation) (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fs : Facts)
    (fresh : Nat) (widths : List Nat) : Option (Nat × List Nat × Names × Facts) :=
  (d.move lib cs ns fs fresh widths).or (d.follow eqs cs ns fresh)

/-- **Each of these moves is possible and gives values that are known**, for every list of equations. -/
theorem Decl.moves_sound {eqs : List Equation} {d : Decl} {lib b : Nat} {cs rs widths : List Nat}
    {new : Names} {fs more : Facts} (hd : decl lib = some d)
    (h : d.moves eqs lib cs ns fs fresh widths = some (b, rs, new, more))
    (hold : ns.Hold o φ) (facts : fs.Hold φ)
    (belowFs : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act outs ψ, model o decl lib = some act ∧ act.Gives (cs.map φ) b outs ∧ rs.map ψ = outs ∧
      (∀ c < fresh, ψ c = φ c) ∧ new.Hold o ψ ∧ more.Hold ψ := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact d.move_sound hd h hold facts belowFs small below
  · exact d.follow_sound hd h hold small below

end HairyCairoSpec.Improve
