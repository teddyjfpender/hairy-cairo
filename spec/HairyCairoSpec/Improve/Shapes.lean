import HairyCairoSpec.Improve.Names

/-!
# Values with a known shape

A name can say which struct or which variant a value is. One program may then take the struct
apart, match on the variant or negate a boolean alone: the operation succeeds, and each of its
results has a name. `Decl.choose` lists these moves. `Decl.forms` is where a shape comes from when
both programs take an unknown value apart together.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd

variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

/-! ## Shapes -/

/-- The parts of a struct with `n` members. -/
def Ex.parts : Nat → Ex → Option (List Ex)
  | 0, .nil | 0, .lit .nil => some []
  | n + 1, .cons x y => (y.parts n).map (x :: ·)
  | n + 1, .lit (.cons a b) => ((Ex.lit b).parts n).map (.lit a :: ·)
  | _, _ => none

theorem Ex.parts_sound : ∀ {n : Nat} {e : Ex} {es : List Ex} {v : Val}, e.parts n = some es →
    e.eval o φ = some v → ∃ vs, v.members n = some vs ∧ es.map (·.eval o φ) = vs.map some
  | 0, e, es, v, h, ev => by
    unfold parts at h
    split at h
    all_goals first | omega | (cases h; done) | (cases h; cases ev; exact ⟨[], rfl, rfl⟩)
  | n + 1, e, es, v, h, ev => by
    unfold parts at h
    split at h
    · cases ‹_ + 1 = 0›
    · cases ‹_ + 1 = 0›
    · rename_i m x y eq
      cases eq
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, ha, ev⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ev
      obtain ⟨vs, hv, eq⟩ := parts_sound hy hb
      exact ⟨a :: vs, by simp [Val.members, hv], by simp only [List.map_cons, ha, eq]⟩
    · rename_i m a b eq
      cases eq
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      cases ev
      obtain ⟨vs, hv, eq⟩ := parts_sound hy (e := .lit b) rfl
      exact ⟨a :: vs, by simp [Val.members, hv], by simp only [List.map_cons, eq, eval]⟩
    · cases h

theorem Ex.parts_under {k : Nat} : ∀ {n : Nat} {e : Ex} {es : List Ex}, e.parts n = some es →
    e.under k = true → ∀ x ∈ es, x.under k = true
  | 0, e, es, h, _ => by
    unfold parts at h
    split at h
    all_goals first | omega | (cases h; done) | (cases h; nofun)
  | n + 1, e, es, h, u => by
    unfold parts at h
    split at h
    · cases ‹_ + 1 = 0›
    · cases ‹_ + 1 = 0›
    · rename_i m x y eq
      cases eq
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [under, Bool.and_eq_true] at u
      intro z mz
      rcases List.mem_cons.mp mz with rfl | mz
      · exact u.1
      · exact parts_under hy u.2 z mz
    · rename_i m a b eq
      cases eq
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      intro z mz
      rcases List.mem_cons.mp mz with rfl | mz
      · rfl
      · exact parts_under hy rfl z mz
    · cases h

/-- The index and the value of a variant. -/
def Ex.variant : Ex → Option (Nat × Ex)
  | .lit (.variant i v) => some (i, .lit v)
  | .app (.known (.init i)) 1 0 x => match x.parts 1 with
    | some [e] => some (i, e)
    | _ => none
  | _ => none

theorem Val.members_list : ∀ {n : Nat} {v : Val} {vs : List Val}, v.members n = some vs →
    v = .list vs ∧ vs.length = n
  | 0, v, vs, h => by
    unfold members at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases ‹0 = _ + 1›
    · cases h
  | n + 1, v, vs, h => by
    unfold members at h; split at h
    · cases ‹_ + 1 = 0›
    · rename_i m x xs eq
      cases eq
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, len⟩ := members_list hy
      exact ⟨rfl, by simp [len]⟩
    · cases h

theorem Ex.variant_sound {e e' : Ex} {i : Nat} {v : Val} (h : e.variant = some (i, e'))
    (ev : e.eval o φ = some v) : ∃ w, v = .variant i w ∧ e'.eval o φ = some w := by
  unfold variant at h
  split at h
  · cases h; cases ev; exact ⟨_, rfl, rfl⟩
  · rename_i j x
    split at h
    · rename_i y hp
      cases h
      obtain ⟨a, ha, ev⟩ := Option.bind_eq_some_iff.mp ev
      obtain ⟨vs, hv, eq⟩ := parts_sound hp ha
      obtain ⟨rfl, _⟩ := Val.members_list hv
      match vs, eq with
      | [w], eq =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
        rw [Val.items_list] at ev
        cases ev
        exact ⟨w, rfl, eq⟩
    · cases h
  · cases h

theorem Ex.variant_under {k : Nat} {e e' : Ex} {i : Nat} (h : e.variant = some (i, e'))
    (u : e.under k = true) : e'.under k = true := by
  unfold variant at h
  split at h
  · cases h; rfl
  · split at h
    · rename_i hp
      cases h
      exact parts_under hp u _ (by simp)
    · cases h
  · cases h

/-! ## Moves of one program -/

/-- The first name of the class of which `f` makes something. -/
def Names.seek {α : Type} (ns : Names) (c : Nat) (f : Ex → Option α) : Option α :=
  ns.findSome? fun x => if x.1 = c then f x.2 else none

theorem Names.seek_sound {α : Type} {c : Nat} {f : Ex → Option α} {a : α}
    (h : ns.seek c f = some a) : ∃ e, (c, e) ∈ ns ∧ f e = some a := by
  obtain ⟨⟨d, e⟩, m, h⟩ := List.exists_of_findSome?_eq_some h
  simp only at h
  split at h
  · rename_i eq; subst eq; exact ⟨e, m, by assumption⟩
  · cases h

/-- The branch that an operation takes on values of a known shape, and its results. -/
def Decl.choose (d : Decl) (cs : List Nat) (ns : Names) : Option (Nat × List Ex) :=
  match d, cs with
  | .known (.split k), [c] => (ns.seek c (·.parts k)).map (0, ·)
  | .known (.pick k), [c] => (ns.seek c (·.variant)).bind fun r =>
    if r.1 < k then some (r.1, [r.2]) else none
  | .known .not, [c] => (ns.seek c (·.variant)).bind fun r =>
    if r.1 < 2 then some (0, [r.2.wrap (1 - r.1)]) else none
  | .known (.init i), [c] => some (0, [(ns.of c).wrap i])
  | _, _ => none

theorem Names.of_under (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) {c : Nat}
    (small : c < fresh) : (ns.of c).under fresh = true := by
  unfold Names.of; split
  · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
  · simpa [Ex.under] using small

theorem Decl.choose_sound {d : Decl} {lib b : Nat} {cs : List Nat} {es : List Ex}
    (hd : decl lib = some d) (h : d.choose cs ns = some (b, es)) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    (∃ act vs, model o decl lib = some act ∧ act.Gives (cs.map φ) b vs ∧
      es.map (·.eval o φ) = vs.map some) ∧ ∀ e ∈ es, e.under fresh = true := by
  have gives {op : Op} (e : d = .known op) (a : op.act = .pure op.accept op.run Op.run_accept)
      (same : op.accept = fun vs b outs => op.run vs = some (b, outs)) {vs : List Val}
      (run : op.run (cs.map φ) = some (b, vs)) :
      ∃ act, model o decl lib = some act ∧ act.Gives (cs.map φ) b vs := by
    refine ⟨op.act, by simp [model, hd, e], ?_⟩
    rw [a]
    refine ⟨run, fun b' outs g => ?_⟩
    rw [same] at g
    cases run.symm.trans g; exact ⟨rfl, rfl⟩
  unfold choose at h
  split at h
  · rename_i k c
    obtain ⟨es', hs, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨e, m, hp⟩ := Names.seek_sound hs
    obtain ⟨vs, hv, eq⟩ := Ex.parts_sound hp (hold _ m)
    obtain ⟨act, ha, g⟩ := gives rfl rfl rfl (vs := vs) (by simp [Op.run, hv])
    exact ⟨⟨act, vs, ha, g, eq⟩, Ex.parts_under hp (below _ m).2⟩
  · rename_i k c
    obtain ⟨⟨i, e'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split at h
    · rename_i lt
      cases h
      obtain ⟨e, m, hp⟩ := Names.seek_sound hs
      obtain ⟨w, hv, ev⟩ := Ex.variant_sound hp (hold _ m)
      simp only at hv
      obtain ⟨act, ha, g⟩ := gives rfl rfl rfl (vs := [w]) (by simp [Op.run, hv, lt])
      exact ⟨⟨act, _, ha, g, by simp [ev]⟩, by simpa using Ex.variant_under hp (below _ m).2⟩
    · cases h
  · rename_i c
    obtain ⟨⟨i, e'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only at h
    split at h
    · rename_i lt
      cases h
      obtain ⟨e, m, hp⟩ := Names.seek_sound hs
      obtain ⟨w, hv, ev⟩ := Ex.variant_sound hp (hold _ m)
      simp only at hv
      obtain ⟨act, ha, g⟩ := gives rfl rfl rfl (vs := [.variant (1 - i) w]) (by
        match i, lt with
        | 0, _ | 1, _ => simp [Op.run, hv])
      exact ⟨⟨act, _, ha, g, by simp [Ex.wrap_eval ev]⟩,
        by simpa using Ex.wrap_under (Ex.variant_under hp (below _ m).2)⟩
    · cases h
  · rename_i i c
    cases h
    obtain ⟨act, ha, g⟩ := gives rfl rfl rfl (vs := [.variant i (φ c)]) (by simp [Op.run])
    exact ⟨⟨act, _, ha, g, by simp [Ex.wrap_eval (Names.of_eval hold c)]⟩,
      by simpa using Ex.wrap_under (Names.of_under below (small c (by simp)))⟩
  · cases h

/-- Classes for values with these names. A value without a class gets a new one from `fresh`. -/
def Names.place (ns : Names) (fresh : Nat) (es : List Ex) : List Nat × Names :=
  (es.zipIdx.map fun x => ns.class (fresh + x.2) x.1,
    es.zipIdx.flatMap fun x => Names.new (fresh + x.2) x.1)

theorem Names.place_sound {es : List Ex} {vs : List Val} (hold : ns.Hold o φ)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    (under : ∀ e ∈ es, e.under fresh = true) (ev : es.map (·.eval o φ) = vs.map some) :
    (ns.place fresh es).1.map (extend φ fresh vs) = vs ∧
      (ns.place fresh es).2.Hold o (extend φ fresh vs) := by
  have len : es.length = vs.length := by simpa using congrArg List.length ev
  have value {e : Ex} {j : Nat} (h : es[j]? = some e) : ∃ v, vs[j]? = some v ∧ e.eval o φ = some v := by
    have := congrArg (·[j]?) ev
    simp only [List.getElem?_map, h, Option.map_some] at this
    obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp this.symm
    exact ⟨v, hv, eq.symm⟩
  constructor
  · refine List.ext_getElem? fun j => ?_
    simp only [place, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
    cases h : es[j]? with
    | none =>
      rw [List.getElem?_eq_none (len ▸ List.getElem?_eq_none_iff.mp h)]; rfl
    | some e =>
      obtain ⟨v, hv, ev⟩ := value h
      simp only [Option.map_some, Function.comp, hv, Option.some.injEq, Nat.zero_add]
      rcases Names.class_cases hold (fresh + j) below (under e (List.mem_of_getElem? h)) ev with
        e | ⟨lt, e⟩
      · rw [e, extend_new hv]
      · rw [extend_old lt, e]
  · intro x m
    obtain ⟨⟨e, j⟩, me, m⟩ := List.mem_flatMap.mp m
    have h := List.mk_mem_zipIdx_iff_getElem?.mp me
    obtain ⟨v, hv, ev⟩ := value h
    exact Names.new_hold (by
      rw [Ex.eval_congr (fun c lt => extend_old lt) (under e (List.mem_of_getElem? h)), ev,
        extend_new hv]) x m

/-! ## Where shapes come from -/

/-- After both programs took apart the same value: it consists of the results. The parts are named
by the value, so the shape outlives them. -/
def Decl.forms (d : Decl) (cs : List Nat) (ns : Names) (b fresh : Nat) : Names :=
  match d, cs with
  | .known (.split n), [c] => Names.new c
      (.list ((List.range n).map fun j => .app (.known (.split n)) n j (.list [ns.of c])))
  | .known (.pick _), [c] =>
    let inner := Ex.app .payload 1 0 (.list [ns.of c])
    Names.new fresh inner ++ Names.new c (inner.wrap b)
  | _, _ => []

theorem Decl.forms_sound {d : Decl} {lib b : Nat} {cs : List Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    {outs : List Val} (may : May act (cs.map φ) b outs) :
    (d.forms cs ns b fresh).Hold o (extend φ fresh outs) := by
  obtain ⟨m, _, _, _, _, _, _, does⟩ := may
  have shown {op : Op} (e : d = .known op) (a : op.act = .pure op.accept op.run Op.run_accept)
      (same : op.accept = fun vs b outs => op.run vs = some (b, outs)) :
      op.run (cs.map φ) = some (b, outs) := by
    subst e
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    rw [a] at does
    cases does with
    | pure g =>
      split at g
      · exact g
      · rw [same] at g; exact g
  unfold forms
  split
  · rename_i n c
    have run := shown rfl rfl rfl
    have lt := small c (by simp)
    simp only [Op.run, List.map_cons, List.map_nil, Option.map_eq_some_iff, Prod.mk.injEq] at run
    obtain ⟨vs, hv, rfl, rfl⟩ := run
    obtain ⟨eq, len⟩ := Val.members_list hv
    have arg : (Ex.list [ns.of c]).eval o φ = some (.list [φ c]) :=
      Ex.list_eval (by simp [Names.of_eval hold c])
    have parts : ((List.range n).map fun j => Ex.app (.known (.split n)) n j (.list [ns.of c])).map
        (·.eval o φ) = vs.map some := by
      refine List.ext_getElem? fun j => ?_
      simp only [List.getElem?_map, List.map_map]
      by_cases h : j < n
      · rw [List.getElem?_range h, List.getElem?_eq_getElem (len ▸ h)]
        simp [Ex.eval, arg, Val.items_list, Head.compute, Op.run, hv, len]
      · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]; rfl
    refine Names.new_hold ?_
    rw [Ex.eval_congr (fun c lt => extend_old lt), Ex.list_eval parts, extend_old lt, eq]
    refine Ex.list_under fun e me => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp me
    exact Ex.list_under (es := [_]) (by simpa using Names.of_under below lt)
  · rename_i k c
    have run := shown rfl rfl rfl
    have lt := small c (by simp)
    obtain ⟨w, hw, rfl⟩ : ∃ w, φ c = .variant b w ∧ outs = [w] := by
      simp only [Op.run, List.map_cons, List.map_nil] at run
      split at run <;> first | contradiction | skip
      all_goals simp_all
      all_goals first | (obtain ⟨_, rfl, rfl⟩ := run; exact ⟨_, rfl, rfl⟩) | skip
    have arg : (Ex.list [ns.of c]).eval o φ = some (.list [φ c]) :=
      Ex.list_eval (by simp [Names.of_eval hold c])
    have inner : (Ex.app .payload 1 0 (.list [ns.of c])).eval o φ = some w := by
      simp [Ex.eval, arg, Val.items_list, hw, Head.compute]
    have under : (Ex.app .payload 1 0 (.list [ns.of c])).under fresh = true :=
      Ex.list_under (es := [_]) (by simpa using Names.of_under below lt)
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · refine Names.new_hold ?_ x mx
      rw [Ex.eval_congr (fun c lt => extend_old lt) under, inner]
      exact congrArg some (extend_new (j := 0) rfl).symm
    · refine Names.new_hold ?_ x mx
      rw [Ex.eval_congr (fun c lt => extend_old lt) (Ex.wrap_under under), Ex.wrap_eval inner,
        extend_old lt, hw]
  · exact Names.hold_nil

end HairyCairoSpec.Improve
