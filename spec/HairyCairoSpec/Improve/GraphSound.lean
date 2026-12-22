import HairyCairoSpec.Improve.Graph

/-!
# An accepted graph is an improvement

`accepted` turns the local checks of `Graph.accepts` into `Matched`, and so into `Cheaper` and
`Realizes`.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Row Listing)

/-! ## Variables of several activations -/

/-- The value of a variable. The running activation comes first. -/
def look (es : List (Refine.Env Val)) (x : Slot) : Option Val := es[x.1]?.bind (·.find? x.2)

/-- The activations above the shared part `r` are those of `held`. -/
def Side (held : Opened) (e : Refine.Env Val) (k r : List (Frame Val))
    (es : List (Refine.Env Val)) : Prop :=
  ∃ fs, k = fs ++ r ∧ fs.map (fun f => (f.pc, f.results)) = held ∧ es = e :: fs.map (·.saved)

theorem find_setAll_not {xs : List Nat} {v : Nat} (h : v ∉ xs) :
    ∀ {vs : List Val} {e : Refine.Env Val}, (e.setAll xs vs).find? v = e.find? v := by
  induction xs with
  | nil => intro vs e; simp [Refine.Env.setAll]
  | cons x xs ih =>
    intro vs e
    simp only [List.mem_cons, not_or] at h
    cases vs with
    | nil => simp [Refine.Env.setAll]
    | cons a vs => rw [Refine.Env.setAll, ih h.2, Refine.Env.find?_set]; simp [h.1]

theorem find_setAll {xs : List Nat} (nodup : xs.Nodup) : ∀ {vs : List Val} {e : Refine.Env Val}
    {i x : Nat}, vs.length = xs.length → xs[i]? = some x → (e.setAll xs vs).find? x = vs[i]? := by
  induction xs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons y xs ih =>
    intro vs e i x len h
    obtain ⟨no, nodup⟩ := List.nodup_cons.mp nodup
    cases vs with
    | nil => cases len
    | cons a vs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        rw [Refine.Env.setAll, find_setAll_not no, Refine.Env.find?_set]; simp
      | succ i => exact ih nodup (by simpa using len) (by simpa using h)

theorem get_at {e : Refine.Env Val} : ∀ {args : List Nat} {vs : List Val} {i x : Nat},
    e.get args = some vs → args[i]? = some x → e.find? x = vs[i]?
  | [], _, _, _, _, h => by cases h
  | a :: as, vs, i, x, g, h => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at g
    obtain ⟨b, hb, bs, rest, eq⟩ := g
    cases eq
    cases i with
    | zero => cases h; simpa using hb
    | succ i => simpa using get_at (args := as) rest (by simpa using h)

theorem get_some {e : Refine.Env Val} : ∀ {args : List Nat}, (∀ x ∈ args, ∃ v, e.find? x = some v) →
    ∃ vs, e.get args = some vs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨v, hv⟩ := h a (by simp)
    obtain ⟨vs, hvs⟩ := get_some (args := as) fun x m => h x (by simp [m])
    exact ⟨v :: vs, by simp only [Refine.Env.get, List.mapM_cons, hv] at hvs ⊢; simp [hvs]⟩

theorem idxOf_at {xs : List Nat} {v i : Nat} (h : xs.idxOf? v = some i) : xs[i]? = some v := by
  rw [List.idxOf?, List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨lt, eq, _⟩ := h
  rw [List.getElem?_eq_getElem lt]; simpa using eq

theorem idxOf_none {xs : List Nat} {v : Nat} (h : xs.idxOf? v = none) : v ∉ xs := by
  rw [List.idxOf?, List.findIdx?_eq_none_iff] at h
  intro m; simpa using h v m

theorem find_drop {e : Refine.Env Val} {xs : List Nat} {v : Nat} (h : v ∉ xs) :
    (e.drop xs).find? v = e.find? v := by
  rw [Refine.Env.find?_drop]; simp [h]

/-! ## Silent moves -/

variable {o : Others} {decl : Nat → Option Decl} {p q : Listing}

private theorem passes_act {n lib : Nat} (h : Decl.passes n (decl lib) = true) :
    ∃ act, model o decl lib = some act ∧ act.Passes n := by
  unfold Decl.passes at h
  split at h
  · rename_i eq
    simp only [decide_eq_true_eq] at h
    refine ⟨Op.keep.act, by simp [model, eq], fun vs len => ?_⟩
    match vs, len.trans h with
    | [x], _ => exact ⟨rfl, fun b outs h => by cases h; exact ⟨rfl, rfl⟩⟩
  · rename_i eq
    simp only [decide_eq_true_eq] at h
    refine ⟨Op.nothing.act, by simp [model, eq], fun vs len => ?_⟩
    match vs, len.trans h with
    | [], _ => exact ⟨rfl, fun b outs h => by cases h; exact ⟨rfl, rfl⟩⟩
  · cases h

/-- `Shift.slot` follows the variables through a move of values. -/
theorem pass_slot {e : Refine.Env Val} {t : List (Refine.Env Val)} {args xs : List Nat}
    {vs : List Val} (get : e.get args = some vs) (len : args.length = xs.length) (nodup : xs.Nodup) :
    ∀ {x y : Slot} {v : Val}, look (e :: t) x = some v → (Shift.pass args xs).slot x = some y →
      look ((e.drop args).setAll xs vs :: t) y = some v := by
  have width := get_length get
  rintro ⟨d, x⟩ y v l s
  cases d with
  | succ d => cases s; exact l
  | zero =>
    simp only [Shift.slot] at s
    split at s
    · rename_i i hi
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp s
      have a := get_at get (idxOf_at hi)
      have b := find_setAll nodup (e := e.drop args) (width.trans len) hz
      simp only [look, List.getElem?_cons_zero, Option.bind_some] at l ⊢
      rw [b, ← a, l]
    · rename_i hi
      split at s
      · cases s
      · rename_i no
        cases s
        simp only [look, List.getElem?_cons_zero, Option.bind_some] at l ⊢
        rw [find_setAll_not no, find_drop (idxOf_none hi), l]

/-- The silent move happens, and `Shift.slot` follows the variables. -/
theorem alone_glide {i : Nat} {held : Opened} {a : Alone} (h : alone decl p i held = some a)
    {e : Refine.Env Val} {k r : List (Frame Val)} {es : List (Refine.Env Val)}
    (side : Side held e k r es) {vs : List Val} (get : e.get a.args = some vs) :
    ∃ e2 k2 es2, Glide (model o decl) p i e k a.to e2 k2 ∧ Side a.held e2 k2 r es2 ∧
      ∀ x y v, look es x = some v → a.shift.slot x = some y → look es2 y = some v := by
  obtain ⟨fs, rfl, rfl, rfl⟩ := side
  have width := get_length get
  unfold alone at h
  split at h
  · rename_i t row
    cases h
    refine ⟨e, _, _, .skip row, ⟨fs, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨d, x⟩ y v l s
    cases d <;> simp_all [Shift.slot]
  · rename_i lib site args t xs row
    split at h
    · rename_i c
      obtain ⟨ps, len, nodup⟩ := c
      cases h
      simp only at get width
      obtain ⟨act, hact, ps⟩ := passes_act (o := o) ps
      refine ⟨_, _, _, .pass row hact ps get width (width.trans len), ⟨fs, rfl, rfl, rfl⟩, ?_⟩
      exact fun x y v => pass_slot get len nodup
    · cases h
  · rename_i entry ps args xs row
    split at h
    · rename_i c
      obtain ⟨len, nodup⟩ := c
      cases h
      simp only at get width
      refine ⟨_, _, _, .call row get (width.trans len), ⟨⟨i + 1, e.drop args, xs⟩ :: fs, rfl, rfl, rfl⟩, ?_⟩
      rintro ⟨d, x⟩ y v l s
      cases d with
      | succ d => cases s; exact l
      | zero =>
        simp only [Shift.slot] at s
        split at s
        · rename_i i hi
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp s
          have a := get_at get (idxOf_at hi)
          have b := find_setAll nodup (e := []) (width.trans len) hz
          simp only [look, List.getElem?_cons_zero, Option.bind_some, Refine.Env.ofList] at l ⊢
          rw [b, ← a, l]
        · rename_i hi
          cases s
          simp only [look, List.getElem?_cons_zero, Option.bind_some, List.map_cons,
            List.getElem?_cons_succ] at l ⊢
          rw [find_drop (idxOf_none hi), l]
    · cases h
  · rename_i args row
    cases fs with
    | nil => cases h
    | cons f fs =>
      simp only [List.map_cons] at h
      split at h
      · rename_i c
        obtain ⟨len, nodup⟩ := c
        cases h
        simp only at get width
        refine ⟨_, _, _, .ret row get (width.trans len), ⟨fs, rfl, rfl, rfl⟩, ?_⟩
        rintro ⟨d, x⟩ y v l s
        match d with
        | 0 =>
          simp only [Shift.slot, Option.bind_eq_some_iff] at s
          obtain ⟨i, hi, s⟩ := s
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp s
          have a := get_at get (idxOf_at hi)
          have b := find_setAll nodup (e := f.saved) (width.trans len) hz
          simp only [look, List.getElem?_cons_zero, Option.bind_some] at l ⊢
          rw [b, ← a, l]
        | 1 =>
          simp only [Shift.slot] at s
          split at s
          · cases s
          · rename_i no
            cases s
            simp only [look, List.getElem?_cons_zero, Option.bind_some, List.map_cons,
              List.getElem?_cons_succ] at l ⊢
            rw [find_setAll_not no, l]
        | d + 2 => cases s; exact l
      · cases h
  · cases h

/-- The refund happens, and `Shift.slot` follows the variables. -/
theorem regains_sound {i site : Nat} {held : Opened} {a : Alone}
    (h : regains decl p i held = some (site, a)) {e : Refine.Env Val} {k r : List (Frame Val)}
    {es : List (Refine.Env Val)} (side : Side held e k r es) {vs : List Val}
    (get : e.get a.args = some vs) :
    ∃ e2 es2, Regain (model o decl) p i e site a.to e2 ∧ Side a.held e2 k r es2 ∧
      ∀ x y v, look es x = some v → a.shift.slot x = some y → look es2 y = some v := by
  obtain ⟨fs, rfl, rfl, rfl⟩ := side
  have width := get_length get
  unfold regains at h
  split at h
  · rename_i lib s args t xs row
    split at h
    · rename_i c
      obtain ⟨known, len, nodup⟩ := c
      cases h
      simp only at get width
      exact ⟨_, _, .mk row (by simp [model, known, Op.act]) get (width.trans len),
        ⟨fs, rfl, rfl, rfl⟩, fun x y v => pass_slot get len nodup⟩
    · cases h
  · cases h

/-! ## Common moves -/

/-- The cells hold under `φ`. -/
def Valued (φ : Nat → Val) (cells : List Cell) (es es' : List (Refine.Env Val)) : Prop :=
  ∀ c ∈ cells, look es c.old = some (φ c.cls) ∧ look es' c.new = some (φ c.cls)

theorem reads_sound {φ : Nat → Val} {cells : List Cell} {e e' : Refine.Env Val}
    {t t' : List (Refine.Env Val)} (v : Valued φ cells (e :: t) (e' :: t')) :
    ∀ {args args' cs : List Nat}, reads cells args args' = some cs →
      e.get args = some (cs.map φ) ∧ e'.get args' = some (cs.map φ) ∧
        ∀ c ∈ cs, ∃ x ∈ cells, x.cls = c
  | [], [], cs, h => by cases h; exact ⟨rfl, rfl, nofun⟩
  | a :: as, b :: bs, cs, h => by
    simp only [reads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, ds, hd, eq⟩ := h
    cases eq
    have at_ := List.find?_some hc
    simp only [decide_eq_true_eq] at at_
    have mem := List.mem_of_find?_eq_some hc
    obtain ⟨x, y⟩ := v c mem
    obtain ⟨g, g', m⟩ := reads_sound v hd
    simp only [look, at_.1, at_.2, List.getElem?_cons_zero, Option.bind_some] at x y
    refine ⟨?_, ?_, ?_⟩
    · simp only [Refine.Env.get, List.mapM_cons, x] at g ⊢; simp [g]
    · simp only [Refine.Env.get, List.mapM_cons, y] at g' ⊢; simp [g']
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨c, mem, rfl⟩
      · exact m d hd
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem look_stays {e : Refine.Env Val} {t : List (Refine.Env Val)} {args xs : List Nat}
    {outs : List Val} {x : Slot} (h : stays args xs x = true) :
    look ((e.drop args).setAll xs outs :: t) x = look (e :: t) x := by
  obtain ⟨d, x⟩ := x
  cases d with
  | succ d => rfl
  | zero =>
    simp only [stays, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq] at h
    simp only [look, List.getElem?_cons_zero, Option.bind_some]
    rw [find_setAll_not h.2, find_drop h.1]

/-- Binding equal results keeps the cells true. -/
theorem bind_sound {φ ψ : Nat → Val} {n : Nat} {cells : List Cell} {e e' : Refine.Env Val}
    {t t' : List (Refine.Env Val)} {args args' xs xs' rs : List Nat} {outs : List Val}
    (v : Valued φ cells (e :: t) (e' :: t')) (below : ∀ c ∈ cells, c.cls < n)
    (same : ∀ c < n, ψ c = φ c) (res : rs.map ψ = outs) (len : outs.length = xs.length)
    (len' : outs.length = xs'.length) (d : xs.Nodup) (d' : xs'.Nodup) :
    Valued ψ (bind cells args args' xs xs' rs) ((e.drop args).setAll xs outs :: t)
      ((e'.drop args').setAll xs' outs :: t') := by
  intro c m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨⟨x, y, r⟩, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp m'
    rw [List.length_zip, List.length_zip] at lt
    rw [List.getElem_zip, List.getElem_zip] at eq
    obtain ⟨e1, eq⟩ := Prod.mk.injEq .. ▸ eq
    obtain ⟨e2, e3⟩ := Prod.mk.injEq .. ▸ eq
    have value : outs[i]? = some (ψ r) := by
      rw [← res, List.getElem?_map, List.getElem?_eq_getElem (by omega), e3]; rfl
    simp only [look, List.getElem?_cons_zero, Option.bind_some]
    rw [find_setAll d len (i := i) (by rw [List.getElem?_eq_getElem (by omega), e1]),
      find_setAll d' len' (i := i) (by rw [List.getElem?_eq_getElem (by omega), e2])]
    exact ⟨value, value⟩
  · obtain ⟨m, st⟩ := List.mem_filter.mp m
    simp only [Bool.and_eq_true] at st
    rw [look_stays st.1, look_stays st.2, same _ (below c m)]
    exact v c m

private theorem lookup_mem {μ : List (Nat × Nat)} {a b : Nat} (h : μ.lookup a = some b) :
    (μ.lookup a).getD 0 = b := by rw [h]; rfl

private theorem gives_sound {φ : Nat → Val} {μ : List (Nat × Nat)} {v : Val} : ∀ {f g : Fact},
    f.gives μ g = true → f.Holds φ v → g.Holds (fun c => φ ((μ.lookup c).getD 0)) v
  | .low .., .low .., h, a | .high .., .high .., h, a => fun n e => by
    simp only [Fact.gives, decide_eq_true_eq] at h
    have := a n e; omega
  | .settles c m, .settles c' m', h, a => fun x y hi lo e ok lt n g => by
    simp only [Fact.gives, decide_eq_true_eq] at h
    simp only [lookup_mem h.1] at g
    exact Nat.le_trans (a x y hi lo e ok lt n g) h.2
  | .low .., .high .., h, _ | .low .., .settles .., h, _ | .high .., .low .., h, _
  | .high .., .settles .., h, _ | .settles .., .low .., h, _ | .settles .., .high .., h, _ => by
    cases h

/-! ## The relation that a graph describes -/

/-- Paired configurations. -/
def related (nodes : Array Node) : Paired Val := fun c i e k j e' k' r r' =>
  ∃ (n : Node) (φ : Nat → Val) (es es' : List (Refine.Env Val)), nodes[c]? = some n ∧ n.src = i ∧
    n.tgt = j ∧ Side n.held e k r es ∧ Side n.held' e' k' r' es' ∧ n.facts.Hold φ ∧
    Valued φ n.cells es es'

theorem fits_sound {nodes : Array Node} {c : Nat} {n : Node} {cells : List Cell} {held held' : Opened}
    {facts : Facts} (at_ : nodes[c]? = some n) (h : n.fits cells held held' facts = true)
    {φ : Nat → Val} {e e' : Refine.Env Val} {k k' r r' : List (Frame Val)}
    {es es' : List (Refine.Env Val)} (s : Side held e k r es) (s' : Side held' e' k' r' es')
    (hold : facts.Hold φ) (v : Valued φ cells es es') :
    related nodes c n.src e k n.tgt e' k' r r' := by
  unfold Node.fits at h
  generalize (n.cells.filterMap fun t =>
    (cells.find? fun s => s.old = t.old ∧ s.new = t.new).map fun s => (t.cls, s.cls)) = μ at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, hc, hf⟩ := h
  refine ⟨n, fun c => φ ((μ.lookup c).getD 0), es, es', at_, rfl, rfl, s, s', ?_, ?_⟩
  · intro x m
    have := List.all_eq_true.mp hf x m
    split at this
    · rename_i d hd
      obtain ⟨y, my, ok⟩ := List.any_eq_true.mp this
      simp only [decide_eq_true_eq] at ok
      obtain ⟨rfl, gives⟩ := ok
      have := gives_sound gives (hold y my)
      simpa only [lookup_mem hd] using this
    · cases this
  · intro x m
    obtain ⟨y, my, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc x m)
    simp only [decide_eq_true_eq] at ok
    obtain ⟨e1, e2, e3⟩ := ok
    simp only [lookup_mem e3, ← e1, ← e2]
    exact v y my

theorem below_sound {n : Node} (h : n.below n.fresh = true) :
    (∀ c ∈ n.cells, c.cls < n.fresh) ∧ ∀ x ∈ n.facts, x.1 < n.fresh ∧ x.2.below n.fresh = true := by
  simp only [Node.below, decide_eq_true_eq] at h
  exact ⟨fun c m => by simpa using List.all_eq_true.mp h.1 c m,
    fun x m => by simpa using List.all_eq_true.mp h.2 x m⟩

theorem Decl.learn_sound {d : Decl} {lib : Nat} (hd : decl lib = some d) {act : Act Val}
    (hact : model o decl lib = some act) {cs : List Nat} {fs : Facts} {fresh b n : Nat}
    {φ : Nat → Val} (facts : fs.Hold φ) (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true) {outs : List Val}
    (may : May act (cs.map φ) b outs) (len : outs.length = n) :
    (d.learn cs fs fresh b n).1.map (extend φ fresh outs) = outs ∧
      (d.learn cs fs fresh b n).2.Hold (extend φ fresh outs) := by
  have other : (((List.range n).map (fresh + ·)).map (extend φ fresh outs) = outs) ∧
      Facts.Hold (extend φ fresh outs) [] := by subst len; exact ⟨fresh_classes, Facts.hold_nil⟩
  cases d with
  | known op =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    have pure (h : op.act = .pure op.accept op.run Op.run_accept) :
        (op.learn cs fs fresh b n).1.map (extend φ fresh outs) = outs ∧
          (op.learn cs fs fresh b n).2.Hold (extend φ fresh outs) := by
      refine op.learn_sound facts small below ?_ len
      obtain ⟨m, _, _, _, _, _, _, does⟩ := may
      rw [h] at does
      cases does with
      | pure g =>
        split at g
        · exact Op.run_accept g
        · exact g
    cases op with
    | withdraw | refund => exact other
    | _ => exact pure rfl
  | _ => exact other

theorem Decl.ready_sound (shaped : o.Shaped decl) {d : Decl} {lib : Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) {args : List Nat}
    {brs : List (Nat × List Nat)} (h : d.ready args brs = true) : act.Ready args brs := by
  cases d with
  | known op =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    cases op with
    | withdraw =>
      simp only [ready] at h
      split at h
      · rename_i t xs t' ys _
        simp only [decide_eq_true_eq] at h
        intro b lt
        match b, lt with
        | 0, _ => exact ⟨t, xs, rfl, fun vs l => by rw [List.length_take, l]; exact h.1⟩
        | 1, _ => exact ⟨t', ys, rfl, fun vs l => by rw [List.length_take, l]; exact h.2⟩
      · cases h
    | _ => trivial
  | syscall widths =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    simp only [ready, decide_eq_true_eq] at h
    intro vs a some_ clear
    obtain ⟨b, outs, r, w⟩ := shaped lib widths hd vs a some_ clear
    rw [← h, List.getElem?_map, Option.map_eq_some_iff] at w
    obtain ⟨⟨t, xs⟩, br, len⟩ := w
    exact ⟨b, outs, t, xs, r, br, len.symm⟩
  | other =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; trivial

theorem Decl.pays_sound {d : Decl} {lib : Nat} (hd : decl lib = some d) {act : Act Val}
    (hact : model o decl lib = some act) {k k' x : Nat} {r r' : Int} {b : Nat}
    (h : d.pays k k' r b r' = true) : act.Pays (k + x) (k' + x) r b r' := by
  cases d with
  | known op =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    cases op with
    | withdraw =>
      simp only [pays, decide_eq_true_eq] at h
      refine ⟨by omega, ?_⟩
      have := h.2
      split at this <;> simp_all <;> omega
    | refund => simp only [pays, decide_eq_true_eq] at h; simp only [Op.act, Act.Pays]; omega
    | _ => simpa only [pays, Op.act, Act.Pays, decide_eq_true_eq] using h
  | syscall widths =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; simpa [pays, Act.Pays] using h
  | other =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; simpa [pays, Act.Pays] using h

theorem enters_sound {nodes : Array Node} {c : Nat} {n : Node} (at_ : nodes[c]? = some n)
    {entry entry' : Nat} {ps ps' : List Nat} (h : n.enters entry entry' ps ps' = true) {vs : List Val}
    (len : vs.length = ps.length) (K K' : List (Frame Val)) :
    related nodes c entry (.ofList ps vs) K entry' (.ofList ps' vs) K' K K' := by
  simp only [Node.enters, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, h1, h2, h3, h4, d, d', l⟩ := h
  refine ⟨n, fun i => (vs[i]?).getD .token, _, _, at_, rfl, rfl, ⟨[], rfl, h1.symm, rfl⟩,
    ⟨[], rfl, h2.symm, rfl⟩, h3 ▸ Facts.hold_nil, ?_⟩
  rw [h4]
  intro x m
  obtain ⟨⟨⟨a, b⟩, i⟩, m', rfl⟩ := List.mem_map.mp m
  have := List.mk_mem_zipIdx_iff_getElem?.mp m'
  rw [List.getElem?_zip_eq_some] at this
  simp only at this
  obtain ⟨ha, hb⟩ := this
  have lt : i < vs.length := len ▸ (List.getElem?_eq_some_iff.mp ha).1
  simp only [look, List.getElem?_cons_zero, Option.bind_some, Refine.Env.ofList, List.map_nil]
  rw [find_setAll d len ha, find_setAll d' (len.trans l) hb, List.getElem?_eq_getElem lt]
  exact ⟨rfl, rfl⟩

theorem resumes_sound {nodes : Array Node} {c : Nat} {n m : Node} (at_ : nodes[c]? = some m)
    {args args' xs xs' : List Nat} (h : n.resumes m args args' xs xs' = true)
    (below : ∀ c ∈ n.cells, c.cls < n.fresh) (below' : ∀ x ∈ n.facts, x.1 < n.fresh ∧ x.2.below n.fresh = true)
    {φ : Nat → Val} {e e' : Refine.Env Val}
    {k k' r r' : List (Frame Val)} {es es' : List (Refine.Env Val)} (s : Side n.held e k r es)
    (s' : Side n.held' e' k' r' es') (hold : n.facts.Hold φ) (v : Valued φ n.cells es es')
    {outs : List Val} (len : outs.length = xs.length) :
    related nodes c (n.src + 1) ((e.drop args).setAll xs outs) k (n.tgt + 1)
      ((e'.drop args').setAll xs' outs) k' r r' := by
  simp only [Node.resumes, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, d, d', _, fit⟩ := h
  rw [← h1, ← h2]
  obtain ⟨fs, rfl, hh, rfl⟩ := s
  obtain ⟨fs', rfl, hh', rfl⟩ := s'
  refine fits_sound (φ := extend φ n.fresh outs) at_ fit ⟨fs, rfl, hh, rfl⟩ ⟨fs', rfl, hh', rfl⟩ ?_
    (bind_sound v below (fun c lt => extend_old lt) (by rw [← len]; exact fresh_classes) len
      (len.trans h3) d d')
  intro x m
  rw [extend_old (below' x m).1]
  exact (hold x m).congr (fun c lt => extend_old lt) (below' x m).2

/-- **An accepted graph is an improvement** in the sense of `Matched`, for every meaning of the
declarations that the verifier does not interpret and for all prices of the builtins. -/
theorem accepted {t t' : Tariff} {laws : Array Law} {swaps : Array Swap} {nodes : Array Node}
    {fuel : Nat} {entries : List Nat}
    (h : accepts decl p q t t' laws swaps nodes fuel entries = true) (shaped : o.Shaped decl)
    (π : Nat → Nat) (decode : List Val → Ending) :
    Matched (model o decl) decode p q (t.price π) (t'.price π) (related nodes)
      ⟨fun c => (nodes[c]?.map (·.here)).getD 0, fun c => (nodes[c]?.map (·.exit)).getD 0⟩
      (fun c => (nodes[c]?.map (·.rank)).getD 0) fun c => (nodes[c]?.map (·.rank')).getD 0 := by
  simp only [accepts, decide_eq_true_eq] at h
  obtain ⟨he, hs, hn⟩ := h
  simp only [entriesOk, decide_eq_true_eq] at he
  obtain ⟨size, he⟩ := he
  refine ⟨size, fun j f f' ef ef' => ?_, ?_⟩
  · have := List.all_eq_true.mp he j (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp ef).1)
    rw [ef, ef'] at this
    split at this
    · rename_i n e1 e2 e3
      cases e1; cases e2
      simp only [decide_eq_true_eq] at this
      obtain ⟨c, _, at_⟩ := Option.bind_eq_some_iff.mp e3
      refine ⟨?_, c, by simp only [at_]; exact this.2.1, by simp only [at_]; exact this.2.2,
        fun args len => enters_sound at_ this.1 len [] []⟩
      have := this.1
      simp only [Node.enters, decide_eq_true_eq] at this
      exact this.2.2.2.2.2.2.2.2
    · cases this
  · intro c i e k j e' k' r r' ⟨n, φ, es, es', at_, hi, hj, s, s', hold, v⟩
    subst hi hj
    obtain ⟨lt, eqn⟩ := Array.getElem?_eq_some_iff.mp at_
    have ok := Array.all_eq_true.mp hn c lt
    rw [eqn] at ok
    simp only [Node.ok, Bool.and_eq_true] at ok
    obtain ⟨below, ok⟩ := ok
    obtain ⟨below, below'⟩ := below_sound below
    split at ok
    · -- the same operation
      rename_i next _
      split at ok
      · rename_i lib site args brs lib' site' args' brs' row row'
        split at ok
        · rename_i d cs hd hr
          simp only [decide_eq_true_eq] at ok
          obtain ⟨rfl, tok, l1, l2, r1, r2, all⟩ := ok
          obtain ⟨fs, rfl, hh, rfl⟩ := s
          obtain ⟨fs', rfl, hh', rfl⟩ := s'
          obtain ⟨g, g', mem⟩ := reads_sound v hr
          refine .op row row' g g' fun act hact => ⟨d.ready_sound shaped hd hact r1,
            d.ready_sound shaped hd hact r2, fun b outs may => ?_⟩
          by_cases lt : b < brs.length
          · right
            have := List.all_eq_true.mp all ((brs[b], brs'[b], next[b]), b)
              (List.mk_mem_zipIdx_iff_getElem?.mpr (by
                simp [List.getElem?_eq_getElem lt,
                  List.getElem?_eq_getElem (l1 ▸ lt), List.getElem?_eq_getElem (l2 ▸ lt),
                  List.getElem?_zip_eq_some]))
            simp only [Node.branch] at this
            split at this
            · rename_i m hm
              simp only [decide_eq_true_eq] at this
              obtain ⟨m1, m2, w, nd, nd', ex, pay, fit⟩ := this
              refine ⟨brs[b].1, brs[b].2, brs'[b].1, brs'[b].2, next[b],
                List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l1 ▸ lt), w, ⟨?_, ?_⟩, fun len => ?_⟩
              · simp only [at_, hm]; exact ex
              · simp only [at_, hm, Tariff.price, tok]
                exact Decl.pays_sound hd hact pay
              · have small : ∀ c ∈ cs, c < n.fresh := fun c m => by
                  obtain ⟨x, mx, rfl⟩ := mem c m; exact below x mx
                obtain ⟨res, new⟩ := Decl.learn_sound (o := o) hd hact hold small below' may len
                rw [← m1, ← m2]
                refine fits_sound (φ := extend φ n.fresh outs) hm fit ⟨fs, rfl, hh, rfl⟩
                  ⟨fs', rfl, hh', rfl⟩ ?_ (bind_sound v below (fun c lt => extend_old lt) res len
                    (len.trans w) nd nd')
                intro x mx
                rcases List.mem_append.mp mx with mx | mx
                · exact new x mx
                · rw [extend_old (below' x mx).1]
                  exact (hold x mx).congr (fun c lt => extend_old lt) (below' x mx).2
            · cases this
          · left
            exact ⟨List.getElem?_eq_none (Nat.le_of_not_lt lt),
              List.getElem?_eq_none (l1 ▸ Nat.le_of_not_lt lt)⟩
        · cases ok
      · cases ok
    · -- the same call
      rename_i enter resume _
      split at ok
      · rename_i entry ps args xs entry' ps' args' xs' a m row row' ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨hr, len, ent, res, pay, pay'⟩ := ok
        obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
        obtain ⟨g, g', _⟩ : e.get args = some (cs.map φ) ∧ e'.get args' = some (cs.map φ) ∧ True := by
          obtain ⟨fs, rfl, hh, rfl⟩ := s
          obtain ⟨fs', rfl, hh', rfl⟩ := s'
          obtain ⟨g, g', _⟩ := reads_sound v hr
          exact ⟨g, g', trivial⟩
        have width := (get_length g).trans len
        have ent' := ent
        simp only [Node.enters, decide_eq_true_eq] at ent'
        have res' := res
        simp only [Node.resumes, decide_eq_true_eq] at res'
        refine .call row row' g g' width (width.trans ent'.2.2.2.2.2.2.2.2) res'.2.2.1 ⟨?_, ?_, ?_⟩
          (fun K K' => enters_sound ha ent width K K')
          (fun outs l => resumes_sound hm res below below' s s' hold v l)
        · simp only [at_, ha]; exact pay
        · simp only [at_, ha, hm]; exact pay'
        · simp only [at_, hm]; exact res'.2.2.2.2.2.1
      · cases ok
    · -- another function with the same results
      rename_i item resume _
      split at ok
      · rename_i entry ps args xs entry' ps' args' xs' sw m row row' hsw hm
        split at ok
        · rename_i l cs hl hr
          simp only [decide_eq_true_eq] at ok
          obtain ⟨rfl, rfl, rfl, rfl, len, len', wid, app, res, pay⟩ := ok
          obtain ⟨g, g', _⟩ : e.get args = some (cs.map φ) ∧ e'.get args' = some (cs.map φ) ∧ True := by
            obtain ⟨fs, rfl, hh, rfl⟩ := s
            obtain ⟨fs', rfl, hh', rfl⟩ := s'
            obtain ⟨g, g', _⟩ := reads_sound v hr
            exact ⟨g, g', trivial⟩
          have width := (get_length g).trans len
          have width' := (get_length g).trans len'
          obtain ⟨lt2, eqs⟩ := Array.getElem?_eq_some_iff.mp hsw
          have sok := Array.all_eq_true.mp hs item lt2
          rw [eqs] at sok
          simp only [Swap.ok, hl, decide_eq_true_eq] at sok
          have knows : ∀ lib op, known decl lib = some op → model o decl lib = some op.act := by
            intro lib op h
            unfold known at h
            split at h
            · rename_i eq; cases h; simp [model, eq]
            · cases h
          have same : l.old.eval (cs.map φ) = l.new.eval (cs.map φ) := by
            simp only [Law.applies, decide_eq_true_eq] at app
            refine l.sound _ (fun x mx => ?_) fun x mx => ?_
            · have := List.all_eq_true.mp app.1 x mx
              split at this
              · rename_i c hc
                obtain ⟨y, my, ok⟩ := List.any_eq_true.mp this
                simp only [decide_eq_true_eq] at ok
                obtain ⟨rfl, gives⟩ := ok
                have value : Actuals.at (cs.map φ) x.1 = φ y.1 := by simp [Actuals.at, hc]
                rw [value]
                have := gives_sound gives (hold y my)
                revert this gives
                cases x.2 with
                | settles a b => intro gives; cases y with | mk _ f => cases f <;> simp [Fact.gives] at gives
                | _ => exact fun _ => id
              · cases this
            · have := List.all_eq_true.mp app.2 x mx
              split at this
              · rename_i c d hc hd
                simp only [decide_eq_true_eq] at this
                subst this; simp [Actuals.at, hc, hd]
              · cases this
          have res' := res
          simp only [Node.resumes, decide_eq_true_eq] at res'
          refine .swap row row' g g' width width' res'.2.2.1 ⟨?_, ?_⟩
            (tree_computes knows sok.1 width) (same ▸ tree_computes knows sok.2 width')
            (fun outs h => (Dec.eval_width l.wide h).trans wid)
            (fun outs l => resumes_sound hm res below below' s s' hold v l)
          · simp only [at_, hm]; exact pay
          · simp only [at_, hm]; exact res'.2.2.2.2.2.1
        · cases ok
      · cases ok
    · -- both return
      split at ok
      · rename_i args args' row row'
        simp only [decide_eq_true_eq] at ok
        obtain ⟨hr, h1, h2, pay⟩ := ok
        obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
        obtain ⟨fs, rfl, hh, rfl⟩ := s
        obtain ⟨fs', rfl, hh', rfl⟩ := s'
        obtain ⟨g, g', _⟩ := reads_sound v hr
        rw [h1, List.map_eq_nil_iff] at hh
        rw [h2, List.map_eq_nil_iff] at hh'
        subst hh hh'
        exact .ret row row' g g' rfl rfl (by simp only [Reserve.Pays, at_]; exact pay)
      · cases ok
    · -- the old program alone
      rename_i next _
      split at ok
      · rename_i a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨reads, m1, m2, rk, pay, ex, fit⟩ := ok
        have top : ∃ t, es = e :: t := by obtain ⟨fs, _, _, rfl⟩ := s; exact ⟨_, rfl⟩
        obtain ⟨vs, g⟩ := get_some (e := e) (args := a.args) fun x mx => by
          obtain ⟨y, my, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp reads x mx)
          simp only [decide_eq_true_eq] at eq
          obtain ⟨t, rfl⟩ := top
          have := (v y my).1
          simp only [look, eq, List.getElem?_cons_zero, Option.bind_some] at this
          exact ⟨_, this⟩
        obtain ⟨e2, k2, es2, glide, side, slot⟩ := alone_glide (o := o) ha s g
        refine .left (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨by simp only [at_, hm]; exact pay, by simp only [at_, hm]; exact ex⟩ ?_
        rw [← m1, ← m2]
        refine fits_sound hm fit side s' hold fun x mx => ?_
        obtain ⟨y, my, eq⟩ := List.mem_filterMap.mp mx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨slot _ _ _ (v y my).1 hz, (v y my).2⟩
      · cases ok
    · -- the new program alone
      rename_i next _
      split at ok
      · rename_i a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨reads, m1, m2, rk, pay, ex, fit⟩ := ok
        have top : ∃ t, es' = e' :: t := by obtain ⟨fs, _, _, rfl⟩ := s'; exact ⟨_, rfl⟩
        obtain ⟨vs, g⟩ := get_some (e := e') (args := a.args) fun x mx => by
          obtain ⟨y, my, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp reads x mx)
          simp only [decide_eq_true_eq] at eq
          obtain ⟨t, rfl⟩ := top
          have := (v y my).2
          simp only [look, eq, List.getElem?_cons_zero, Option.bind_some] at this
          exact ⟨_, this⟩
        obtain ⟨e2, k2, es2, glide, side, slot⟩ := alone_glide (o := o) ha s' g
        refine .right (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨by simp only [at_, hm]; exact pay, by simp only [at_, hm]; exact ex⟩ ?_
        rw [← m1, ← m2]
        refine fits_sound hm fit s side hold fun x mx => ?_
        obtain ⟨y, my, eq⟩ := List.mem_filterMap.mp mx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨(v y my).1, slot _ _ _ (v y my).2 hz⟩
      · cases ok
    · -- a refund of the new program alone
      rename_i next _
      split at ok
      · rename_i s0 a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨reads, m1, m2, rk, pay, ex, fit⟩ := ok
        have top : ∃ t, es' = e' :: t := by obtain ⟨fs, _, _, rfl⟩ := s'; exact ⟨_, rfl⟩
        obtain ⟨vs, g⟩ := get_some (e := e') (args := a.args) fun x mx => by
          obtain ⟨y, my, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp reads x mx)
          simp only [decide_eq_true_eq] at eq
          obtain ⟨t, rfl⟩ := top
          have := (v y my).2
          simp only [look, eq, List.getElem?_cons_zero, Option.bind_some] at this
          exact ⟨_, this⟩
        obtain ⟨e2, es2, glide, side, slot⟩ := regains_sound (o := o) ha s' g
        refine .regainRight (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨by simp only [at_, hm, Tariff.price, Option.map_some, Option.getD_some]; omega, by simp only [at_, hm]; exact ex⟩ ?_
        rw [← m1, ← m2]
        refine fits_sound hm fit s side hold fun x mx => ?_
        obtain ⟨y, my, eq⟩ := List.mem_filterMap.mp mx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨(v y my).1, slot _ _ _ (v y my).2 hz⟩
      · cases ok

end HairyCairoSpec.Improve
