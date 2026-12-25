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

/-- The variables have the values of their classes. -/
def Valued (φ : Nat → Val) (ps : Places) (es : List (Refine.Env Val)) : Prop :=
  ∀ x ∈ ps, look es x.1 = some (φ x.2)

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {xs : List (α × β)}, xs.lookup a = some b → (a, b) ∈ xs
  | (x, y) :: xs, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)

theorem reads_sound {φ : Nat → Val} {ps : Places} {e : Refine.Env Val} {t : List (Refine.Env Val)}
    (v : Valued φ ps (e :: t)) : ∀ {args cs : List Nat}, ps.reads args = some cs →
      e.get args = some (cs.map φ) ∧ ∀ c ∈ cs, ∃ x ∈ ps, x.2 = c
  | [], cs, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: as, cs, h => by
    simp only [Places.reads, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, ds, hd, eq⟩ := h
    cases eq
    have mem := lookup_mem hc
    have x := v _ mem
    simp only [look, List.getElem?_cons_zero, Option.bind_some] at x
    obtain ⟨g, m⟩ := reads_sound v hd
    refine ⟨?_, fun d md => ?_⟩
    · simp only [Refine.Env.get, List.mapM_cons, x] at g ⊢; simp [g]
    · rcases List.mem_cons.mp md with rfl | md
      · exact ⟨_, mem, rfl⟩
      · exact m d md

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

/-- Binding results keeps the places right. -/
theorem bind_sound {φ ψ : Nat → Val} {n : Nat} {ps : Places} {e : Refine.Env Val}
    {t : List (Refine.Env Val)} {args xs rs : List Nat} {outs : List Val}
    (v : Valued φ ps (e :: t)) (below : ∀ x ∈ ps, x.2 < n)
    (same : ∀ c < n, ψ c = φ c) (res : rs.map ψ = outs) (len : outs.length = xs.length)
    (d : xs.Nodup) : Valued ψ (ps.bind args xs rs) ((e.drop args).setAll xs outs :: t) := by
  intro c m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨⟨x, r⟩, m', rfl⟩ := List.mem_map.mp m
    obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp m'
    rw [List.length_zip] at lt
    rw [List.getElem_zip] at eq
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ eq
    have value : outs[i]? = some (ψ r) := by
      rw [← res, List.getElem?_map, List.getElem?_eq_getElem (by omega), e2]; rfl
    simp only [look, List.getElem?_cons_zero, Option.bind_some]
    rw [find_setAll d len (i := i) (by rw [List.getElem?_eq_getElem (by omega), e1])]
    exact value
  · obtain ⟨m, st⟩ := List.mem_filter.mp m
    rw [look_stays st, same _ (below c m)]
    exact v c m

/-- What a silent move gives. -/
private def Moved (o : Others) (φ : Nat → Val) (fresh : Nat) (names : Names) (facts : Facts) (a : Alone)
    (r : List (Frame Val)) (e2 : Refine.Env Val) (k2 : List (Frame Val)) : Prop :=
  ∃ es2 ψ, Side a.held e2 k2 r es2 ∧ (∀ c < fresh, ψ c = φ c) ∧ Valued ψ a.places es2 ∧
    Names.Hold o ψ (a.names ++ names) ∧ Facts.Hold ψ (a.facts ++ facts)

/-- The silent move happens, and the places and names are right afterwards. -/
theorem alone_glide {eqs : List Equation} {i fresh : Nat} {held : Opened} {ps : Places} {names : Names} {facts : Facts} {a : Alone}
    (h : alone eqs decl p i held ps names facts fresh = some a) {φ : Nat → Val}
    {e : Refine.Env Val} {k r : List (Frame Val)} {es : List (Refine.Env Val)}
    (side : Side held e k r es) (v : Valued φ ps es) (small : ∀ x ∈ ps, x.2 < fresh)
    (hold : names.Hold o φ) (below : ∀ x ∈ names, x.1 < fresh ∧ x.2.under fresh = true)
    (hf : facts.Hold φ) (belowFs : ∀ x ∈ facts, x.1 < fresh ∧ x.2.below fresh = true) :
    ∃ e2 k2, Glide (model o decl) p i e k a.to e2 k2 ∧ Moved o φ fresh names facts a r e2 k2 := by
  obtain ⟨fs, rfl, rfl, rfl⟩ := side
  unfold alone at h
  split at h
  · rename_i t row
    cases h
    exact ⟨e, _, .skip row, _, φ, ⟨fs, rfl, rfl, rfl⟩, fun _ _ => rfl, v, hold, hf⟩
  · rename_i lib site args brs row
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, cs, hr, ⟨b, rs, new, more⟩, hs, ⟨t, xs⟩, br, h⟩ := h
    split at h
    · rename_i c
      obtain ⟨len, nodup⟩ := c
      cases h
      obtain ⟨get, mem⟩ := reads_sound v hr
      have cl : ∀ c ∈ cs, c < fresh := fun c m => by obtain ⟨x, mx, rfl⟩ := mem c m; exact small x mx
      obtain ⟨act, outs, ψ, hact, gives, res, same, hnew, hmore⟩ :=
        d.moves_sound hd hs hold hf belowFs cl below
      have width : outs.length = xs.length := by rw [← res, List.length_map, len]
      refine ⟨_, _, .pass row hact get gives br width, _, ψ, ⟨fs, rfl, rfl, rfl⟩, same,
        bind_sound v small same res width nodup, fun x m => ?_, fun x m => ?_⟩
      rotate_left
      · rcases List.mem_append.mp m with m | m
        · exact hmore x m
        · rw [same _ (belowFs x m).1]; exact (hf x m).congr same (belowFs x m).2
      rcases List.mem_append.mp m with m | m
      · exact hnew x m
      · rw [Ex.eval_congr same (below x m).2, same _ (below x m).1]; exact hold x m
    · cases h
  · rename_i entry params args xs row
    split at h
    · rename_i c
      obtain ⟨len, nodup, hr⟩ := c
      cases h
      obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
      obtain ⟨get, _⟩ := reads_sound v hr
      have width := get_length get
      refine ⟨_, _, .call row get (width.trans len), _, φ,
        ⟨⟨i + 1, e.drop args, xs⟩ :: fs, rfl, rfl, rfl⟩, fun _ _ => rfl, fun y m => ?_, hold, hf⟩
      obtain ⟨⟨⟨d, x⟩, c⟩, mx, eq⟩ := List.mem_filterMap.mp m
      obtain ⟨z, s, rfl⟩ := Option.map_eq_some_iff.mp eq
      have l := v _ mx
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
        obtain ⟨len, nodup, hr⟩ := c
        cases h
        obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
        obtain ⟨get, _⟩ := reads_sound v hr
        have width := get_length get
        refine ⟨_, _, .ret row get (width.trans len), _, φ, ⟨fs, rfl, rfl, rfl⟩, fun _ _ => rfl,
          fun y m => ?_, hold, hf⟩
        obtain ⟨⟨⟨d, x⟩, c⟩, mx, eq⟩ := List.mem_filterMap.mp m
        obtain ⟨z, s, rfl⟩ := Option.map_eq_some_iff.mp eq
        have l := v _ mx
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

/-- The refund happens, and the places are right afterwards. -/
theorem regains_sound {i site : Nat} {held : Opened} {ps : Places} {a : Alone}
    (h : regains decl p i held ps = some (site, a)) {φ : Nat → Val} {fresh : Nat}
    {e : Refine.Env Val} {k r : List (Frame Val)} {es : List (Refine.Env Val)}
    (side : Side held e k r es) (v : Valued φ ps es) (small : ∀ x ∈ ps, x.2 < fresh) :
    ∃ e2 es2, Regain (model o decl) p i e site a.to e2 ∧ Side a.held e2 k r es2 ∧
      Valued φ a.places es2 := by
  obtain ⟨fs, rfl, rfl, rfl⟩ := side
  unfold regains at h
  split at h
  · rename_i lib s args t xs row
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hr, h⟩ := h
    split at h
    · rename_i c
      obtain ⟨known, len, nodup⟩ := c
      cases h
      obtain ⟨get, _⟩ := reads_sound v hr
      have width := (get_length get).trans len
      exact ⟨_, _, .mk row (by simp [model, known, Op.act]) get width,
        ⟨fs, rfl, rfl, rfl⟩, bind_sound v small (fun _ _ => rfl) rfl width nodup⟩
    · cases h
  · cases h

/-! ## Common moves -/

/-- The value that a class of a node stands for. -/
def stands (o : Others) (μ : List (Nat × Ex)) (φ : Nat → Val) (c : Nat) : Val :=
  ((μ.lookup c).bind (·.eval o φ)).getD .nil

private theorem stands_eq {μ : List (Nat × Ex)} {φ : Nat → Val} {a : Nat} {e : Ex} {v : Val}
    (h : μ.lookup a = some e) (ev : e.eval o φ = some v) : stands o μ φ a = v := by
  simp [stands, h, ev]

private theorem stands_cls {μ : List (Nat × Ex)} {φ : Nat → Val} {a b : Nat}
    (h : μ.lookup a = some (.cls b)) : stands o μ φ a = φ b := stands_eq h rfl

private theorem gives_sound {φ ψ : Nat → Val} {μ : List (Nat × Ex)} {v : Val}
    (same : ∀ {a b}, μ.lookup a = some (.cls b) → ψ a = φ b) : ∀ {f g : Fact},
    f.gives μ g = true → f.Holds φ v → g.Holds ψ v
  | .low .., .low .., h, a | .high .., .high .., h, a => fun n e => by
    simp only [Fact.gives, decide_eq_true_eq] at h
    have := a n e; omega
  | .settles c m, .settles c' m', h, a => fun x y hi lo e ok lt n g => by
    simp only [Fact.gives, decide_eq_true_eq] at h
    simp only [same h.1] at g
    exact Nat.le_trans (a x y hi lo e ok lt n g) h.2
  | .low .., .high .., h, _ | .low .., .settles .., h, _ | .high .., .low .., h, _
  | .high .., .settles .., h, _ | .settles .., .low .., h, _ | .settles .., .high .., h, _ => by
    cases h

/-! ## The relation that a graph describes -/

/-- Paired configurations. -/
def related (o : Others) (nodes : Array Node) : Paired Val := fun c i e k j e' k' r r' =>
  ∃ (n : Node) (φ : Nat → Val) (es es' : List (Refine.Env Val)), nodes[c]? = some n ∧ n.src = i ∧
    n.tgt = j ∧ Side n.held e k r es ∧ Side n.held' e' k' r' es' ∧ n.facts.Hold φ ∧ n.names.Hold o φ ∧
    Valued φ n.old es ∧ Valued φ n.new es'

theorem fitsAt_sound {nodes : Array Node} {c : Nat} {n : Node} {old new : Places} {held held' : Opened}
    {facts : Facts} {names : Names} (at_ : nodes[c]? = some n)
    (h : n.fitsAt old new held held' facts names = true)
    {φ : Nat → Val} {e e' : Refine.Env Val} {k k' r r' : List (Frame Val)}
    {es es' : List (Refine.Env Val)} (s : Side held e k r es) (s' : Side held' e' k' r' es')
    (hold : facts.Hold φ) (hn : names.Hold o φ) (v : Valued φ old es) (v' : Valued φ new es') :
    related o nodes c n.src e k n.tgt e' k' r r' := by
  unfold Node.fitsAt at h
  generalize n.match old new names = μ at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, ho, hw, hf, hm⟩ := h
  have places {ts ss : Places} {es : List (Refine.Env Val)} (h : (ts.all fun t => match μ.lookup t.2 with
      | some (.cls c) => ss.any fun s => s.1 = t.1 ∧ names.equal s.2 c
      | _ => false) = true) (v : Valued φ ss es) : Valued (stands o μ φ) ts es := by
    intro x m
    have := List.all_eq_true.mp h x m
    split at this
    · rename_i d hd
      simp only [stands_cls hd]
      obtain ⟨y, my, ok⟩ := List.any_eq_true.mp this
      simp only [decide_eq_true_eq] at ok
      rw [← ok.1, ← Names.equal_eq hn ok.2]
      exact v _ my
    · cases this
  refine ⟨n, stands o μ φ, es, es', at_, rfl, rfl, s, s', ?_, ?_, places ho v, places hw v'⟩
  · intro x m
    have := List.all_eq_true.mp hf x m
    split at this
    · rename_i d hd
      obtain ⟨y, my, ok⟩ := List.any_eq_true.mp this
      simp only [decide_eq_true_eq] at ok
      obtain ⟨eq, gives⟩ := ok
      have := gives_sound (φ := φ) (ψ := stands o μ φ) stands_cls gives (hold y my)
      rw [Names.equal_eq hn eq] at this
      simpa only [stands_cls hd] using this
    · cases this
  · intro x m
    have := List.all_eq_true.mp hm x m
    split at this
    · rename_i d y hd hy
      rw [stands_cls hd]
      exact Ex.subst_eval (fun a b v h ev => stands_eq h ev) hy (Names.tells_eval hn this)
    · cases this

theorem Names.one_eval {φ : Nat → Val} {ns : Names} (hn : ns.Hold o φ) (c : Nat) :
    φ (ns.one c) = φ c := by
  unfold Names.one
  cases h : ns.twins.lookup c with
  | none => rfl
  | some d =>
    obtain ⟨x, mx, hx⟩ := List.mem_filterMap.mp (lookup_mem h)
    split at hx
    · rename_i y hy
      split at hx
      · cases hx
      · cases hx
        have e : y.2 = x.2 := by simpa using List.find?_some hy
        have := hn y (List.mem_of_find?_eq_some hy)
        rw [e] at this
        exact Option.some.inj (this.symm.trans (hn x mx))
    · cases hx

theorem fits_sound {nodes : Array Node} {c : Nat} {n : Node} {old new : Places} {held held' : Opened}
    {facts : Facts} {names : Names} (at_ : nodes[c]? = some n)
    (h : n.fits old new held held' facts names = true)
    {φ : Nat → Val} {e e' : Refine.Env Val} {k k' r r' : List (Frame Val)}
    {es es' : List (Refine.Env Val)} (s : Side held e k r es) (s' : Side held' e' k' r' es')
    (hold : facts.Hold φ) (hn : names.Hold o φ) (v : Valued φ old es) (v' : Valued φ new es') :
    related o nodes c n.src e k n.tgt e' k' r r' := by
  have one := Names.one_eval hn
  have places {ps : Places} {es : List (Refine.Env Val)} (v : Valued φ ps es) :
      Valued φ (ps.map fun x => (x.1, names.one x.2)) es := by
    intro x m
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
    simpa only [one] using v y my
  simp only [Node.fits, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact fitsAt_sound at_ h s s' hold hn v v'
  refine fitsAt_sound at_ h s s' ?_ ?_ (places v) (places v')
  · intro x m
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
    have := hold y my
    show Fact.Holds φ (φ (names.one y.1)) (y.2.map names.one)
    rw [one]
    cases hy : y.2 <;> simp only [hy, Fact.map, Fact.Holds, one] at this ⊢ <;> exact this
  · intro x m
    obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
    show Ex.eval o φ ((y.2.rename (some <| names.one ·)).getD y.2) = some (φ (names.one y.1))
    rw [one]
    cases hr : y.2.rename (some <| names.one ·) with
    | none => exact hn y my
    | some z =>
      have := Ex.rename_eval (o := o) (φ := φ) (ψ := φ) (fun a b h => by cases h; exact (one a).symm) hr
      exact this.symm.trans (hn y my)

theorem below_sound {n : Node} (h : n.below n.fresh = true) :
    (∀ x ∈ n.old, x.2 < n.fresh) ∧ (∀ x ∈ n.new, x.2 < n.fresh) ∧
      (∀ x ∈ n.facts, x.1 < n.fresh ∧ x.2.below n.fresh = true) ∧
      ∀ x ∈ n.names, x.1 < n.fresh ∧ x.2.under n.fresh = true := by
  simp only [Node.below, decide_eq_true_eq] at h
  exact ⟨fun c m => by simpa using List.all_eq_true.mp h.1 c m,
    fun c m => by simpa using List.all_eq_true.mp h.2.1 c m,
    fun x m => by simpa using List.all_eq_true.mp h.2.2.1 x m,
    fun x m => by simpa using List.all_eq_true.mp h.2.2.2 x m⟩

/-- The cursors of a function keep their classes, and its results have new ones. -/
private theorem call_classes {φ : Nat → Val} {lib k b n fresh : Nat} {cs : List Nat} {outs : List Val}
    (kl : ¬cs.length < k) (small : ∀ c ∈ cs, c < fresh)
    (call : o.call lib k (cs.map φ) = some (b, outs)) (len : outs.length = n) :
    (cs.take k ++ (List.range (n - k)).map (fresh + k + ·)).map (extend φ fresh outs) = outs := by
  obtain ⟨⟨b', ys⟩, _, e⟩ := Option.map_eq_some_iff.mp call
  cases e
  dsimp only at len ⊢
  have width : ((cs.map φ).take k).length = k := by simp; omega
  rw [List.map_append]
  congr 1
  · rw [← List.map_take]
    exact List.map_congr_left fun c m => extend_old (small c (List.mem_of_mem_take m))
  · refine List.ext_getElem? fun j => ?_
    simp only [List.length_append, width] at len
    by_cases lt : j < ys.length
    · rw [List.map_map, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
        List.getElem?_eq_getElem lt]
      simp only [Function.comp, Nat.add_assoc]
      rw [extend_new (v := ys[j])]
      rw [List.getElem?_append_right (by omega), width, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem lt]
    · rw [List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega),
        List.getElem?_eq_none (by omega)]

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
  | function k =>
    simp only [learn]
    split
    · exact other
    · rename_i kl
      refine ⟨?_, Facts.hold_nil⟩
      simp only [model, hd, Option.some.injEq] at hact
      subst hact
      obtain ⟨m, _, _, _, _, _, _, does⟩ := may
      refine call_classes (o := o) (lib := lib) (b := b) kl small ?_ len
      cases does with
      | pure g => split at g <;> exact g
  | total k r =>
    simp only [learn]
    split
    · exact other
    · rename_i kl
      refine ⟨?_, Facts.hold_nil⟩
      simp only [model, hd, Option.some.injEq] at hact
      subst hact
      obtain ⟨m, _, _, _, _, _, _, does⟩ := may
      refine call_classes (o := o.full r) (lib := lib) (b := b) kl small ?_ len
      cases does with
      | pure g => split at g <;> exact g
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
  | function _ | total _ _ | squash | other =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; trivial

theorem Decl.pays_sound {d : Decl} {lib : Nat} (hd : decl lib = some d) {act : Act Val}
    (hact : model o decl lib = some act) {k k' r r' : Lead} {b : Nat} (h : d.pays k k' r b r' = true)
    {π : Nat → Nat} {n n' : Nat} (hk : k.worth π = n) (hk' : k'.worth π = n') :
    act.Pays n n' (r.worth π) b (r'.worth π) := by
  have zero : Lead.worth π [] = 0 := rfl
  cases d with
  | known op =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    cases op with
    | withdraw =>
      simp only [pays, decide_eq_true_eq] at h
      have x := Lead.le_sound π h.1
      have y := Lead.le_sound π h.2
      rw [Lead.worth_add] at x
      refine ⟨by omega, ?_⟩
      split at y
      · rename_i z; rw [Lead.worth_sub, Lead.worth_add] at y; simp only [z, ↓reduceIte]; omega
      · rename_i z; simp only [z, ↓reduceIte]; exact y
    | refund =>
      have y := Lead.le_sound π (by simpa only [pays] using h)
      rw [Lead.worth_sub, Lead.worth_add] at y
      simp only [Op.act, Act.Pays]; omega
    | _ => exact Lead.le_sound π (by simpa only [pays] using h)
  | syscall widths =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    simp only [pays, decide_eq_true_eq] at h
    exact ⟨zero ▸ Lead.le_sound π h.1, Lead.le_sound π h.2⟩
  | function _ | total _ _ | squash | other =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; exact Lead.le_sound π (by simpa only [pays] using h)

private theorem params_sound {ps : List Nat} {vs : List Val} (d : ps.Nodup) (len : vs.length = ps.length) :
    Valued (fun i => (vs[i]?).getD .token) (params ps) [.ofList ps vs] := by
  intro x m
  obtain ⟨⟨a, i⟩, m', rfl⟩ := List.mem_map.mp m
  have ha := List.mk_mem_zipIdx_iff_getElem?.mp m'
  have lt : i < vs.length := len ▸ (List.getElem?_eq_some_iff.mp ha).1
  simp only [look, List.getElem?_cons_zero, Option.bind_some, Refine.Env.ofList]
  rw [find_setAll d len ha, List.getElem?_eq_getElem lt]; rfl

theorem enters_sound {nodes : Array Node} {c : Nat} {n : Node} (at_ : nodes[c]? = some n)
    {entry entry' : Nat} {ps ps' : List Nat} (h : n.enters entry entry' ps ps' = true) {vs : List Val}
    (len : vs.length = ps.length) (K K' : List (Frame Val)) :
    related o nodes c entry (.ofList ps vs) K entry' (.ofList ps' vs) K' K K' := by
  simp only [Node.enters, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl, h1, h2, h3, h4, h5, h6, d, d', l⟩ := h
  exact ⟨n, fun i => (vs[i]?).getD .token, _, _, at_, rfl, rfl, ⟨[], rfl, h1.symm, rfl⟩,
    ⟨[], rfl, h2.symm, rfl⟩, h3 ▸ Facts.hold_nil, h4 ▸ Names.hold_nil, h5 ▸ params_sound d len,
    h6 ▸ params_sound d' (len.trans l)⟩

/-- Facts and names stay true when new classes get values. -/
private theorem keeps {n : Node} (below : n.below n.fresh = true) {φ : Nat → Val} {outs : List Val}
    (hold : n.facts.Hold φ) (hn : n.names.Hold o φ) :
    n.facts.Hold (extend φ n.fresh outs) ∧ n.names.Hold o (extend φ n.fresh outs) := by
  obtain ⟨_, _, bf, bn⟩ := below_sound below
  refine ⟨fun x m => ?_, fun x m => ?_⟩
  · rw [extend_old (bf x m).1]
    exact (hold x m).congr (fun c lt => extend_old lt) (bf x m).2
  · rw [Ex.eval_congr (fun c lt => extend_old lt) (bn x m).2, extend_old (bn x m).1]; exact hn x m

theorem resumes_sound {nodes : Array Node} {c : Nat} {n m : Node} (at_ : nodes[c]? = some m)
    {args args' xs xs' : List Nat} (h : n.resumes m args args' xs xs' = true)
    (below : n.below n.fresh = true) {φ : Nat → Val} {e e' : Refine.Env Val}
    {k k' r r' : List (Frame Val)} {es es' : List (Refine.Env Val)} (s : Side n.held e k r es)
    (s' : Side n.held' e' k' r' es') (hold : n.facts.Hold φ) (hn : n.names.Hold o φ)
    (v : Valued φ n.old es) (v' : Valued φ n.new es')
    {outs : List Val} (len : outs.length = xs.length) :
    related o nodes c (n.src + 1) ((e.drop args).setAll xs outs) k (n.tgt + 1)
      ((e'.drop args').setAll xs' outs) k' r r' := by
  simp only [Node.resumes, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, d, d', _, fit⟩ := h
  rw [← h1, ← h2]
  obtain ⟨fs, rfl, hh, rfl⟩ := s
  obtain ⟨fs', rfl, hh', rfl⟩ := s'
  obtain ⟨b1, b2, _, _⟩ := below_sound below
  obtain ⟨k1, k2⟩ := keeps (outs := outs) below hold hn
  have res : ((List.range xs.length).map (n.fresh + ·)).map (extend φ n.fresh outs) = outs := by
    rw [← len]; exact fresh_classes
  exact fits_sound at_ fit ⟨fs, rfl, hh, rfl⟩ ⟨fs', rfl, hh', rfl⟩ k1 k2
    (bind_sound v b1 (fun c lt => extend_old lt) res len d)
    (bind_sound v' b2 (fun c lt => extend_old lt) res (len.trans h3) d')

/-! ## Lines -/

section Lines

variable {n m : Node} {φ : Nat → Val} (below : n.below n.fresh = true) (hold : n.facts.Hold φ)
  (hn : n.names.Hold o φ)

/-- The classes as arguments. -/
private def actuals (φ : Nat → Val) (fresh : Nat) : Actuals := (List.range fresh).map φ

private theorem actuals_at {fresh c : Nat} (lt : c < fresh) : (actuals φ fresh).at c = φ c := by
  simp [actuals, Actuals.at, List.getElem?_range lt]

include hn in
private theorem start_eval {c : Nat} (lt : c < n.fresh) :
    (n.names.start c).eval (actuals φ n.fresh) = φ c := by
  have plain : (Sv.param c).eval (actuals φ n.fresh) = φ c := actuals_at lt
  unfold Names.start
  split
  · rename_i d v hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨rfl, _⟩ := hp
    have value := hn _ (List.mem_of_find?_eq_some hf)
    simp only [Ex.eval, Option.some.injEq] at value
    cases hv : Sv.ofVal v with
    | none => exact plain
    | some s => rw [← value]; exact Sv.eval_ofVal _ hv
  · exact plain

include hold in
private theorem caps_hold : Caps.Hold (actuals φ n.fresh) n.facts.caps := by
  have value (i : Nat) : (actuals φ n.fresh).at i = φ i ∨ (actuals φ n.fresh).at i = .token := by
    by_cases lt : i < n.fresh
    · exact .inl (actuals_at lt)
    · exact .inr (by
        have : (List.range n.fresh)[i]? = none := List.getElem?_eq_none (by simpa using lt)
        simp [actuals, Actuals.at, this])
  constructor
  · intro i j b h
    rcases value i with e | e
    · rw [e]
      unfold Val.limb
      split
      · rename_i lo hi eq
        refine Nat.le_trans (Nat.mod_le _ _) ?_
        unfold Facts.caps at h
        by_cases z : j = 0
        · subst z
          simp only [Nat.zero_min, show ¬ (0 : Nat) = 1 by decide, ite_false] at h
          exact (Facts.low_sound hold (by rw [eq]; rfl)).2 _ h
        · rw [show min j 1 = 1 by omega] at h
          simp only [ite_true] at h
          simp only [z, ite_false]
          exact (Facts.high_sound hold (by rw [eq]; rfl)).2 _ h
      · exact Nat.zero_le _
    · rw [e]; exact Nat.zero_le _
  · intro i b h
    simp only [Facts.caps, show ¬ (2 : Nat) = 1 by decide, ite_false] at h
    rcases value i with e | e
    · rw [e]
      unfold Val.num; split
      · rename_i x eq
        exact (Facts.low_sound hold (by rw [eq]; rfl)).2 _ h
      · exact Nat.zero_le _
    · rw [e]; exact Nat.zero_le _

include hn in
private theorem vars_rep {ps : Places} {e : Refine.Env Val} {t : List (Refine.Env Val)}
    (small : ∀ x ∈ ps, x.2 < n.fresh) (v : Valued φ ps (e :: t)) :
    Rep (actuals φ n.fresh) (ps.vars n.names) e := by
  intro x s h
  have mem : (x, s) ∈ ps.vars n.names := by
    revert h
    generalize ps.vars n.names = env
    intro h
    induction env with
    | nil => cases h
    | cons a env ih =>
      obtain ⟨y, a⟩ := a
      simp only [Refine.Env.find?] at h ih
      split at h
      · rename_i e; cases h; rw [e]; exact .head _
      · exact .tail _ (ih h)
  obtain ⟨⟨⟨d, y⟩, c⟩, m, eq⟩ := List.mem_filterMap.mp mem
  simp only at eq
  split at eq
  · rename_i z; subst z
    cases eq
    rw [start_eval hn (small _ m)]
    simpa only [look, List.getElem?_cons_zero, Option.bind_some] using v _ m
  · cases eq

include hn in
private theorem after_look {ps : Places} {e e2 : Refine.Env Val} {t : List (Refine.Env Val)} {env : Vars}
    (small : ∀ x ∈ ps, x.2 < n.fresh) (v : Valued φ ps (e :: t))
    (rep : Rep (actuals φ n.fresh) env e2) {x : Slot} {s : Sv}
    (h : ps.after n.names env x = some s) :
    look (e2 :: t) x = some (s.eval (actuals φ n.fresh)) := by
  obtain ⟨d, x⟩ := x
  unfold Places.after at h
  split at h
  · rename_i z; simp only at z; subst z
    exact rep _ _ h
  · rename_i z
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    have mem := lookup_mem hc
    rw [start_eval hn (small _ mem)]
    cases d with
    | zero => exact (z rfl).elim
    | succ d => exact v _ mem

include below hold in
private theorem has_sound {s : Sv} {f : Fact} (h : s.has n.facts.caps n.facts f = true)
    (χ : Nat → Val) : f.Holds χ (s.eval (actuals φ n.fresh)) := by
  have caps := caps_hold hold
  unfold Sv.has at h
  split at h
  · rename_i c f
    obtain ⟨y, my, ok⟩ := List.any_eq_true.mp h
    simp only [decide_eq_true_eq] at ok
    obtain ⟨rfl, gives⟩ := ok
    have lt := ((below_sound below).2.2.1 _ my).1
    simp only [Sv.eval, actuals_at lt]
    have := gives_sound (ψ := fun _ => φ 0) (fun h => by cases h) gives (hold y my)
    revert this gives
    cases f with
    | settles a b => intro gives; cases y with | mk _ f => cases f <;> simp [Fact.gives] at gives
    | _ => exact fun _ => id
  · rename_i t b
    intro x e; cases e
    exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Tm.under_sound caps h)⟩
  · rename_i t _ b
    intro x e; cases e
    exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Tm.under_sound caps h)⟩
  · rename_i _ t b
    intro x e; cases e
    exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (Tm.under_sound caps h)⟩
  · cases h

theorem needs_sound {xs ys : List Need} (h : sameNeeds xs ys = true) (ρ : Actuals) :
    decide (∀ d ∈ xs, d.met ρ = true) = decide (∀ d ∈ ys, d.met ρ = true) := by
  simp only [sameNeeds, decide_eq_true_eq] at h
  obtain ⟨a, b⟩ := h
  refine decide_eq_decide.mpr ⟨fun f d m => f d ?_, fun f d m => f d ?_⟩
  · simpa using List.all_eq_true.mp b d m
  · simpa using List.all_eq_true.mp a d m

include below hold hn in
/-- The end of two lines is the pair that the next node describes. -/
theorem lands_sound {nodes : Array Node} {c : Nat} (at_ : nodes[c]? = some m) {env env' : Vars}
    (h : n.lands m env env' = true) {e e' e2 e2' : Refine.Env Val} {k k' r r' : List (Frame Val)}
    {es es' : List (Refine.Env Val)} (s : Side n.held e k r es) (s' : Side n.held' e' k' r' es')
    (v : Valued φ n.old es) (v' : Valued φ n.new es')
    (rep : Rep (actuals φ n.fresh) env e2) (rep' : Rep (actuals φ n.fresh) env' e2') :
    related o nodes c m.src e2 k m.tgt e2' k' r r' := by
  obtain ⟨b1, b2, _, bn⟩ := below_sound below
  obtain ⟨fs, rfl, hh, rfl⟩ := s
  obtain ⟨fs', rfl, hh', rfl⟩ := s'
  unfold Node.lands at h
  generalize (m.old.filterMap (fun t => (n.old.after n.names env t.1).map (t.2, ·)) ++
    m.new.filterMap fun t => (n.new.after n.names env' t.1).map (t.2, ·)) = μ at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, ho, hw, hf, hm⟩ := h
  let ψ : Nat → Val := fun c => ((μ.lookup c).getD .nil).eval (actuals φ n.fresh)
  have at_ψ {c : Nat} {s : Sv} (h : μ.lookup c = some s) : ψ c = s.eval (actuals φ n.fresh) := by
    simp only [ψ, h, Option.getD_some]
  refine ⟨m, ψ, _, _, at_, rfl, rfl, ⟨fs, rfl, hh.trans h1.symm, rfl⟩, ⟨fs', rfl, hh'.trans h2.symm, rfl⟩,
    fun x mx => ?_, fun x mx => ?_, fun x mx => ?_, fun x mx => ?_⟩
  · have := List.all_eq_true.mp hf x mx
    split at this
    · rename_i s hs
      rw [at_ψ hs]; exact has_sound below hold this ψ
    · cases this
  · have := List.all_eq_true.mp hm x mx
    split at this
    · rename_i hs
      split at this
      · rename_i ex' hr
        have mem := List.contains_iff_mem.mp this
        rw [at_ψ hs, Ex.rename_eval (φ := φ) (fun a b h => ?_) hr, hn _ mem]
        · exact congrArg some (actuals_at (bn _ mem).1).symm
        · split at h
          · rename_i d hd
            split at h
            · rename_i lt
              cases h
              rw [at_ψ hd]
              exact actuals_at lt
            · cases h
          · cases h
      · cases this
    · rename_i hs lit
      simp only [decide_eq_true_eq] at this
      rw [at_ψ hs, Sv.eval_ofVal _ this, lit]; rfl
    · cases this
  · have := List.all_eq_true.mp ho x mx
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨some_, eq⟩ := this
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp some_
    rw [at_ψ hs]
    exact after_look hn b1 v rep (eq ▸ hs)
  · have := List.all_eq_true.mp hw x mx
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨some_, eq⟩ := this
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp some_
    rw [at_ψ hs]
    exact after_look hn b2 v' rep' (eq ▸ hs)

end Lines


theorem known_sound : ∀ lib op, known decl lib = some op → model o decl lib = some op.act := by
  intro lib op h
  unfold known at h
  split at h
  · rename_i eq; cases h; simp [model, eq]
  · cases h

/-- **An accepted graph is an improvement** in the sense of `Matched`, for every meaning of the
declarations that the verifier does not interpret, for all prices of the builtins and for every list
of proved equations. -/
theorem accepted {eqs : List Equation} {t t' : Tariff} {laws : Array Law} {swaps : Array Swap} {nodes : Array Node}
    {fuel : Nat} {entries : List Nat}
    (h : accepts eqs decl p q t t' laws swaps nodes fuel entries = true) (shaped : o.Shaped decl)
    (π : Nat → Nat) (decode : List Val → Ending) :
    Matched (model o decl) decode p q (t.price π) (t'.price π) (related o nodes)
      ⟨fun c => (nodes[c]?.map (·.here.worth π)).getD 0, fun c => (nodes[c]?.map (·.exit.worth π)).getD 0⟩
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
      refine ⟨?_, c, by simp only [at_]; exact Lead.le_sound π this.2.1,
        by simp only [at_]; exact Lead.le_sound π this.2.2,
        fun args len => enters_sound at_ this.1 len [] []⟩
      have := this.1
      simp only [Node.enters, decide_eq_true_eq] at this
      exact this.2.2.2.2.2.2.2.2.2.2
    · cases this
  · intro c i e k j e' k' r r' ⟨n, φ, es, es', at_, hi, hj, s, s', hold, hn', v, v'⟩
    subst hi hj
    obtain ⟨lt, eqn⟩ := Array.getElem?_eq_some_iff.mp at_
    have ok := Array.all_eq_true.mp hn c lt
    rw [eqn] at ok
    simp only [Node.ok, Bool.and_eq_true] at ok
    obtain ⟨below, ok⟩ := ok
    obtain ⟨b1, b2, bf, bn⟩ := below_sound below
    split at ok
    · -- the same operation
      rename_i next _
      split at ok
      · rename_i lib site args brs lib' site' args' brs' row row'
        split at ok
        · rename_i d cs hd hr
          simp only [decide_eq_true_eq] at ok
          obtain ⟨sameLib, hr', l1, l2, r1, r2, all⟩ := ok
          obtain ⟨fs, rfl, hh, rfl⟩ := s
          obtain ⟨fs', rfl, hh', rfl⟩ := s'
          obtain ⟨g, mem⟩ := reads_sound v hr
          obtain ⟨g', _⟩ := reads_sound v' hr'
          have means : model o decl lib' = model o decl lib := by
            rcases sameLib with rfl | ⟨kn, hd'⟩
            · rfl
            · cases d with
              | known op => simp [model, hd, hd']
              | _ => cases kn
          refine .op row row' means g g' fun act hact => ⟨d.ready_sound shaped hd hact r1,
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
                List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l1 ▸ lt), w,
                ⟨⟨?_, ?_⟩, fun _ _ => id⟩, fun len => ?_⟩
              · simp only [at_, hm]; exact Lead.le_sound π ex
              · simp only [at_, hm]
                exact Decl.pays_sound hd hact pay (t.cost_worth π _) (t'.cost_worth π _)
              · have small : ∀ c ∈ cs, c < n.fresh := fun c m => by
                  obtain ⟨x, mx, rfl⟩ := mem c m; exact b1 x mx
                obtain ⟨res, new⟩ := Decl.learn_sound (o := o) hd hact hold small bf may len
                have named := Decl.names_sound (o := o) hd hact hn' small bn may len
                have formed := Decl.forms_sound (o := o) hd hact hn' small bn may
                obtain ⟨k1, k2⟩ := keeps (outs := outs) below hold hn'
                rw [← m1, ← m2]
                refine fits_sound (φ := extend φ n.fresh outs) hm fit ⟨fs, rfl, hh, rfl⟩
                  ⟨fs', rfl, hh', rfl⟩ (fun x mx => ?_) (fun x mx => ?_)
                  (bind_sound v b1 (fun c lt => extend_old lt) res len nd)
                  (bind_sound v' b2 (fun c lt => extend_old lt) res (len.trans w) nd')
                · exact (List.mem_append.mp mx).elim (new x) (k1 x)
                · exact (List.mem_append.mp mx).elim
                    (fun mx => (List.mem_append.mp mx).elim (named x) (k2 x)) (formed x)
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
        obtain ⟨hr, hr', len, ent, res, pay, pay'⟩ := ok
        obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
        obtain ⟨g, g', _⟩ : e.get args = some (cs.map φ) ∧ e'.get args' = some (cs.map φ) ∧ True := by
          obtain ⟨fs, rfl, hh, rfl⟩ := s
          obtain ⟨fs', rfl, hh', rfl⟩ := s'
          exact ⟨(reads_sound v hr).1, (reads_sound v' (hr'.trans hr)).1, trivial⟩
        have width := (get_length g).trans len
        have ent' := ent
        simp only [Node.enters, decide_eq_true_eq] at ent'
        have res' := res
        simp only [Node.resumes, decide_eq_true_eq] at res'
        refine .call row row' g g' width (width.trans ent'.2.2.2.2.2.2.2.2.2.2) ⟨?_, ?_, ?_⟩
          (fun K K' => enters_sound ha ent width K K') fun outs _ same => by
            cases same
            exact ⟨by rw [res'.2.2.1], fun l => ⟨resume, ⟨Int.le_refl _, Int.le_refl _⟩,
              fun _ _ => id, resumes_sound hm res below s s' hold hn' v v' l⟩⟩
        · simp only [at_, ha]; exact Lead.le_sound π pay
        · have := Lead.le_sound π pay'
          rw [Lead.worth_add, Lead.worth_sub] at this
          simp only [at_, ha, hm]; exact this
        · simp only [at_, hm]; exact Lead.le_sound π res'.2.2.2.2.2.1
      · cases ok
    · -- another function with the same results
      rename_i item resume _
      split at ok
      · rename_i entry ps args xs entry' ps' args' xs' sw m row row' hsw hm
        split at ok
        · rename_i l cs hl hr
          simp only [decide_eq_true_eq] at ok
          obtain ⟨hr', rfl, rfl, rfl, rfl, len, len', wid, app, res, pay⟩ := ok
          obtain ⟨g, g', _⟩ : e.get args = some (cs.map φ) ∧ e'.get args' = some (cs.map φ) ∧ True := by
            obtain ⟨fs, rfl, hh, rfl⟩ := s
            obtain ⟨fs', rfl, hh', rfl⟩ := s'
            exact ⟨(reads_sound v hr).1, (reads_sound v' hr').1, trivial⟩
          have width := (get_length g).trans len
          have width' := (get_length g).trans len'
          obtain ⟨lt2, eqs⟩ := Array.getElem?_eq_some_iff.mp hsw
          have sok := Array.all_eq_true.mp hs item lt2
          rw [eqs] at sok
          simp only [Swap.ok, hl, decide_eq_true_eq] at sok
          have knows := known_sound (o := o) (decl := decl)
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
                have := gives_sound (ψ := fun _ => φ 0) (fun h => by cases h) gives (hold y my)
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
          refine .swap row row' g g' width width' res'.2.2.1 ⟨⟨?_, ?_⟩, fun _ _ => id⟩
            (tree_computes knows sok.1 width) (same ▸ tree_computes knows sok.2 width')
            (fun outs h => (Dec.eval_width l.wide h).trans wid)
            (fun outs l => resumes_sound hm res below s s' hold hn' v v' l)
          · simp only [at_, hm]; exact Lead.le_sound π pay
          · simp only [at_, hm]; exact Lead.le_sound π res'.2.2.2.2.2.1
        · cases ok
      · cases ok
    · -- both return
      split at ok
      · rename_i args args' row row'
        simp only [decide_eq_true_eq] at ok
        obtain ⟨hr, hr', h1, h2, pay⟩ := ok
        obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
        obtain ⟨fs, rfl, hh, rfl⟩ := s
        obtain ⟨fs', rfl, hh', rfl⟩ := s'
        obtain ⟨g, _⟩ := reads_sound v hr
        obtain ⟨g', _⟩ := reads_sound v' (hr'.trans hr)
        rw [h1, List.map_eq_nil_iff] at hh
        rw [h2, List.map_eq_nil_iff] at hh'
        subst hh hh'
        exact .ret row row' g g' rfl rfl rfl (by simp only [Reserve.Pays, at_]; exact Lead.le_sound π pay)
      · cases ok
    · -- the old program alone
      rename_i next _
      split at ok
      · rename_i a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨m1, m2, rk, pay, ex, fit⟩ := ok
        obtain ⟨e2, k2, glide, es2, ψ, side, same, vals, names, facts⟩ :=
          alone_glide (o := o) ha s v b1 hn' bn hold bf
        refine .left (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨⟨by simp only [at_, hm]; exact Lead.le_sound π pay,
            by simp only [at_, hm]; exact Lead.le_sound π ex⟩, fun _ _ => id⟩ ?_
        rw [← m1, ← m2]
        refine fits_sound hm fit side s' facts names vals fun x mx => ?_
        rw [same _ (b2 x mx)]; exact v' x mx
      · cases ok
    · -- the new program alone
      rename_i next _
      split at ok
      · rename_i a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨m1, m2, rk, pay, ex, fit⟩ := ok
        obtain ⟨e2, k2, glide, es2, ψ, side, same, vals, names, facts⟩ :=
          alone_glide (o := o) ha s' v' b2 hn' bn hold bf
        refine .right (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨⟨by simp only [at_, hm]; exact Lead.le_sound π pay,
            by simp only [at_, hm]; exact Lead.le_sound π ex⟩, fun _ _ => id⟩ ?_
        rw [← m1, ← m2]
        refine fits_sound hm fit s side facts names (fun x mx => ?_) vals
        rw [same _ (b1 x mx)]; exact v x mx
      · cases ok
    · -- a refund of the new program alone
      rename_i next _
      split at ok
      · rename_i s0 a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨m1, m2, rk, pay, ex, fit⟩ := ok
        obtain ⟨e2, es2, glide, side, vals⟩ := regains_sound (o := o) ha s' v' b2
        refine .regainRight (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨⟨by
            have := Lead.le_sound π pay
            rw [Lead.worth_add, Tariff.cost_worth] at this
            simp only [at_, hm, Option.map_some, Option.getD_some]; omega,
            by simp only [at_, hm]; exact Lead.le_sound π ex⟩, fun _ _ => id⟩ ?_
        rw [← m1, ← m2]
        exact fits_sound hm fit s side hold hn' v vals
      · cases ok
    · -- a refund of the old program alone
      rename_i next _
      split at ok
      · rename_i s0 a m ha hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨m1, m2, rk, pay, ex, fit⟩ := ok
        obtain ⟨e2, es2, glide, side, vals⟩ := regains_sound (o := o) ha s v b1
        refine .regainLeft (m := next) glide (by simp only [at_, hm]; exact rk)
          ⟨⟨by
            have := Lead.le_sound π pay
            rw [Lead.worth_sub, Tariff.cost_worth] at this
            simp only [at_, hm, Option.map_some, Option.getD_some]; omega,
            by simp only [at_, hm]; exact Lead.le_sound π ex⟩, fun _ _ => id⟩ ?_
        rw [← m1, ← m2]
        exact fits_sound hm fit side s' hold hn' vals v'
      · cases ok
    · -- straight lines with the same outcome
      rename_i k1 k2 next _
      split at ok
      · rename_i l l' m hl hl' hm
        simp only [decide_eq_true_eq] at ok
        obtain ⟨ne, ne', m1, m2, needs, pay, ex, land⟩ := ok
        have top : ∃ t, es = e :: t := by obtain ⟨fs, _, _, rfl⟩ := s; exact ⟨_, rfl⟩
        have top' : ∃ t, es' = e' :: t := by obtain ⟨fs, _, _, rfl⟩ := s'; exact ⟨_, rfl⟩
        obtain ⟨_, rfl⟩ := top
        obtain ⟨_, rfl⟩ := top'
        have caps := caps_hold hold
        have old := Line.crosses (decode := decode) (known_sound (o := o)) caps hl ne
          (vars_rep hn' b1 v)
        have new := Line.crosses (decode := decode) (known_sound (o := o)) caps hl' ne'
          (vars_rep hn' b2 v')
        rw [← needs_sound needs] at new
        refine .line (m := next) old new
          ⟨⟨by simp only [at_, hm]; exact Lead.le_sound π pay,
            by simp only [at_, hm]; exact Lead.le_sound π ex⟩, fun _ _ => id⟩ fun e2 e2' x x' => ?_
        rw [← m1, ← m2]
        exact lands_sound below hold hn' hm land s s' v v' x x'
      · cases ok

end HairyCairoSpec.Improve
