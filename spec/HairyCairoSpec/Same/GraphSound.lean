import HairyCairoSpec.Same.Graph

/-!
# An accepted graph shows the same behaviour

`accepted` turns the local checks of `accepts` into `Alike`.
-/

namespace HairyCairoSpec.Same

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve
  (Val Slot Opened Shift stays Frame Act Model Glide Regain May Paired Yields Move Steps Along Alike Side look
   get_at get_length idxOf_at idxOf_none find_drop find_setAll find_setAll_not extend extend_old extend_new
   Entry)
open HairyCairoSpec.Simulation (Row Listing)

variable {o : Others} {decl : Nat → Option Decl} {p q : Listing} {posts : Array (List Deal)}
  {nodes : Array Node} {φ ψ : Nat → Val}

/-! ## Places -/

/-- The variables have these values. -/
def Valued (o : Others) (φ : Nat → Val) (ps : Places) (es : List (Refine.Env Val)) : Prop :=
  ∀ x ∈ ps, look es x.1 = some (x.2.val o φ)

theorem reads_sound {ps : Places} {e : Refine.Env Val} {t : List (Refine.Env Val)}
    (v : Valued o φ ps (e :: t)) : ∀ {args : List Nat} {es : List Ex}, ps.reads args = some es →
      e.get args = some (es.map (·.val o φ)) ∧ ∀ x ∈ es, ∃ y ∈ ps, y.2 = x
  | [], es, h => by cases h; exact ⟨rfl, nofun⟩
  | a :: as, es, h => by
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

private theorem zip_places {xs : List Nat} {rs : List Ex} {outs : List Val} {e : Refine.Env Val}
    {t : List (Refine.Env Val)} (res : rs.map (·.val o φ) = outs) (len : outs.length = xs.length)
    (d : xs.Nodup) : Valued o φ ((xs.zip rs).map fun x => ((0, x.1), x.2)) (e.setAll xs outs :: t) := by
  intro c m
  obtain ⟨⟨x, r⟩, m', rfl⟩ := List.mem_map.mp m
  obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp m'
  rw [List.length_zip] at lt
  rw [List.getElem_zip] at eq
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ eq
  have value : outs[i]? = some (r.val o φ) := by
    rw [← res, List.getElem?_map, List.getElem?_eq_getElem (by omega), e2]; rfl
  simp only [look, List.getElem?_cons_zero, Option.bind_some]
  rw [find_setAll d len (i := i) (by rw [List.getElem?_eq_getElem (by omega), e1])]
  exact value

/-- Binding results keeps the places right. -/
theorem bind_sound {ps : Places} {e : Refine.Env Val} {t : List (Refine.Env Val)} {args xs : List Nat}
    {rs : List Ex} {outs : List Val} (v : Valued o φ ps (e :: t)) (res : rs.map (·.val o φ) = outs)
    (len : outs.length = xs.length) (d : xs.Nodup) :
    Valued o φ (ps.bind args xs rs) ((e.drop args).setAll xs outs :: t) := by
  intro c m
  rcases List.mem_append.mp m with m | m
  · exact zip_places res len d c m
  · obtain ⟨m, st⟩ := List.mem_filter.mp m
    rw [look_stays st]; exact v c m

/-- Other atoms above those of the places. -/
theorem Valued.congr {ps : Places} {es : List (Refine.Env Val)} {n : Nat} (v : Valued o φ ps es)
    (below : ∀ x ∈ ps, x.2.top ≤ n) (same : ∀ c < n, ψ c = φ c) : Valued o ψ ps es := fun x m => by
  rw [Ex.val_congr (below x m) same]; exact v x m

theorem Known.Hold.congr {ks : Known} {n : Nat} (h : ks.Hold o φ) (below : ∀ x ∈ ks, x.1.top ≤ n)
    (same : ∀ c < n, ψ c = φ c) : ks.Hold o ψ := fun x m => by
  rw [Ex.val_congr (below x m) same]; exact h x m

theorem params_sound {ps : List Nat} {es : List Ex} {vs : List Val} (d : ps.Nodup)
    (res : es.map (·.val o φ) = vs) (len : vs.length = ps.length) :
    Valued o φ (params ps es) [.ofList ps vs] :=
  zip_places (e := []) res len d

/-! ## A move of one program alone -/

private theorem branched_sound {k h : Nat} {f : Fn} {es : List Ex} {args : List Nat} {ps : Places}
    {ks : Known} {held : Opened} {e : Refine.Env Val} {t : List (Refine.Env Val)}
    {brs : List (Nat × List Nat)} (hk : ks.Hold o φ) (v : Valued o φ ps (e :: t))
    (shape : brs.map (·.2.length) = f.widths.map (k + ·)) (full : f.widths ≠ []) (le : k ≤ es.length)
    (nd : ∀ x ∈ brs, x.2.Nodup) :
    ∃ to xs outs, f.call o k h (es.map (·.val o φ)) = ((f.run o ((es.drop h).map (·.val o φ))).1, outs) ∧
      brs[(f.run o ((es.drop h).map (·.val o φ))).1]? = some (to, xs) ∧ outs.length = xs.length ∧
      let a := branched ks k h f es args ps held (f.run o ((es.drop h).map (·.val o φ))).1 (to, xs)
      Valued o φ a.places ((e.drop args).setAll xs outs :: t) ∧ a.known.Hold o φ := by
  have fits := Fn.run_fits o full ((es.drop h).map (·.val o φ))
  generalize hr : f.run o ((es.drop h).map (·.val o φ)) = r at fits
  have := congrArg (·[r.1]?) shape
  simp only [List.getElem?_map, fits, Option.map_some] at this
  obtain ⟨⟨to, xs⟩, br, len⟩ := Option.map_eq_some_iff.mp this
  have outsLen : ((es.map (·.val o φ)).take k ++ r.2).length = xs.length := by
    simp only [List.length_append, List.length_take, List.length_map, Nat.min_eq_left le]; exact len.symm
  have knows : (learned (.make (.index f) (es.drop h)) r.1).1.val o φ =
      .word (learned (.make (.index f) (es.drop h)) r.1).2 :=
    learned_sound (by rw [Ex.make_val]; simp only [Head.run, hr])
  have more : Known.Hold o φ (learned (.make (.index f) (es.drop h)) r.1 :: ks) := fun x m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact knows
    · exact hk x m
  refine ⟨to, xs, (es.map (·.val o φ)).take k ++ r.2, by simp [Fn.call, ← List.map_drop, hr], br, outsLen,
    ?_, fun x m => by obtain rfl := List.mem_singleton.mp m; exact knows⟩
  · refine bind_sound v ?_ outsLen (nd _ (List.mem_of_getElem? br))
    rw [List.map_append, List.map_take]
    congr 1
    refine List.ext_getElem? fun j => ?_
    simp only [List.map_map, List.getElem?_map]
    by_cases lt : j < xs.length - k
    · rw [List.getElem?_range lt, List.getElem?_eq_getElem (by simp only at len; omega)]
      simp only [Option.map_some, Function.comp_apply, Known.close_sound more, Ex.make_val, Head.run, hr]
      rw [List.getElem?_eq_getElem (by simp only at len; omega)]; rfl
    · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (by simp only at len; omega)]
      rfl

/-- One of the outcomes happens. -/
theorem alone_sound {i : Nat} {held : Opened} {ps : Places} {ks : Known} {as : List Alone}
    (h : alone decl p i held ps ks = some as) {e : Refine.Env Val} {k r : List (Frame Val)}
    {es : List (Refine.Env Val)} (side : Side held e k r es) (v : Valued o φ ps es) (hk : ks.Hold o φ) :
    ∃ a ∈ as, ∃ e2 k2 es2, (Glide (model o decl) p i e k a.to e2 k2 ∨
        ∃ site, k2 = k ∧ Regain (model o decl) p i e site a.to e2) ∧
      Side a.held e2 k2 r es2 ∧ Valued o φ a.places es2 ∧ a.known.Hold o φ := by
  obtain ⟨fs, rfl, rfl, rfl⟩ := side
  unfold alone at h
  split at h
  · rename_i t row
    cases h
    exact ⟨_, .head _, e, _, _, .inl (.skip row), ⟨fs, rfl, rfl, rfl⟩, v, nofun⟩
  · rename_i lib site args brs row
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨es, hr, h⟩ := h
    obtain ⟨get, _⟩ := reads_sound v hr
    have width := get_length get
    split at h
    · rename_i k f hidden hd
      split at h
      · rename_i c
        obtain ⟨shape, le, full, nd⟩ := c
        have settled : (es.map ks.settled).map (·.val o φ) = es.map (·.val o φ) := by
          rw [List.map_map]; exact List.map_congr_left fun x _ => ks.settled_sound hk x
        obtain ⟨to, xs, outs, call, br, len, vals, knows⟩ := branched_sound (args := args)
          (es := es.map ks.settled) (held := fs.map fun f => (f.pc, f.results)) hk v shape full
          (by rw [List.length_map] at width ⊢; omega)
          (fun x m => by simpa using List.all_eq_true.mp nd x m)
        rw [settled] at call
        have glide : Glide (model o decl) p i e (fs ++ r) to ((e.drop args).setAll xs outs) (fs ++ r) :=
          Glide.pass (act := .pure (fun vs b outs => f.call o k hidden vs = (b, outs))
              (fun vs => some (f.call o k hidden vs)) Option.some.inj) row (by simp only [model, hd]) get
            ⟨congrArg some call, fun b' outs' x => by cases call.symm.trans x; exact ⟨rfl, rfl⟩⟩ br len
        split at h
        · rename_i b db
          have db := Known.decide_sound hk db
          rw [Ex.make_val] at db
          simp only [Head.run, Val.word.injEq] at db
          obtain ⟨br', hb, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [← db, br] at hb
          cases hb
          rw [db] at vals knows
          exact ⟨_, .head _, _, _, _, .inl glide, ⟨fs, rfl, rfl, rfl⟩, vals, knows⟩
        · cases h
          exact ⟨_, List.mem_map.mpr ⟨(_, _), List.mk_mem_zipIdx_iff_getElem?.mpr br, rfl⟩, _, _, _,
            .inl glide, ⟨fs, rfl, rfl, rfl⟩, vals, knows⟩
      · cases h
    · rename_i hd
      split at h
      · rename_i t xs
        split at h
        · rename_i c
          obtain ⟨len, nodup⟩ := c
          cases h
          exact ⟨_, .head _, _, _, _, .inr ⟨site, rfl, .mk row (by simp only [model, hd]) get (width.trans len)⟩,
            ⟨fs, rfl, rfl, rfl⟩, bind_sound v rfl (width.trans len) nodup, nofun⟩
        · cases h
      · cases h
    · cases h
  · rename_i entry params args xs row
    split at h
    · rename_i c
      obtain ⟨len, nodup, hr⟩ := c
      cases h
      obtain ⟨cs, hr⟩ := Option.isSome_iff_exists.mp hr
      obtain ⟨get, _⟩ := reads_sound v hr
      have width := get_length get
      refine ⟨_, .head _, _, _, _, .inl (.call row get (width.trans len)),
        ⟨⟨i + 1, e.drop args, xs⟩ :: fs, rfl, rfl, rfl⟩, fun y m => ?_, nofun⟩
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
        refine ⟨_, .head _, _, _, _, .inl (.ret row get (width.trans len)), ⟨fs, rfl, rfl, rfl⟩,
          fun y m => ?_, nofun⟩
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

/-! ## The relation that a graph describes -/

/-- Paired configurations. -/
def related (o : Others) (nodes : Array Node) : Paired Val := fun c i e k j e' k' r r' =>
  ∃ (n : Node) (φ : Nat → Val) (es es' : List (Refine.Env Val)), nodes[c]? = some n ∧ n.src = i ∧
    n.tgt = j ∧ Side n.held e k r es ∧ Side n.held' e' k' r' es' ∧ n.known.Hold o φ ∧
    Valued o φ n.old es ∧ Valued o φ n.new es'

/-- What the functions of a node return. -/
def gives (o : Others) (posts : Array (List Deal)) (nodes : Array Node) : Yields Val := fun c vs vs' =>
  ∃ d ∈ deals posts nodes c, ∃ φ, vs = d.old.map (·.val o φ) ∧ vs' = d.new.map (·.val o φ) ∧
    d.known.Hold o φ

theorem Go.put_val (g : Go) (e : Ex) : (g.put e).val o φ = e.val o fun c => (g.ex c).val o φ := by
  unfold Go.put
  split
  · exact Ex.sub_val (fun _ => rfl) e
  · rename_i h; simp only [Go.ex, h]; rfl

theorem claims_sound {ks claimed : Known} (hk : ks.Hold o φ) {g : Go} (h : ks.claims g claimed = true) :
    claimed.Hold o fun c => (g.ex c).val o φ := fun x mx => by
  rw [← g.put_val]
  rcases (Bool.or_eq_true ..).mp h with h | h
  · obtain ⟨no, sub⟩ := (Bool.and_eq_true ..).mp h
    simp only [Go.put, Option.isNone_iff_eq_none.mp no]
    exact hk x ((List.isSublist_iff_sublist.mp sub).subset mx)
  · have := List.all_eq_true.mp h x mx
    simp only [decide_eq_true_eq] at this
    exact ks.decide_sound hk this

theorem fits_sound {g : Go} {i j : Nat} {old new : Places} {held held' : Opened} {ks : Known}
    (h : fits nodes g i j old new held held' ks = true) {e e' : Refine.Env Val}
    {k k' r r' : List (Frame Val)} {es es' : List (Refine.Env Val)} (s : Side held e k r es)
    (s' : Side held' e' k' r' es') (hk : ks.Hold o φ) (v : Valued o φ old es) (v' : Valued o φ new es') :
    related o nodes g.to i e k j e' k' r r' := by
  unfold fits at h
  split at h
  · rename_i m at_
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl, h1, h2, h3⟩ := h
    have places {ps claimed : Places} {es : List (Refine.Env Val)} (h : ps.claims ks g claimed = true)
        (v : Valued o φ ps es) : Valued o (fun c => (g.ex c).val o φ) claimed es := fun x mx => by
      rcases (Bool.or_eq_true ..).mp h with h | h
      · obtain ⟨no, sub⟩ := (Bool.and_eq_true ..).mp h
        rw [v _ ((List.isSublist_iff_sublist.mp sub).subset mx), ← g.put_val, Go.put, Option.isNone_iff_eq_none.mp no]
      have := List.all_eq_true.mp h x mx
      split at this
      · rename_i e l
        rw [v _ (lookup_mem l), ks.equal_sound hk this, g.put_val]
      · cases this
    refine ⟨m, fun c => (g.ex c).val o φ, es, es', at_, rfl, rfl, s, s', fun x mx => ?_, places h1 v,
      places h2 v'⟩
    exact claims_sound hk h3 x mx
  · cases h

theorem stay_sound {n : Node} {c : Nat} (at_ : nodes[c]? = some n) {g : Go}
    (h : stay nodes g n.post = true) : ∀ vs vs', gives o posts nodes g.to vs vs' → gives o posts nodes c vs vs' := by
  intro vs vs' ⟨d, m, rest⟩
  refine ⟨d, ?_, rest⟩
  simp only [stay, Option.any_eq_true] at h
  obtain ⟨m', hm, eq⟩ := h
  simp only [decide_eq_true_eq] at eq
  simpa only [deals, at_, hm, Option.bind_some, eq] using m

private theorem foldl_top {α : Type} (f : α → Nat) : ∀ (xs : List α) (m : Nat),
    m ≤ xs.foldl (fun m x => max m (f x)) m ∧ ∀ x ∈ xs, f x ≤ xs.foldl (fun m x => max m (f x)) m
  | [], m => ⟨Nat.le_refl _, nofun⟩
  | x :: xs, m => by
    obtain ⟨a, b⟩ := foldl_top f xs (max m (f x))
    exact ⟨Nat.le_trans (Nat.le_max_left ..) a, fun y my => by
      rcases List.mem_cons.mp my with rfl | my
      · exact Nat.le_trans (Nat.le_max_right ..) a
      · exact b y my⟩

theorem below_sound {n : Node} {m : Nat} (h : n.below m = true) :
    (∀ x ∈ n.old, x.2.top ≤ m) ∧ (∀ x ∈ n.new, x.2.top ≤ m) ∧ ∀ x ∈ n.known, x.1.top ≤ m := by
  simp only [Node.below, decide_eq_true_eq, List.all_eq_true] at h
  exact h

theorem equals_sound {ks : Known} (h : ks.Hold o φ) : ∀ {as bs : List Ex}, ks.equals as bs = true →
    as.map (·.val o φ) = bs.map (·.val o φ)
  | [], [], _ => rfl
  | a :: as, b :: bs, e => by
    simp only [Known.equals, Bool.and_eq_true] at e
    simp only [List.map_cons, ks.equal_sound h e.1, equals_sound h e.2]
  | [], _ :: _, e | _ :: _, [], e => by cases e

/-! ## Common operations -/

theorem news_sound {φ : Nat → Val} {fresh n : Nat} {outs : List Val} (len : outs.length = n) :
    (news fresh n).map (·.val o (extend φ fresh outs)) = outs := by
  subst len
  refine List.ext_getElem? fun i => ?_
  simp only [news, List.map_map, List.getElem?_map]
  by_cases lt : i < outs.length
  · rw [List.getElem?_range lt, List.getElem?_eq_getElem lt]
    exact congrArg some (extend_new (List.getElem?_eq_getElem lt))
  · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (Nat.le_of_not_lt lt)]; rfl

theorem binds_sound {d : Decl} {lib : Nat} (hd : decl lib = some d) {act : Act Val}
    (hact : model o decl lib = some act) {es rs : List Ex} {fresh n : Nat}
    (small : ∀ x ∈ es, x.top ≤ fresh) (h : d.binds es fresh n = some rs) {b : Nat} {outs : List Val}
    (may : May act (es.map (·.val o φ)) b outs) (len : outs.length = n) :
    rs.map (·.val o (extend φ fresh outs)) = outs := by
  have old : ∀ {xs : List Ex}, (∀ x ∈ xs, x ∈ es) →
      xs.map (·.val o (extend φ fresh outs)) = xs.map (·.val o φ) := fun sub =>
    List.map_congr_left fun x m => Ex.val_congr (small x (sub x m)) fun c lt => extend_old lt
  obtain ⟨m, host, price, site, w, ev, w', does⟩ := may
  cases d with
  | sure k f _ => cases h
  | syscall ws => cases h; exact news_sound len
  | squash => cases h; exact news_sound len
  | withdraw =>
    cases h
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    rw [old fun x m => List.mem_of_mem_take m, List.map_take]
    cases does <;> rfl
  | refund =>
    cases h
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    rw [old fun x m => m]
    cases does; rfl
  | other k =>
    simp only [Decl.binds] at h
    split at h
    · rename_i le
      cases h
      simp only [model, hd, Option.some.injEq] at hact
      subst hact
      have accepted : ∃ ys, outs = (es.map (·.val o φ)).take k ++ ys := by
        cases does with
        | pure g =>
          split at g
          · obtain ⟨⟨b', ys⟩, _, e⟩ := Option.map_eq_some_iff.mp g
            cases e; exact ⟨ys, rfl⟩
          · obtain ⟨ys, e, _⟩ := g; exact ⟨ys, e⟩
      obtain ⟨ys, e⟩ := accepted
      have full : (es.take k).length = k := by simp; omega
      rw [List.map_append, old fun x m => List.mem_of_mem_take m]
      refine List.ext_getElem? fun i => ?_
      by_cases lt : i < k
      · rw [List.getElem?_append_left (by simp; omega), e,
          List.getElem?_append_left (by simp; omega), List.map_take]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.map_map, List.getElem?_map, full]
        by_cases lt2 : i - k < n - k
        · rw [List.getElem?_range lt2]
          have : k + (i - k) = i := by omega
          simp only [Option.map_some, Function.comp_apply, Ex.val_atom, this]
          rw [List.getElem?_eq_getElem (by omega)]
          exact congrArg some (extend_new (List.getElem?_eq_getElem (by omega)))
        · rw [List.getElem?_eq_none (by simpa using lt2), List.getElem?_eq_none (by omega)]; rfl
    · cases h

theorem ready_sound (shaped : o.Shaped decl) {d : Decl} {lib : Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) {args : List Nat} {brs : List (Nat × List Nat)}
    (h : d.ready args brs = true) : act.Ready args brs := by
  cases d with
  | withdraw =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    simp only [Decl.ready] at h
    split at h
    · rename_i t xs t' ys rest
      simp only [decide_eq_true_eq] at h
      intro b lt
      match b, lt with
      | 0, _ => exact ⟨t, xs, rfl, fun vs len => by rw [List.length_take, len]; exact h.1⟩
      | 1, _ => exact ⟨t', ys, rfl, fun vs len => by rw [List.length_take, len]; exact h.2⟩
    · cases h
  | syscall ws =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    simp only [Decl.ready, decide_eq_true_eq] at h
    intro vs a sends clear
    obtain ⟨b, outs, reply, w⟩ := shaped lib ws hd vs a sends clear
    rw [← h, List.getElem?_map] at w
    obtain ⟨⟨t, xs⟩, br, len⟩ := Option.map_eq_some_iff.mp w
    exact ⟨b, outs, t, xs, reply, br, len.symm⟩
  | sure k f | other k | refund | squash =>
    simp only [model, hd, Option.some.injEq] at hact
    subst hact; exact trivial

/-! ## Calls -/

/-- The atoms of a way to return, above those of the caller. -/
private def above (φ χ : Nat → Val) (fresh : Nat) (c : Nat) : Val :=
  if c < fresh then φ c else χ (c - fresh)

theorem resumes_sound {n : Node} (below : n.below n.fresh = true) {args args' xs xs' : List Nat} {d : Deal}
    {g : Go} (h : n.resumes nodes args args' xs xs' d g = true) (nd : xs.Nodup) (nd' : xs'.Nodup)
    {e e' : Refine.Env Val} {k k' r r' : List (Frame Val)} {es es' : List (Refine.Env Val)}
    (s : Side n.held e k r es) (s' : Side n.held' e' k' r' es') (hk : n.known.Hold o φ)
    (v : Valued o φ n.old es) (v' : Valued o φ n.new es') {χ : Nat → Val} (hd : d.known.Hold o χ) :
    related o nodes g.to (n.src + 1) ((e.drop args).setAll xs (d.old.map (·.val o χ))) k (n.tgt + 1)
      ((e'.drop args').setAll xs' (d.new.map (·.val o χ))) k' r r' := by
  simp only [Node.resumes, decide_eq_true_eq] at h
  obtain ⟨l1, l2, _, fit⟩ := h
  obtain ⟨fs, rfl, hh, rfl⟩ := s
  obtain ⟨fs', rfl, hh', rfl⟩ := s'
  obtain ⟨b1, b2, b3⟩ := below_sound below
  have same : ∀ c < n.fresh, above φ χ n.fresh c = φ c := fun c lt => by simp [above, lt]
  have moved (x : Ex) : (x.sub (aside n.fresh)).1.val o (above φ χ n.fresh) = x.val o χ :=
    Ex.sub_val (fun c => by simp [aside, above, show ¬ n.fresh + c < n.fresh by omega]) x
  have all (xs : List Ex) : (xs.map fun e => (e.sub (aside n.fresh)).1).map
      (·.val o (above φ χ n.fresh)) = xs.map (·.val o χ) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => moved x
  refine fits_sound fit ⟨fs, rfl, hh, rfl⟩ ⟨fs', rfl, hh', rfl⟩ (fun x m => ?_)
    (bind_sound (v.congr b1 same) (all _) (by simpa using l1) nd)
    (bind_sound (v'.congr b2 same) (all _) (by simpa using l2) nd')
  rcases List.mem_append.mp m with m | m
  · obtain ⟨y, my, rfl⟩ := List.mem_map.mp m
    exact (moved _).trans (hd y my)
  · exact hk.congr b3 same x m

/-! ## The theorem -/

/-- Every paired configuration has a move. -/
theorem steps (hn : nodesOk decl p q posts nodes = true) (shaped : o.Shaped decl)
    (decode : List Val → Ending) :
    Steps (model o decl) decode p q (related o nodes) (fun _ _ _ => True) (gives o posts nodes)
      (fun c => (nodes[c]?.map (·.rank)).getD 0) fun c => (nodes[c]?.map (·.rank')).getD 0 := by
  intro c i e k j e' k' r r' ⟨n, φ, es, es', at_, hi, hj, s, s', hk, v, v'⟩
  subst hi hj
  obtain ⟨lt, eqn⟩ := Array.getElem?_eq_some_iff.mp at_
  have ok := Array.all_eq_true.mp hn c lt
  rw [eqn] at ok
  simp only [Node.ok] at ok
  split at ok
  · -- the same operation
    rename_i next _
    split at ok
    · rename_i lib site args brs lib' site' args' brs' row row'
      split at ok
      · rename_i d xs xs' hd hr hr'
        simp only [decide_eq_true_eq] at ok
        obtain ⟨sameLib, eqs, below, l1, l2, r1, r2, all⟩ := ok
        obtain ⟨b1, b2, b3⟩ := below_sound below
        obtain ⟨fs, rfl, hh, rfl⟩ := s
        obtain ⟨fs', rfl, hh', rfl⟩ := s'
        obtain ⟨g, mem⟩ := reads_sound v hr
        obtain ⟨g', _⟩ := reads_sound v' hr'
        rw [← equals_sound hk eqs] at g'
        have means : model o decl lib' = model o decl lib := by
          rcases sameLib with rfl | ⟨rfl, hd'⟩
          · rfl
          · simp only [model, hd, hd']
        refine .op row row' means g g' fun act hact => ⟨ready_sound shaped hd hact r1,
          ready_sound shaped hd hact r2, fun b outs may => ?_⟩
        by_cases lt : b < brs.length
        · right
          have := List.all_eq_true.mp all (brs[b], brs'[b], next[b]) (List.mem_iff_getElem?.mpr ⟨b, by
            simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l1 ▸ lt),
              List.getElem?_eq_getElem (l2 ▸ lt), List.getElem?_zip_eq_some]⟩)
          simp only [Node.branch] at this
          split at this
          · rename_i rs hrs
            simp only [decide_eq_true_eq] at this
            obtain ⟨w, nd, nd', st, fit⟩ := this
            refine ⟨brs[b].1, brs[b].2, brs'[b].1, brs'[b].2, next[b].to,
              List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (l1 ▸ lt), w,
              ⟨trivial, stay_sound at_ st⟩, fun len => ?_⟩
            have small : ∀ x ∈ xs, x.top ≤ n.fresh := fun x m => by
              obtain ⟨y, my, rfl⟩ := mem x m; exact b1 y my
            have res := binds_sound (φ := φ) hd hact small hrs may len
            have same : ∀ c < n.fresh, extend φ n.fresh outs c = φ c := fun c lt => extend_old lt
            exact fits_sound fit ⟨fs, rfl, hh, rfl⟩ ⟨fs', rfl, hh', rfl⟩ (hk.congr b3 same)
              (bind_sound (v.congr b1 same) res len nd)
              (bind_sound (v'.congr b2 same) res (len.trans w) nd')
          · cases this
        · left
          exact ⟨List.getElem?_eq_none (Nat.le_of_not_lt lt),
            List.getElem?_eq_none (l1 ▸ Nat.le_of_not_lt lt)⟩
      · cases ok
    · cases ok
  · -- a call in both
    rename_i enter resumes _
    split at ok
    · rename_i entry ps args xs entry' ps' args' xs' row row'
      split at ok
      · rename_i as as' hr hr'
        simp only [decide_eq_true_eq] at ok
        obtain ⟨below, len, len', nps, nps', nxs, nxs', fit, count, all⟩ := ok
        obtain ⟨g, g', _⟩ : e.get args = some (as.map (·.val o φ)) ∧
            e'.get args' = some (as'.map (·.val o φ)) ∧ True := by
          obtain ⟨fs, rfl, hh, rfl⟩ := s
          obtain ⟨fs', rfl, hh', rfl⟩ := s'
          exact ⟨(reads_sound v hr).1, (reads_sound v' hr').1, trivial⟩
        have width := (get_length g).trans len.symm
        have width' := (get_length g').trans len'.symm
        refine .call (a := enter.to) (m := c) row row' g g' width width' trivial
          (fun K K' => fits_sound fit ⟨[], rfl, rfl, rfl⟩ ⟨[], rfl, rfl, rfl⟩ hk
            (params_sound nps rfl width) (params_sound nps' rfl width')) ?_
        rintro outs outs' ⟨d, md, χ, rfl, rfl, hd⟩
        obtain ⟨b, lt, eq⟩ := List.mem_iff_getElem.mp md
        have := List.all_eq_true.mp all (d, resumes[b]) (List.mem_iff_getElem?.mpr ⟨b, by
          simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (count ▸ lt),
            List.getElem?_zip_eq_some, eq]⟩)
        have parts := this
        simp only [Node.resumes, decide_eq_true_eq] at parts
        refine ⟨by simp [parts.1, parts.2.1], fun _ => ⟨resumes[b].to, trivial,
          stay_sound at_ parts.2.2.1, resumes_sound below this nxs nxs' s s' hk v v' hd⟩⟩
      · cases ok
    · cases ok
  · -- both return
    rename_i way _
    split at ok
    · rename_i args args' row row'
      split at ok
      · rename_i xs xs' d hr hr' hd
        simp only [decide_eq_true_eq] at ok
        obtain ⟨h1, h2, eq1, eq2, knows⟩ := ok
        obtain ⟨fs, rfl, hh, rfl⟩ := s
        obtain ⟨fs', rfl, hh', rfl⟩ := s'
        obtain ⟨g, _⟩ := reads_sound v hr
        obtain ⟨g', _⟩ := reads_sound v' hr'
        rw [h1, List.map_eq_nil_iff] at hh
        rw [h2, List.map_eq_nil_iff] at hh'
        subst hh hh'
        have all (ys : List Ex) : (way.all ys).map (·.val o φ) =
            ys.map (·.val o fun c => (way.ex c).val o φ) := by
          rw [Go.all, List.map_map]
          exact List.map_congr_left fun x _ => way.put_val x
        obtain ⟨ds, hp, hd⟩ := Option.bind_eq_some_iff.mp hd
        refine .ret row row' g g' rfl rfl ⟨d, ?_, fun c => (way.ex c).val o φ,
          (equals_sound hk eq1).trans (all _), (equals_sound hk eq2).trans (all _),
          claims_sound hk knows⟩ trivial
        · simp only [deals, at_, Option.bind_some, hp, Option.getD_some]
          exact List.mem_of_getElem? hd
      · cases ok
    · cases ok
  · -- the old program alone
    rename_i next _
    split at ok
    · rename_i as ha
      simp only [decide_eq_true_eq] at ok
      obtain ⟨count, all⟩ := ok
      obtain ⟨a, ma, e2, k2, es2, glide, side, vals, knows⟩ := alone_sound ha s v hk
      obtain ⟨b, lt, eq⟩ := List.mem_iff_getElem.mp ma
      have := List.all_eq_true.mp all (a, next[b]) (List.mem_iff_getElem?.mpr ⟨b, by
        simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (count ▸ lt),
          List.getElem?_zip_eq_some, eq]⟩)
      simp only [decide_eq_true_eq] at this
      obtain ⟨st, rk, fit⟩ := this
      have rk : (nodes[next[b].to]?.map (·.rank)).getD 0 < (nodes[c]?.map (·.rank)).getD 0 := by
        obtain ⟨m, hm, l⟩ := (Option.any_eq_true ..).mp rk
        simp only [hm, at_, Option.map_some, Option.getD_some]; simpa using l
      have there := fits_sound (φ := φ) fit side s'
        (fun x m => (List.mem_append.mp m).elim (knows x) (hk x)) vals v'
      rcases glide with glide | ⟨site, rfl, glide⟩
      · exact .left glide rk ⟨trivial, stay_sound at_ st⟩ there
      · exact .regainLeft glide rk ⟨trivial, stay_sound at_ st⟩ there
    · cases ok
  · -- the new program alone
    rename_i next _
    split at ok
    · rename_i as ha
      simp only [decide_eq_true_eq] at ok
      obtain ⟨count, all⟩ := ok
      obtain ⟨a, ma, e2, k2, es2, glide, side, vals, knows⟩ := alone_sound ha s' v' hk
      obtain ⟨b, lt, eq⟩ := List.mem_iff_getElem.mp ma
      have := List.all_eq_true.mp all (a, next[b]) (List.mem_iff_getElem?.mpr ⟨b, by
        simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (count ▸ lt),
          List.getElem?_zip_eq_some, eq]⟩)
      simp only [decide_eq_true_eq] at this
      obtain ⟨st, rk, fit⟩ := this
      have rk : (nodes[next[b].to]?.map (·.rank')).getD 0 < (nodes[c]?.map (·.rank')).getD 0 := by
        obtain ⟨m, hm, l⟩ := (Option.any_eq_true ..).mp rk
        simp only [hm, at_, Option.map_some, Option.getD_some]; simpa using l
      have there := fits_sound (φ := φ) fit s side
        (fun x m => (List.mem_append.mp m).elim (knows x) (hk x)) v vals
      rcases glide with glide | ⟨site, rfl, glide⟩
      · exact .right glide rk ⟨trivial, stay_sound at_ st⟩ there
      · exact .regainRight glide rk ⟨trivial, stay_sound at_ st⟩ there
    · cases ok

/-- A reader who does not look at the data of a panic. -/
def Quiet (decode : List Val → Ending) : Prop :=
  ∀ vs ws, lastly hushed vs = lastly hushed ws → decode vs = decode ws

/-- **An accepted graph shows the same behaviour**, whatever the declarations do that the
verifier does not interpret. A `quiet` one shows it to a reader who does not look at the data of a panic. -/
theorem accepted {first : Nat} {f f' : Nat × List Nat} {quiet : Bool}
    (h : accepts decl p q posts nodes first f f' quiet = true) (shaped : o.Shaped decl)
    (decode : List Val → Ending) (reader : quiet = true → Quiet decode) :
    Alike decode ⟨model o decl, p, f.1, f.2⟩ ⟨model o decl, q, f'.1, f'.2⟩ := by
  simp only [accepts, entryOk, decide_eq_true_eq] at h
  obtain ⟨⟨arity, nd, nd', fit, same⟩, hn⟩ := h
  refine Steps.alike (steps hn shaped decode) arity (c := first) ?_ fun args len => ?_
  · rintro x y ⟨d, m, φ, rfl, rfl, _⟩
    have := List.all_eq_true.mp same d m
    unfold Deal.same at this
    split at this
    · refine reader ‹_› _ _ ?_
      rw [← hush_vals d.old, of_decide_eq_true this, hush_vals]
    · rw [of_decide_eq_true this]
  · have res : (news 0 f.2.length).map (·.val o (extend (fun _ => .nil) 0 args)) = args := news_sound len
    exact fits_sound fit ⟨[], rfl, rfl, rfl⟩ ⟨[], rfl, rfl, rfl⟩ nofun (params_sound nd res len)
      (params_sound nd' res (len.trans arity))

end HairyCairoSpec.Same
