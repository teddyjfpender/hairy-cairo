import HairyCairoSpec.Simulation.Relocate

/-! # Soundness of the relocation checker

The local obligation is proved once, for a driver on side `d`. The target drives for the claim
about all accepted runs. The source drives for `realize`, since a listing that allocates has
several results in one context.
-/

namespace HairyCairoSpec.Simulation.Relocate

open HairyCairoSpec.Source
open HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Refine.SierraSteps

/-- Paired variables have equal values, or neither has one. -/
def Agree (live : List (Nat × Nat)) (V W : Env Sierra.Value) : Prop :=
  ∀ q ∈ live, V.find? q.1 = W.find? q.2

section Env

variable {live live' : List (Nat × Nat)} {args args' xs ys : List Nat} {V W : Env Sierra.Value}
  {vs : List Sierra.Value}

private theorem get_eq (h : Reads live args args') (a : Agree live V W) :
    V.get args = W.get args' := by
  obtain ⟨len, h⟩ := h
  induction args generalizing args' with
  | nil => cases args' with
    | nil => rfl
    | cons => cases len
  | cons x xs ih => cases args' with
    | nil => cases len
    | cons y ys =>
      have head := a (x, y) (h _ (by simp))
      have tail := ih (args' := ys) (by simpa using len) fun q m => h q (by simp [m])
      simp only [Env.get, List.mapM_cons] at tail ⊢
      rw [head, tail]

private theorem bind_eq {q : Nat × Nat} (len : xs.length = ys.length) (alike : Alike xs ys q)
    (h : V.find? q.1 = W.find? q.2 ∨ (q ∈ xs.zip ys ∧ vs.length = xs.length)) :
    (V.setAll xs vs).find? q.1 = (W.setAll ys vs).find? q.2 := by
  induction xs generalizing ys vs V W with
  | nil => cases ys with
    | nil => rcases h with h | h
             · exact h
             · cases h.1
    | cons => cases len
  | cons x xs ih => cases ys with
    | nil => cases len
    | cons y ys => cases vs with
      | nil => rcases h with h | h
               · exact h
               · cases h.2
      | cons v vs =>
        have same : x = q.1 ↔ y = q.2 := alike (x, y) (by simp)
        refine ih (by simpa using len) (fun r m => alike r (by simp [m])) ?_
        rw [Env.find?_set, Env.find?_set]
        by_cases hx : x = q.1
        · left; simp [hx.symm, (same.mp hx).symm]
        · have hy : ¬ y = q.2 := fun h => hx (same.mpr h)
          rcases h with h | ⟨m, l⟩
          · left; simp [Ne.symm hx, Ne.symm hy, h]
          · right
            refine ⟨?_, by simpa using l⟩
            rcases List.mem_cons.mp m with rfl | m
            · exact (hx rfl).elim
            · exact m

private theorem carry (h : Carries live args args' xs ys live') (a : Agree live V W)
    (len : vs.length = xs.length) :
    Agree live' ((V.drop args).setAll xs vs) ((W.drop args').setAll ys vs) := by
  intro q m
  obtain ⟨alike, c⟩ := h.2 q m
  refine bind_eq h.1 alike (c.symm.imp ?_ (⟨·, len⟩))
  rintro ⟨m, x, y⟩
  rw [Env.find?_drop, Env.find?_drop]
  simp [x, y, a q m]

private theorem bind (h : Binds xs ys live') : Agree live' (Env.ofList xs vs) (Env.ofList ys vs) :=
  fun q m => bind_eq h.1 (h.2 q m) (.inl rfl)

private theorem drop_nil (V : Env Sierra.Value) : (V.drop []).setAll [] [] = V := by
  simp [Env.drop, Env.setAll]

end Env

/-- Suspended callers: at the resume node, any returned tuple of the right size gives equal values
to its live pairs. -/
inductive Stack (d : Side) (w : Witness Place) :
    List (Simulation.Frame Unit) → List SierraSteps.Frame → List SierraSteps.Frame → Prop
  /-- None. -/
  | nil : Stack d w [] [] []
  /-- The most recent caller and the rest. -/
  | cons {f a b fs k l m} : w.nodes[f.node]? = some m → a.pc = m.data.pc d →
      b.pc = m.data.pc d.other → a.results.length = b.results.length →
      (∀ vs : List Sierra.Value, vs.length = a.results.length →
        Agree (m.data.view d) (a.saved.setAll a.results vs) (b.saved.setAll b.results vs)) →
      Stack d w fs k l → Stack d w (f :: fs) (a :: k) (b :: l)

/-- Related states of a node, side `d` first. `same` relates the contexts of the two sides. -/
def meaning (d : Side) (w : Witness Place) (same : Prop) : Meaning State State where
  Ctx := Unit
  base _ := True
  link _ _ := True
  rel k _ fs x y := same ∧ ∃ m V W a b, w.nodes[k]? = some m ∧ x = .running (m.data.pc d) V a ∧
    y = .running (m.data.pc d.other) W b ∧ Agree (m.data.view d) V W ∧ Stack d w fs a b

section Steps

variable {E R : Type} {sem : Operations} {ev : Nat → Events E}
  {decode : List Sierra.Value → R → Prop} {H : RunContext} {p : Listing}
  {pc : Nat} {V : Env Sierra.Value} {k : List SierraSteps.Frame} {e : List E} {s : State}

/-- One listing in one context. -/
abbrev sys (sem : Operations) (ev : Nat → Events E) (decode : List Sierra.Value → R → Prop)
    (H : RunContext) (p : Listing) : Lts State E R := sierra (p.code sem) H (p.emit ev) decode

private theorem op_iff {l site args brs} (h : p.rows[pc]? = some (.op l site args brs)) :
    (sys sem ev decode H p).step (.running pc V k) e s ↔ ∃ S ins b outs, sem l site = some S ∧
      V.get args = some ins ∧ (S H).pre ins ∧ (S H).rel b ins outs ∧ e = ev l site ins b outs ∧
      s = .select brs b (V.drop args) outs k := by
  have hc : p.code sem pc = (sem l site).map (.invoke · args brs) := by simp [Listing.code, Row.code, h]
  constructor
  · rintro ⟨rfl, a⟩
    cases hs : sem l site with
    | none => rw [hs] at hc; cases a <;> simp_all
    | some S =>
      rw [hs] at hc
      cases a with
      | invoke hp hv pre rel =>
        cases Option.some.inj (hp.symm.trans hc)
        exact ⟨S, _, _, _, rfl, hv, pre, rel, by simp [Listing.emit, h, hv], rfl⟩
      | _ => simp_all
  · rintro ⟨S, ins, b, outs, hs, hv, pre, rel, rfl, rfl⟩
    exact ⟨by simp [Listing.emit, h, hv], .invoke (by rw [hc, hs]; rfl) hv pre rel⟩

private theorem call_iff {entry ps args xs} (h : p.rows[pc]? = some (.call entry ps args xs)) :
    (sys sem ev decode H p).step (.running pc V k) e s ↔ ∃ ins, V.get args = some ins ∧ e = [] ∧
      s = .running entry (Env.ofList ps ins) (⟨pc + 1, V.drop args, xs⟩ :: k) := by
  have hc : p.code sem pc = some (.call entry ps args xs) := by simp [Listing.code, Row.code, h]
  constructor
  · rintro ⟨rfl, a⟩
    cases a with
    | call hp hv => cases Option.some.inj (hp.symm.trans hc); exact ⟨_, hv, rfl, rfl⟩
    | _ => simp_all
  · rintro ⟨ins, hv, rfl, rfl⟩; exact ⟨rfl, .call hc hv⟩

private theorem ret_iff {args} (h : p.rows[pc]? = some (.ret args)) :
    (sys sem ev decode H p).step (.running pc V k) e s ↔ ∃ vs, V.get args = some vs ∧ e = [] ∧
      s = .reply vs k := by
  have hc : p.code sem pc = some (.ret args) := by simp [Listing.code, Row.code, h]
  constructor
  · rintro ⟨rfl, a⟩
    cases a with
    | ret hp hv => cases Option.some.inj (hp.symm.trans hc); exact ⟨_, hv, rfl, rfl⟩
    | _ => simp_all
  · rintro ⟨vs, hv, rfl, rfl⟩; exact ⟨rfl, .ret hc hv⟩

private theorem skip_iff {t} (h : p.rows[pc]? = some (.skip t)) :
    (sys sem ev decode H p).step (.running pc V k) e s ↔ e = [] ∧
      s = .select [(t, [])] 0 (V.drop []) [] k := by
  have hc : p.code sem pc = some (.invoke (fun _ => nothing) [] [(t, [])]) := by
    simp [Listing.code, Row.code, h]
  constructor
  · rintro ⟨rfl, a⟩
    cases a with
    | invoke hp hv pre rel =>
      cases Option.some.inj (hp.symm.trans hc)
      obtain ⟨rfl, _, rfl⟩ := rel
      exact ⟨by simp [Listing.emit, h], rfl⟩
    | _ => simp_all
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [Listing.emit, h], .invoke hc rfl rfl ⟨rfl, rfl, rfl⟩⟩

private theorem select_iff {brs : List (Nat × List Nat)} {b : Nat} {outs : List Sierra.Value} :
    (sys sem ev decode H p).step (.select brs b V outs k) e s ↔ ∃ t xs, brs[b]? = some (t, xs) ∧
      outs.length = xs.length ∧ e = [] ∧ s = .running t (V.setAll xs outs) k := by
  constructor
  · rintro ⟨rfl, a⟩; cases a with | select br len => exact ⟨_, _, br, len, rfl, rfl⟩
  · rintro ⟨t, xs, br, len, rfl, rfl⟩; exact ⟨rfl, .select br len⟩

private theorem reply_iff {vs : List Sierra.Value} {f : SierraSteps.Frame} :
    (sys sem ev decode H p).step (.reply vs (f :: k)) e s ↔ vs.length = f.results.length ∧
      e = [] ∧ s = .running f.pc (f.saved.setAll f.results vs) k := by
  constructor
  · rintro ⟨rfl, a⟩; cases a with | resume len => exact ⟨len, rfl, rfl⟩
  · rintro ⟨len, rfl, rfl⟩; exact ⟨rfl, .resume len⟩

private theorem skip_run {t} (h : p.rows[pc]? = some (.skip t)) :
    (sys sem ev decode H p).Steps 2 (.running pc V k) [] (.running t V k) := by
  have a := (skip_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (V := V) (k := k) h).mpr
    ⟨rfl, rfl⟩
  have b := (select_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (p := p) (k := k)
    (V := V.drop []) (brs := [(t, [])]) (b := 0) (outs := [])).mpr ⟨t, [], rfl, rfl, rfl, rfl⟩
  rw [drop_nil] at b
  exact .cons a (.one b)

/-- Between statements. -/
private def Between : State → Prop
  | .running .. => True
  | _ => False

/-- A block that ends at the next statement. One intermediate state is allowed. -/
private theorem block {m : Meaning State State} {follower : Lts State E R} {d : Side}
    {Honest : Prop} {n : Node Place} {c fs y}
    (next : ∀ e s, (sys sem ev decode H p).step (.running pc V k) e s →
      (Between s ∧ m.Arrives follower d n c fs y true e s) ∨
      (¬ Between s ∧ (∀ r, (sys sem ev decode H p).final s r → m.Ends follower y e r) ∧
        (∀ e' t, (sys sem ev decode H p).step s e' t →
          Between t ∧ m.Arrives follower d n c fs y true (e ++ e') t) ∧
        (Honest → ¬ (sys sem ev decode H p).Stuck s)))
    (live : Honest → ¬ (sys sem ev decode H p).Stuck (.running pc V k)) :
    m.Local (sys sem ev decode H p) follower d Honest n c fs (.running pc V k) y := by
  refine .block (fun s => ¬ Between s) (fun r ⟨_, h, _⟩ => nomatch h) ?_
    fun h => ⟨live h, 1, ?_⟩
  · intro e s i es t a run
    rcases next e s a with ⟨b, arr⟩ | ⟨b, stop, go, _⟩
    · cases run with
      | refl => exact ⟨fun h => (h b).elim, fun _ => by simpa using arr⟩
      | cons h => exact (h b).elim
    · cases run with
      | refl => exact ⟨fun _ r f => by simpa using stop r f, fun h => (h b).elim⟩
      | cons _ a' run =>
        obtain ⟨b', arr⟩ := go _ _ a'
        cases run with
        | refl => exact ⟨fun h => (h b').elim, fun _ => by simpa using arr⟩
        | cons h => exact (h b').elim
  · intro e s i es t a run
    rcases next e s a with ⟨b, _⟩ | ⟨b, _, go, ok⟩
    · cases run with
      | refl => exact ⟨Nat.zero_le _, fun h => (h b).elim⟩
      | cons h => exact (h b).elim
    · cases run with
      | refl => exact ⟨Nat.zero_le _, fun _ => ok h⟩
      | cons _ a' run =>
        obtain ⟨b', _⟩ := go _ _ a'
        cases run with
        | refl => exact ⟨Nat.le_refl _, fun h => (h b').elim⟩
        | cons h => exact (h b').elim

end Steps

section Local

variable {E R : Type} {sem : Operations} {ev : Nat → Events E}
  {decode : List Sierra.Value → R → Prop} {H : RunContext} {P F : Listing} {d : Side}
  {w : Witness Place} {same : Prop}

private theorem open_running {pc V k} (r : R) :
    ¬ (sys sem ev decode H P).final (.running pc V k) r := fun ⟨_, h, _⟩ => nomatch h

private theorem open_select {brs b V outs k} (r : R) :
    ¬ (sys sem ev decode H P).final (.select brs b V outs k) r := fun ⟨_, h, _⟩ => nomatch h

private theorem open_reply {vs f k} (r : R) :
    ¬ (sys sem ev decode H P).final (.reply vs (f :: k)) r := fun ⟨_, h, _⟩ => nomatch h

private theorem unstuck {S E R : Type} {m : Lts S E R} {s : S} (f : ∀ r, ¬ m.final s r)
    (h : ¬ m.Stuck s) : ∃ e t, m.step s e t :=
  Classical.byContradiction fun g => h ⟨f, fun e t a => g ⟨e, t, a⟩⟩

private theorem jump {n : Node Place} {fs y j es y' x' k m V W a b} {e : Edge} {moved : Bool}
    (hs : same) (he : e ∈ n.edges) (hc : e.control = .jump k) (hm : w.nodes[k]? = some m)
    (still : moved = true ∨ e.moves d = false)
    (run : (sys sem ev decode H F).Steps j y es y') (pos : e.moves d.other = true → 0 < j)
    (hx : x' = .running (m.data.pc d) V a) (hy : y' = .running (m.data.pc d.other) W b)
    (ag : Agree (m.data.view d) V W) (st : Stack d w fs a b) :
    (meaning d w same).Arrives (sys sem ev decode H F) d n () fs y moved es x' :=
  ⟨e, he, still, j, y', k, (), fs, run, pos, hc ▸ .jump (fun _ => id) id,
    hs, m, V, W, a, b, hm, hx, hy, ag, st⟩

/-- **The local obligation**, for either driver. -/
theorem local_of_fit {Honest : Prop} {n : Node Place} {k fs x y}
    (hn : w.nodes[k]? = some n) (fit : Fit w d P F n)
    (rel : (meaning d w same).rel k () fs x y)
    (safe : Honest → (sys sem ev decode H F).Safe y) :
    (meaning d w same).Local (sys sem ev decode H P) (sys sem ev decode H F) d Honest n () fs x y := by
  obtain ⟨hs, n', V, W, a, b, hn', rfl, rfl, ag, st⟩ := rel
  cases Option.some.inj (hn.symm.trans hn')
  cases fit with
  | @op l s args args' brs brs' hP hF reads len arms =>
    have get := get_eq reads ag
    refine block (fun e t h => .inr ?_) fun h stuck => ?_
    · obtain ⟨S, ins, j, outs, hS, hv, pre, rel, rfl, rfl⟩ := (op_iff hP).mp h
      have go := (op_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (V := W) (k := b)
        hF).mpr ⟨S, ins, j, outs, hS, get ▸ hv, pre, rel, rfl, rfl⟩
      refine ⟨id, fun r f => (open_select r f).elim, fun e' t h => ?_, fun h stuck => ?_⟩
      · obtain ⟨t, xs, br, size, rfl, rfl⟩ := select_iff.mp h
        refine ⟨trivial, ?_⟩
        obtain ⟨⟨t', ys⟩, br'⟩ : ∃ z, brs'[j]? = some z :=
          ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp br).1)⟩
        obtain ⟨k, m, he, hm, rfl, rfl, c⟩ := arms j t xs t' ys br br'
        have go' := (select_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (p := F)
          (V := W.drop args') (k := b)).mpr ⟨_, ys, br', size.trans c.1, rfl, rfl⟩
        exact jump hs he rfl hm (.inl rfl) (by simpa using Lts.Steps.cons go (.one go'))
          (fun _ => by decide) rfl rfl (carry c ag size) st
      · obtain ⟨e', t, h⟩ := unstuck open_select (safe h 1 _ _ (.one go))
        obtain ⟨t', ys, br', size, _⟩ := select_iff.mp h
        obtain ⟨⟨t, xs⟩, br⟩ : ∃ z, brs[j]? = some z :=
          ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.mp br').1)⟩
        obtain ⟨_, _, _, _, _, _, c⟩ := arms j t xs t' ys br br'
        exact stuck.2 _ _ (select_iff.mpr ⟨t, xs, br, size.trans c.1.symm, rfl, rfl⟩)
    · obtain ⟨e, t, h⟩ := unstuck open_running (safe h 0 _ _ (.refl _))
      obtain ⟨S, ins, j, outs, hS, hv, pre, rel, _⟩ := (op_iff hF).mp h
      exact stuck.2 _ _ ((op_iff hP).mpr ⟨S, ins, j, outs, hS, get ▸ hv, pre, rel, rfl, rfl⟩)
  | @call e e' ps ps' args args' xs xs' k r m m' hP hF reads he hm hs1 hs2 binds hm' hr1 hr2 c =>
    have get := get_eq reads ag
    refine block (fun o t h => .inl ?_) fun h stuck => ?_
    · obtain ⟨ins, hv, rfl, rfl⟩ := (call_iff hP).mp h
      have go := (call_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (V := W) (k := b)
        hF).mpr ⟨ins, get ▸ hv, rfl, rfl⟩
      refine ⟨trivial, _, he, .inl rfl, 1, _, k, (), ⟨r, ()⟩ :: fs, .one go, fun _ => by decide,
        .call (fun _ => id) id trivial, hs, m, _, _, _, _, hm, by rw [hs1], by rw [hs2],
        bind binds, .cons hm' hr1.symm hr2.symm c.1 (fun vs size => carry c ag size) st⟩
    · obtain ⟨o, t, h⟩ := unstuck open_running (safe h 0 _ _ (.refl _))
      obtain ⟨ins, hv, _⟩ := (call_iff hF).mp h
      exact stuck.2 _ _ ((call_iff hP).mpr ⟨ins, get ▸ hv, rfl, rfl⟩)
  | @ret args args' hP hF reads he =>
    have get := get_eq reads ag
    refine block (fun o t h => .inr ?_) fun h stuck => ?_
    · obtain ⟨vs, hv, rfl, rfl⟩ := (ret_iff hP).mp h
      have go := (ret_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (V := W) (k := b)
        hF).mpr ⟨vs, get ▸ hv, rfl, rfl⟩
      cases st with
      | nil =>
        refine ⟨id, ?_, ?_, fun h stuck => ?_⟩
        · rintro r ⟨_, h, dec⟩
          cases h
          exact ⟨1, _, .one go, vs, rfl, dec⟩
        · rintro _ _ ⟨_, h⟩; cases h
        · have ok := safe h 1 _ _ (.one go)
          refine ok ⟨fun r ⟨_, h, dec⟩ => ?_, fun _ _ ⟨_, h⟩ => nomatch h⟩
          cases h
          exact stuck.1 r ⟨vs, rfl, dec⟩
      | @cons f a b fs k l m hm h1 h2 size saved st =>
        refine ⟨id, fun r f => (open_reply r f).elim, fun e' t h => ?_, fun h stuck => ?_⟩
        · obtain ⟨len, rfl, rfl⟩ := reply_iff.mp h
          have go' := (reply_iff (sem := sem) (ev := ev) (decode := decode) (H := H) (p := F)
            (k := l)).mpr ⟨len.trans size, rfl, rfl⟩
          exact ⟨trivial, _, he, .inl rfl, 2, _, f.node, (), fs,
            by simpa using Lts.Steps.cons go (.one go'), fun _ => by decide, .ret, hs, m, _, _, _, _,
            hm, by rw [h1], by rw [h2], saved vs len, st⟩
        · obtain ⟨e', t, h⟩ := unstuck open_reply (safe h 1 _ _ (.one go))
          obtain ⟨len, _⟩ := reply_iff.mp h
          exact stuck.2 _ _ (reply_iff.mpr ⟨len.trans size.symm, rfl, rfl⟩)
    · obtain ⟨o, t, h⟩ := unstuck open_running (safe h 0 _ _ (.refl _))
      obtain ⟨vs, hv, _⟩ := (ret_iff hF).mp h
      exact stuck.2 _ _ ((ret_iff hP).mpr ⟨vs, get ▸ hv, rfl, rfl⟩)
  | @skip e k m he hc hm hP hF sub =>
    have ag' : Agree (m.data.view d) V W := fun q h => ag q (sub q h)
    obtain ⟨j, run, pos⟩ : ∃ j, (sys sem ev decode H F).Steps j
        (.running (n.data.pc d.other) W b) [] (.running (m.data.pc d.other) W b) ∧
        (e.moves d.other = true → 0 < j) := by
      split at hF
      · exact ⟨2, skip_run hF, fun _ => by decide⟩
      · rename_i no; rw [hF]; exact ⟨0, .refl _, fun h => (no h).elim⟩
    split at hP
    · refine block (fun o t h => .inr ?_) fun h stuck => ?_
      · obtain ⟨rfl, rfl⟩ := (skip_iff hP).mp h
        refine ⟨id, fun r f => (open_select r f).elim, fun e' t h => ?_, fun _ stuck => ?_⟩
        · obtain ⟨t, xs, br, size, rfl, rfl⟩ := select_iff.mp h
          cases br
          rw [drop_nil]
          exact ⟨trivial, jump hs he hc hm (.inl rfl) run pos rfl rfl ag' st⟩
        · exact stuck.2 _ _ (select_iff.mpr ⟨_, [], rfl, rfl, rfl, rfl⟩)
      · exact stuck.2 _ _ ((skip_iff hP).mpr ⟨rfl, rfl⟩)
    · rename_i no
      exact .stutter (jump hs he hc hm (.inr (by simpa using no)) run pos (by rw [hP]) rfl ag' st)

end Local

/-! ## Whole programs -/

variable {I E R : Type} {sem : Operations} {inv : I → Nat × List Sierra.Value}
  {enforced reference : I → RunContext → Prop} {sub : ∀ i H, reference i H → enforced i H}
  {ev : Nat → Events E} {decode : List Sierra.Value → R → Prop}

private theorem starts {p q : Listing} {w : Witness Place} (ok : checker.refusals p q w = [])
    (i : I) (H : RunContext) :
    ((p.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2)) = none ∧
      (q.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2)) = none) ∨
    ∃ a b : Nat × Env Sierra.Value,
      (p.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2)) = some a ∧
      (q.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2)) = some b ∧
      (meaning .source w (H = H)).Starts w (.running a.1 a.2 []) (.running b.1 b.2 []) ∧
      (meaning .target w (H = H)).Starts w (.running b.1 b.2 []) (.running a.1 a.2 []) := by
  rcases entry_fit (Checker.whole_ok ok) (inv i).1 with ⟨a, b⟩ | ⟨f, g, k, m, hf, hg, hk, hm, s, t, bi⟩
  · exact .inl ⟨by rw [a]; rfl, by rw [b]; rfl⟩
  · refine .inr ⟨_, _, by rw [hf]; rfl, by rw [hg]; rfl, ⟨k, hk, (), trivial, rfl, m, _, _, _, _, hm,
      by rw [← s]; rfl, by rw [← t]; rfl, bind bi, .nil⟩, ⟨k, hk, (), trivial, rfl, m, _, _, _, _, hm,
      by rw [← t]; rfl, by rw [← s]; rfl, ?_, .nil⟩⟩
    intro q h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (show q ∈ m.data.live.map Prod.swap from h)
    exact (bind bi (vs := (inv i).2) r hr).symm

/-- The pass, with the target driving: an arbitrary accepted context. -/
def justification : Justification checker
    (Listing.machine sem inv enforced reference sub ev decode)
    (Listing.machine sem inv enforced reference sub ev decode) where
  meaning _ _ w _ v t := meaning .target w (v = t)
  legal _ := trivial
  init {p q w} ok i t y ht := by
    rintro ⟨e, h, rfl⟩
    rcases starts (inv := inv) ok i t with ⟨_, b⟩ | ⟨a, b, ha, hb, _, rel⟩
    · cases b.symm.trans h
    · cases Option.some.inj (hb.symm.trans h)
      exact ⟨t, _, ht, ⟨a, ha, rfl⟩, id, rel⟩
  starts {p q w} ok i source t ht := by
    obtain ⟨_, e, h, _⟩ := source t ht
    rcases starts (inv := inv) ok i t with ⟨a, _⟩ | ⟨a, b, _, hb, _⟩
    · cases a.symm.trans h
    · exact ⟨_, b, hb, rfl⟩
  prepare {p q w} ok i v x hv := by
    rintro ⟨e, h, rfl⟩
    rcases starts (inv := inv) ok i v with ⟨a, _⟩ | ⟨a, b, ha, hb, _, rel⟩
    · cases a.symm.trans h
    · cases Option.some.inj (ha.symm.trans h)
      exact ⟨v, _, hv, ⟨b, hb, rfl⟩, rel⟩
  step {p q w} ok i v t k n c fs x y hn _ rel g := by
    obtain ⟨rfl, _⟩ := id rel
    exact local_of_fit hn (node_fit (k := k) (Checker.node_ok ok hn)).flip rel fun h => g h.2

/-- The same witness with the source driving. -/
def forward : (justification (sem := sem) (inv := inv) (sub := sub) (ev := ev)
    (decode := decode)).Forward where
  meaning _ _ w _ v t := meaning .source w (v = t)
  prepare {p q w} ok i v x hv := by
    rintro ⟨e, h, rfl⟩
    rcases starts (inv := inv) ok i v with ⟨a, _⟩ | ⟨a, b, ha, hb, rel, _⟩
    · cases a.symm.trans h
    · cases Option.some.inj (ha.symm.trans h)
      exact ⟨v, _, hv, ⟨b, hb, rfl⟩, rel⟩
  step {p q w} ok i v t k n c fs x y hn _ rel _ := by
    obtain ⟨rfl, _⟩ := id rel
    exact local_of_fit hn (node_fit (k := k) (Checker.node_ok ok hn)) rel False.elim

/-- **Whole programs.** An accepted witness gives preservation for all invocations, all operation
relations and all accepted contexts, with any call depth. The source may allocate. -/
theorem relocated {p q : Listing} {w : Witness Place} (ok : checker.refusals p q w = [])
    (d : Defined (Listing.machine sem inv enforced reference sub ev decode).semantics p)
    (settled : (Listing.machine sem inv enforced reference sub ev decode).Settled p) :
    Preserves (Listing.machine sem inv enforced reference sub ev decode).semantics
      (Listing.machine sem inv enforced reference sub ev decode).semantics p q :=
  forward.sound ok d settled

/-! ## From the target back to the source

The witness is symmetric, so what an existing analysis proves about the target program also holds
for the source, and the premises of `relocated` need not be proved again. -/

section Back

variable {p q : Listing} {w : Witness Place} (ok : checker.refusals p q w = [])

include ok in
/-- An accepted witness carries `Defined` from the target to the source. -/
theorem defined_back
    (d : Defined (Listing.machine sem inv enforced reference sub ev decode).semantics q) :
    Defined (Listing.machine sem inv enforced reference sub ev decode).semantics p := by
  refine Machine.defined_of_ok d.inhabited trivial (fun i => ?_) (fun i H hH => ?_) ?_
  · obtain ⟨_, H, _, _, hH, _⟩ := d.total i; exact ⟨H, hH⟩
  · rcases starts (inv := inv) ok i H with ⟨_, b⟩ | ⟨a, _, ha, _⟩
    · exact (d.safe i ⟨H, hH, .inl fun _ ⟨_, h, _⟩ => nomatch b.symm.trans h⟩).elim
    · exact ⟨_, a, ha, rfl⟩
  · rintro i H _ hH ⟨e, h, rfl⟩
    rcases starts (inv := inv) ok i H with ⟨a, _⟩ | ⟨a, b, ha, hb, rel, _⟩
    · cases a.symm.trans h
    · cases Option.some.inj (ha.symm.trans h)
      have good := Machine.honest_ok d hH ⟨b, hb, rfl⟩
      obtain ⟨k, rel⟩ := rel.related (Checker.graph_ok ok)
      exact Meaning.AllLocal.settle (Honest := True)
        (guard := (sys sem ev decode H q).Safe) (Checker.graph_ok ok) (fun g p => g.after p)
        (fun k n _ _ _ _ hn _ rel g => local_of_fit hn (node_fit (k := k) (Checker.node_ok ok hn)) rel
          fun _ => g) trivial rel good.1 good.2

include ok in
/-- It carries `Settled` back as well. -/
theorem settled_back
    (d : Defined (Listing.machine sem inv enforced reference sub ev decode).semantics q)
    (h : (Listing.machine sem inv enforced reference sub ev decode).Settled q) :
    (Listing.machine sem inv enforced reference sub ev decode).Settled p := by
  rintro i o ⟨H, _, n, hH, ⟨e, he, rfl⟩, run⟩
  rcases starts (inv := inv) ok i H with ⟨a, _⟩ | ⟨a, b, ha, hb, rel, _⟩
  · cases a.symm.trans he
  · cases Option.some.inj (ha.symm.trans he)
    obtain ⟨k, rel⟩ := rel.related (Checker.graph_ok ok)
    obtain ⟨j, run⟩ := ((forward.step ok i H H).matches (Checker.graph_ok ok)
      fun _ _ => trivial).transfer (w.rank_wf .source) n k _ _ o ⟨rel, trivial⟩ run
    obtain ⟨H', y, n', hH', st, run⟩ := h i o ⟨H, _, j, hH, ⟨b, hb, rfl⟩, run⟩
    obtain ⟨v, x, _, sx, hon, rel⟩ := justification.init ok i H' y (sub i H' hH') st
    obtain ⟨j, run⟩ := justification.follow ok (defined_back ok d) sx rel run
    exact ⟨v, x, j, hon hH', sx, run⟩

include ok in
/-- **Whole programs, from facts about the target only.** -/
theorem relocated_back
    (d : Defined (Listing.machine sem inv enforced reference sub ev decode).semantics q)
    (h : (Listing.machine sem inv enforced reference sub ev decode).Settled q) :
    Preserves (Listing.machine sem inv enforced reference sub ev decode).semantics
      (Listing.machine sem inv enforced reference sub ev decode).semantics p q :=
  relocated ok (defined_back ok d) (settled_back ok d h)

end Back

end HairyCairoSpec.Simulation.Relocate
