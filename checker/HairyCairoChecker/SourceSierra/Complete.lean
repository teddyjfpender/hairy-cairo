import HairyCairoChecker.SourceSierra.Explore

/-!
# An exploration lists every ending

`explore_sound` is the soundness theorem of `explore`. Each kind of step has a lemma that sends
every finished Sierra run from a state to a shorter or equal run from one of the listed states, with
the same ending of the source. A cut point is used only for the callee, whose run is shorter, so
recursion needs no measure. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoSpec.Sierra (RunContext)

/-! ## Environments -/

theorem map_set_all {α β : Type} (f : α → β) : ∀ {xs : List Nat} {vs : List α} {E : Refine.Env α},
    (E.setAll xs vs).map f = (E.map f).setAll xs (vs.map f)
  | [], _, _ => by simp only [Refine.Env.setAll]
  | _ :: _, [], _ => by simp only [Refine.Env.setAll, List.map_nil]
  | x :: xs, v :: vs, E => by
    simp only [Refine.Env.setAll, List.map_cons]; exact map_set_all f

theorem map_drop {α β : Type} (f : α → β) (E : Refine.Env α) (xs : List Nat) :
    (E.drop xs).map f = (E.map f).drop xs := by
  simp only [Refine.Env.drop, Refine.Env.map, List.filter_map]; rfl

theorem get_map {α β : Type} (f : α → β) {E : Refine.Env α} : ∀ {xs : List Nat} {vs : List α},
    E.get xs = some vs → (E.map f).get xs = some (vs.map f)
  | [], _, e => by simp only [Refine.Env.get, List.mapM_nil] at e ⊢; cases e; rfl
  | x :: xs, vs, e => by
    simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨a, ha, as, has, rfl⟩ := e
    exact ⟨f a, by rw [Refine.Env.find?_map, ha]; rfl, as.map f, get_map f has, rfl⟩

/-! ## What scoping gives -/

variable {full : Prop} {H : RunContext} {w w' : World} {n : Nat}

theorem Holds.agree (h : ∀ i < n, w i = w' i) {fs : List Fact}
    (b : (fs.all fun f => f.term.below n) = true) (k : Holds w fs) : Holds w' fs :=
  fun f m => Fact.holds_congr h (List.all_eq_true.mp b f m) (k f m)

theorem Stored.agree (h : ∀ i < n, w i = w' i) {s : Stored}
    (b : (s.start.below n && s.cells.all (Term.below n)) = true) (k : s.holds full H.heap w) :
    s.holds full H.heap w' := by
  simp only [Bool.and_eq_true] at b
  intro f i t e
  rw [← Term.eval_congr h b.1, ← Term.eval_congr h (List.all_eq_true.mp b.2 t
    (List.mem_of_getElem? e))]
  exact k f i t e

theorem store_agree (h : ∀ i < n, w i = w' i) {E : Refine.Env Cells}
    (b : (E.all fun x => x.2.all (Term.below n)) = true) :
    E.map (cellsDen w) = E.map (cellsDen w') :=
  List.map_congr_left fun x m => by
    rw [show cellsDen w x.2 = cellsDen w' x.2 from words_congr h (List.all_eq_true.mp b x m)]

theorem Known.append {fs gs : List Fact} {hs ks : List Stored} (a : Known full H w fs hs)
    (b : Known full H w gs ks) : Known full H w (fs ++ gs) (hs ++ ks) :=
  ⟨fun f m => (List.mem_append.mp m).elim (a.1 f) (b.1 f),
    fun f m => (List.mem_append.mp m).elim (a.2 f) (b.2 f)⟩

/-! ## One step for all runs -/

variable {cx : Context} {N : Nat}

/-- Every finished run from `s` goes on from one of the states, with the same ending. -/
def State.Covered (cx : Context) (full : Prop) (H : RunContext) (N : Nat) (s : State)
    (ss : List State) : Prop :=
  ∀ w v least most, Known full H w s.facts s.heap → s.Owes cx.price w v least most →
    ∀ V, Tracks V (s.store.map (cellsDen w)) → ∀ k ≤ N,
    ∀ vs, ReturnsIn (recorded full cx.p cx.md) H k s.pc V vs →
    ∃ s' ∈ ss, ∃ w' v', (∀ i < s.ints, w i = w' i) ∧ s.ints ≤ s'.ints ∧
      Known full H w' s'.facts s'.heap ∧ s'.Owes cx.price w' v' least most ∧
      ∃ V', Tracks V' (s'.store.map (cellsDen w')) ∧
      (∃ k' ≤ N, ReturnsIn (recorded full cx.p cx.md) H k' s'.pc V' vs) ∧
      ∀ r, Shows v' (fun cut => (s'.src.den w' v').den cx.P cut) r →
        Shows v (fun cut => (s.src.den w v).den cx.P cut) r

/-- A step of the source that keeps the counter goes from a source with gas to one with gas. -/
theorem kept_some {s : State} {c : SCfg} {u : Purse} (e : s.kept c = some u) :
    s.purse = some u ∧ spentFocus s.src.focus = false ∧ spentFocus c.focus = false := by
  unfold State.kept at e
  split at e
  · cases e
  · next no =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at no
    exact ⟨e, no⟩

theorem source_covered {s : State} {ss : List State} (e : s.source cx = .ok ss) :
    s.Covered cx full H N ss := by
  intro w v least most kn ow V tr k le vs run
  have step := fun cut => SCfg.step_sound (P := cx.P) (cut := cut) kn.1 (hints := s.hints) s.src v
  unfold State.source at e
  split at e
  · next c q =>
    cases e
    simp only [q, Move.Of] at step
    refine ⟨_, .head _, w, v, fun _ _ => rfl, Nat.le_refl _, kn, fun u e => ?_, V, tr, ⟨k, le, run⟩,
      fun r h => h.congr step⟩
    obtain ⟨a, b, d⟩ := kept_some e
    have := ow u a
    rw [b] at this
    show Owed _ _ _ _ _ (spentFocus c.focus) _
    rw [d]; exact this
  · next c q =>
    split at e
    case isFalse => cases e
    cases e
    simp only [q, Move.Of] at step
    refine ⟨_, .head _, w, v + 1, fun _ _ => rfl, Nat.le_refl _, kn, fun u e => ?_, V, tr,
      ⟨k, le, run⟩, fun r h => Shows.visit step h⟩
    obtain ⟨a, b, d⟩ := kept_some e
    have := ow u a
    rw [b] at this
    show Owed _ _ _ _ _ (spentFocus c.focus) _
    rw [d]; exact this.tick
  · next f _ =>
    cases e
    rcases Fact.holds_or f w with t | t
    · exact ⟨_, .head _, w, v, fun _ _ => rfl, Nat.le_refl _,
        Known.append (hs := []) ⟨novel_sound (Fact.learn_sound kn.1 t), nofun⟩ kn, ow, V, tr,
        ⟨k, le, run⟩,
        fun r h => h⟩
    · exact ⟨_, .tail _ (.head _), w, v, fun _ _ => rfl, Nat.le_refl _,
        Known.append (hs := []) ⟨novel_sound (Fact.learn_sound kn.1 t), nofun⟩ kn, ow, V, tr,
        ⟨k, le, run⟩,
        fun r h => h⟩
  · cases e

/-! ## Library functions -/

theorem Felt.ofInt_natCast (n : Nat) : Felt.ofInt (n : Int) = Felt.ofNat' n := by
  refine Fin.ext ?_
  rw [Felt.val_ofInt]
  show _ = n % PRIME
  omega

/-- A read of one cell. -/
theorem read_one {h : Sierra.Heap} {e x : Felt} (r : h.read e 1 = some [x]) : h e.val = some x := by
  simp only [Sierra.Heap.read, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Nat.add_zero] at r
  obtain ⟨y, hy, z, hz, q⟩ := r
  cases hz; cases q; exact hy

theorem append_sound {s : State} {args : List Cells} {es : List Exit} {b : Nat}
    {outs : List Sierra.Value} (e : appendExits s args = some es)
    (kn : Known full H w s.facts s.heap)
    (rel : ((recordSem full Impl.arrayAppend.sem) H).rel b (args.map (cellsDen w)) outs) :
    ∃ x ∈ es, x.Of full H.heap s.ints w b outs := by
  unfold appendExits at e
  split at e
  · next a c v =>
    cases e
    obtain ⟨⟨rfl, a', c', v', q, rfl⟩, written⟩ := rel
    refine ⟨_, .head _, rfl, w, fun _ _ => rfl, noFacts, ?_, ?_⟩
    · intro st m
      dsimp only at m
      split at m
      · next x h found =>
        obtain rfl := List.mem_singleton.mp m
        have ok := List.find?_some found
        simp only [Bool.and_eq_true] at ok
        have old := kn.2 h (List.mem_of_find?_eq_some found)
        intro f k t at_
        by_cases lt : k < h.cells.length
        · exact old f k t (by simpa only [List.getElem?_append_left lt] using at_)
        · obtain rfl : k = h.cells.length := by
            have := (List.getElem?_eq_some_iff.mp at_).1
            simp at this; omega
          simp only [List.getElem?_concat_length, Option.some.injEq] at at_
          subst at_
          have here := written f _ _ _ rfl
          have cell : (Felt.ofInt (c.eval w)).val =
              ((Felt.ofInt (h.start.eval w)).val + h.cells.length) % PRIME := by
            rw [Term.same_sound ok.2 w]
            simp only [Term.eval, ofInt_add, Felt.ofInt_natCast]
            exact Nat.add_mod_mod _ _ _
          rw [← cell]
          exact read_one here
      · cases m
    · simp only [List.map_cons, List.map_nil, words, List.cons.injEq, and_true] at q
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := q
      simp only [List.map_cons, List.map_nil, words, Term.eval, ofInt_add, Felt.ofInt_natCast,
        List.length_map]
  · cases e

theorem exits_sound {s : State} {op : Impl} {args : List Cells} {es : List Exit} {b : Nat}
    {outs : List Sierra.Value} (e : exits s op args = some es)
    (kn : Known full H w s.facts s.heap)
    (fit : (args.all fun c => c.all (Term.below s.ints)) = true)
    (pre : (relation full op H).pre (args.map (cellsDen w)))
    (rel : (relation full op H).rel b (args.map (cellsDen w)) outs) :
    ∃ x ∈ es, x.Of full H.heap s.ints w b outs := by
  unfold exits at e
  unfold relation at pre rel
  split at e
  · next q => subst q; exact append_sound e kn (by simpa using rel)
  next q =>
  rw [ite_eq_right q] at pre rel
  split at e
  · next q =>
    obtain ⟨sem, q⟩ := Option.isSome_iff_exists.mp q
    simp only [q] at pre rel
    exact (checkedRule s.hints op).2 sem q full H.heap s.facts s.ints args es w b outs e kn.1 fit pre rel
  · next q =>
    simp only [Option.not_isSome_iff_eq_none.mp q] at pre rel
    obtain ⟨r, _, e⟩ := Option.bind_eq_some_iff.mp e
    exact r.2 H full H.heap s.facts s.ints args es w b outs e kn.1 fit pre rel

/-- The next state of a library function, with the relation that it satisfies. -/
theorem invoke_steps {s : State} {op : Impl} {args : List Nat} {brs : List SBranch}
    {ss : List State} (src : sourceAt cx.p cx.md s.pc = some (op, args, brs))
    (e : s.invoke cx op args brs = .ok ss) (kn : Known full H w s.facts s.heap) {V : Refine.Env Sierra.Value}
    (tr : Tracks V (s.store.map (cellsDen w))) {k : Nat} (le : k ≤ N) {vs : List Refine.Value}
    (run : ReturnsIn (recorded full cx.p cx.md) H k s.pc V vs) :
    ∃ cells x s' w', s' ∈ ss ∧ s.after (branchTargets s.pc brs) args
        (s.purse.bind (·.step cx.price s.ints op cells x.outs)) x = some s' ∧
      (relation full op H).rel x.branch (cells.map (cellsDen w)) (x.outs.map (cellsDen w')) ∧
      (∀ i < s.ints, w i = w' i) ∧ s.ints ≤ s'.ints ∧ Known full H w' s'.facts s'.heap ∧
      (∃ V', Tracks V' (s'.store.map (cellsDen w')) ∧
        ∃ k' ≤ N, ReturnsIn (recorded full cx.p cx.md) H k' s'.pc V' vs) ∧
      ∀ v, s'.src.den w' v = s.src.den w v := by
  unfold State.invoke at e
  split at e
  · cases e
  next cells got =>
  split at e
  case isFalse => cases e
  next ok =>
  split at e
  · cases e
  next plain =>
  split at e
  case h_2 => cases e
  next es he =>
  cases e
  simp only [Bool.and_eq_true] at ok
  have code : recorded full cx.p cx.md s.pc = some (.invoke (relation full op) args
      (branchTargets s.pc brs)) := by
    have free : checkedSem op = none → op ≠ .inverse ∧ deferredAt cx.p cx.md s.pc = none := fun no =>
      ⟨by rintro rfl; exact (nomatch no), by simpa [unverified, no] using plain⟩
    unfold relation
    split
    · next q => subst q; exact recorded_append src (free rfl).2
    · next q =>
      split
      · next m => exact recorded_checked m src
      · next m => exact recorded_invoke src (free m).2 (free m).1 q
  have have_ := tr.get (get_map (cellsDen w) got)
  cases run with
  | ret a => rw [code] at a; cases a
  | call a => rw [code] at a; cases a
  | @invoke _ _ sem _ _ b vals outs t xs _ n a g pre rel br len rest =>
    rw [code] at a; cases a
    rw [have_] at g; cases g
    obtain ⟨x, mem, rfl, w', old, facts, stored, rfl⟩ := exits_sound he kn ok.2 pre rel
    have scope := ok.1
    simp only [State.within, Bool.and_eq_true] at scope
    have known : Known full H w' (novel s.facts x.facts ++ s.facts) (x.stored ++ s.heap) :=
      Known.append ⟨novel_sound facts, stored⟩ ⟨Holds.agree old scope.1.1.1 kn.1,
        fun h m => Stored.agree old (List.all_eq_true.mp scope.1.1.2 h m) (kn.2 h m)⟩
    have same : ∀ purse, s.after (branchTargets s.pc brs) args purse x =
        some (s.next args purse x (t, xs)) := fun _ => by
      simp only [State.after, br, Option.map_some]
    refine ⟨cells, x, _, w', List.mem_filterMap.mpr ⟨x, mem, same _⟩, same _, rel, old, Nat.le_add_right _ _,
      Known.append (hs := []) ⟨novel_sound fun f m =>
        (List.mem_append.mp m).elim (hintFacts_sound known.1 _ _ f)
          (sharpened_sound known.1 f),
        nofun⟩ known,
      ⟨_, ?_, n, by omega, rest⟩, fun v => (SCfg.den_congr old scope.2 v).symm⟩
    simp only [State.next]
    rw [map_set_all, map_drop, ← store_agree old scope.1.2]
    exact (tr.drop _).setAll

/-- What `State.after` does with the counter and the source. -/
theorem after_same {s s' : State} {targets : List (Nat × List Nat)} {args : List Nat}
    {purse : Option Purse} {x : Exit} (e : s.after targets args purse x = some s') :
    s'.purse = purse ∧ s'.src = s.src ∧ (targets[x.branch]?).map Prod.fst = some s'.pc := by
  unfold State.after at e
  obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨rfl, rfl, by rw [at_]; rfl⟩

/-- The counter after every library function but a withdrawal. -/
theorem step_owes {price least v : Nat} {most : Int} {op : Impl} {args outs : List Cells} {u u' : Purse} {b : Nat}
    {spent : Bool} (e : u.step price n op args outs = some u') (keeps : withdraws op = false)
    (old : ∀ i < n, w i = w' i)
    (rel : (relation full op H).rel b (args.map (cellsDen w)) (outs.map (cellsDen w')))
    (h : Owed price least most u.rise (u.value w) spent v) :
    Owed price least most u'.rise (u'.value w') spent v := by
  unfold Purse.step at e
  split at e
  · cases keeps
  · next k g r =>
    split at e
    case isFalse => cases e
    next same =>
    cases e
    change b = 0 ∧ ∃ x, _ = [[x]] ∧ _ = [[x + Felt.ofNat' k]] at rel
    obtain ⟨_, x, ins, out⟩ := rel
    simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins out
    have : (Purse.mk r (u.rise + k)).value w' = (u.value w + k) % PRIME := by
      simp only [Purse.value, out, ← ins, Term.same_sound same w]
      show ((Felt.ofInt (u.cell.eval w)).val + k % PRIME) % PRIME = _
      exact Nat.add_mod_mod _ _ _
    rw [this]; exact h.add k
  · cases e
  · cases e
  · split at e
    · next low =>
      cases e
      simpa only [Purse.value, Term.eval_congr old low] using h
    · cases e

/-- The counter after a withdrawal. -/
theorem step_draws {price : Nat} {op : Impl} {args outs : List Cells} {u u' : Purse} {b : Nat}
    (e : u.step price n op args outs = some u') (draws : withdraws op = true)
    (rel : (relation full op H).rel b (args.map (cellsDen w)) (outs.map (cellsDen w'))) :
    u'.rise = u.rise ∧ u'.value w' ≤ u.value w ∧ u.value w ≤ u'.value w' + price ∧
      (b ≠ 0 → u.value w < price) := by
  unfold Purse.step at e
  split at e
  · next k p g q r =>
    split at e
    case isFalse => cases e
    next ok =>
    cases e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    change ∃ (rc y z : Felt), _ = [[rc], [y]] ∧ _ = [[rc + 1], [z]] ∧
      ((b = 0 ∧ k ≤ y.val ∧ z.val = y.val - k) ∨ (b = 1 ∧ y.val < k ∧ z = y)) at rel
    obtain ⟨_, y, z, ins, out, how⟩ := rel
    simp only [List.map_cons, List.map_nil, cellsDen, words, List.cons.injEq, and_true] at ins out
    have before : u.value w = y.val := by rw [← ins.2, Purse.value, Term.same_sound ok.1 w]
    have after : Purse.value { u with cell := r } w' = z.val := by rw [← out.2]; rfl
    rw [before, after]
    refine ⟨rfl, ?_⟩
    rcases how with ⟨zero, _, c⟩ | ⟨_, _, rfl⟩
    · exact ⟨by omega, by omega, fun no => absurd zero no⟩
    · exact ⟨Nat.le_refl _, by omega, fun _ => by omega⟩
  · cases draws
  · cases e
  · cases e
  · next no _ _ _ => cases op <;> first | exact absurd rfl (no _) | cases draws

theorem invoke_covered {s : State} {op : Impl} {args : List Nat} {brs : List SBranch}
    {ss : List State} (src : sourceAt cx.p cx.md s.pc = some (op, args, brs))
    (keeps : withdraws op = false) (e : s.invoke cx op args brs = .ok ss) : s.Covered cx full H N ss := by
  intro w v least most kn ow V tr k le vs run
  obtain ⟨cells, x, s', w', mem, step, rel, old, more, kn', ⟨V', tr', run'⟩, den⟩ :=
    invoke_steps src e kn tr le run
  obtain ⟨purse, same, _⟩ := after_same step
  refine ⟨s', mem, w', v, old, more, kn', fun u' q => ?_, V', tr', run', fun r h => ?_⟩
  · rw [purse] at q
    obtain ⟨u, a, b⟩ := Option.bind_eq_some_iff.mp q
    rw [same]
    exact step_owes b keeps old rel (ow u a)
  · simpa only [den] using h

/-! ## Gas -/

/-- A source with a gas site has gas. -/
theorem site_spent {P : Cairo.Program} {c : SCfg} (h : c.atSite P = true) : spentFocus c.focus = false := by
  obtain ⟨f, stack, env⟩ := c
  cases f <;> first | rfl | cases h

/-- What `State.paid` shows, the state before it shows. `before` is the counter before the withdrawal. -/
theorem paid_shows {P : Cairo.Program} {next : Option Nat} {s : State} (h : Holds w s.facts) {v : Nat}
    {price least : Nat} {most : Int} (site : s.src.atSite P = true)
    (account : ∀ u, s.purse = some u → ∃ before, Owed price least most u.rise before false v ∧
      u.value w ≤ before ∧ before ≤ u.value w + price ∧ (some s.pc ≠ next → before < price)) :
    ∃ v', (s.paid P next).Owes price w v' least most ∧
      ∀ r, Shows v' (fun cut => ((s.paid P next).src.den w v').den P cut) r →
        Shows v (fun cut => (s.src.den w v).den P cut) r := by
  unfold State.paid
  rw [ite_eq_left site]
  split
  · split
    · next c q =>
      have step := fun cut => SCfg.step_sound (P := P) (cut := cut) h (hints := []) s.src v
      simp only [q, Move.Of] at step
      refine ⟨v + 1, fun u e => ?_, fun r => Shows.visit step⟩
      obtain ⟨u₀, kept, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨some_, _, on⟩ := kept_some kept
      obtain ⟨before, owes, down, up, _⟩ := account u₀ some_
      show Owed _ _ _ _ _ (spentFocus c.focus) _
      rw [on]; exact owes.visit down up
    · exact ⟨v, nofun, fun _ => id⟩
  · next no =>
    refine ⟨v, fun u e => ?_, fun r sh => ?_⟩
    · obtain ⟨before, owes, _, _, low⟩ := account u e
      exact owes.fail (low no) _
    · have out : ∀ cut, ((⟨.out, [], []⟩ : SCfg).den w v).den P cut = .halt .outOfGas v :=
        fun cut => out_den
      have : r = .halt .outOfGas v := by
        unfold Shows at sh
        split at sh
        · have := (out _).symm.trans sh.2; rw [← this]
        · obtain ⟨_, _, _, c⟩ := sh
          exact (c none nofun).symm.trans (out none)
      rw [this]
      exact Shows.fail (SCfg.atSite_fail site v)

theorem paid_same (P : Cairo.Program) (next : Option Nat) (s : State) :
    (s.paid P next).ints = s.ints ∧ (s.paid P next).facts = s.facts ∧
      (s.paid P next).heap = s.heap ∧ (s.paid P next).pc = s.pc ∧
      (s.paid P next).store = s.store := by
  unfold State.paid
  split
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The next states of a withdrawal. The paid path goes on after the gas site, with a counter that lost at
most `price`. On the other one the counter was below the amount. -/
theorem withdraw_covered {s : State} {op : Impl} {args : List Nat} {brs : List SBranch}
    {ss : List State} (src : sourceAt cx.p cx.md s.pc = some (op, args, brs))
    (draws : withdraws op = true) (site : s.src.atSite cx.P = true)
    (e : s.invoke cx op args brs = .ok ss) :
    s.Covered cx full H N (ss.map (·.paid cx.P (((branchTargets s.pc brs)[0]?).map Prod.fst))) := by
  intro w v least most kn ow V tr k le vs run
  obtain ⟨cells, x, s', w', mem, step, rel, old, more, kn', ⟨V', tr', run'⟩, den⟩ :=
    invoke_steps src e kn tr le run
  obtain ⟨purse, same, target⟩ := after_same step
  obtain ⟨v', owes, up⟩ := paid_shows (P := cx.P) (next := ((branchTargets s.pc brs)[0]?).map Prod.fst)
    (price := cx.price) (least := least) (most := most) (v := v) kn'.1 (by rw [same]; exact site)
    fun u' q => by
      rw [purse] at q
      obtain ⟨u, some_, q⟩ := Option.bind_eq_some_iff.mp q
      have owed := ow u some_
      rw [site_spent site] at owed
      obtain ⟨rise, down, up, low⟩ := step_draws q draws rel
      refine ⟨u.value w, by rw [rise]; exact owed, down, up, fun no => low fun zero => ?_⟩
      rw [zero] at target; exact absurd target.symm no
  obtain ⟨a, b, c, d, e⟩ := paid_same cx.P (((branchTargets s.pc brs)[0]?).map Prod.fst) s'
  exact ⟨_, List.mem_map_of_mem mem, w', v', old, by rw [a]; exact more, by rw [b, c]; exact kn', owes, V',
    by rw [e]; exact tr', by rw [d]; exact run', fun r sh => by simpa only [den] using up r sh⟩

/-! ## Calls -/

theorem shows_sound {fs : List Fact} (h : Holds w fs) {f : Fact} (ok : shows fs f = true) :
    f.holds w := by
  cases f with
  | nonneg t => exact atLeast_sound h ok
  | same t => exact vanishes_sound h ok
  | differ t => exact apart_sound h ok

theorem sameCells_sound {fs : List Fact} (h : Holds w fs) : ∀ {a b : Cells},
    sameCells fs a b = true → cellsDen w a = cellsDen w b
  | [], [], _ => rfl
  | [], _ :: _, e | _ :: _, [], e => by cases e
  | a :: as, b :: bs, e => by
    simp only [sameCells, Bool.and_eq_true] at e
    have x := ofInt_eq_iff.mpr (vanishes_sound h e.1)
    have y := sameCells_sound h e.2
    simp only [cellsDen, words, List.map_cons] at y ⊢
    rw [x, y]

theorem sameValues_sound {fs : List Fact} (h : Holds w fs) : ∀ {a b : List Cells},
    sameValues fs a b = true → a.map (cellsDen w) = b.map (cellsDen w)
  | [], [], _ => rfl
  | [], _ :: _, e | _ :: _, [], e => by cases e
  | a :: as, b :: bs, e => by
    simp only [sameValues, Bool.and_eq_true] at e
    rw [List.map_cons, List.map_cons, sameCells_sound h e.1, sameValues_sound h e.2]

/-- The meaning of an ending is not a failed withdrawal, and it shows itself. -/
theorem ending_shows (e : SEnd) (w : World) (v : Nat) (h : (e.den w v).visits = some v) :
    Shows v (fun _ => e.den w v) (e.den w v) := by
  obtain ⟨f, env⟩ := e
  cases f <;> first
    | exact ⟨v, rfl, Nat.le_refl _, fun _ _ => rfl⟩ | exact ⟨Nat.le_refl _, rfl⟩ | cases h

/-- After a call the source goes on from the ending of the callee. -/
theorem back_shows {P : Cairo.Program} {src : SCfg} {b : Start} {env : List SV} {v v' : Nat}
    {x : SEnd} {w₀ : World} (at_ : src.focus = b.focus)
    (h : Shows v (fun cut => ((startCfg (some (b, env))).den w₀ v).den P cut) (x.den w' v'))
    (same : SV.dens w src.env = SV.dens w₀ env) (keep : SFrame.dens w src.stack =
      SFrame.dens w' src.stack) (r : Cairo.Res Cairo.Opd)
    (rest : Shows v' (fun cut => ((resumeAt src x (some (b, env))).den w' v').den P cut) r) :
    Shows v (fun cut => (src.den w v).den P cut) r := by
  obtain ⟨g, stack, env'⟩ := src
  simp only at at_ same keep; subst at_
  have go : ∀ cut, ((⟨b.focus, stack, env'⟩ : SCfg).den w v).den P cut =
      resume P cut (SFrame.dens w stack) (((startCfg (some (b, env))).den w₀ v).den P cut) := by
    intro cut
    have free : b.focus.den w = b.focus.den w₀ := by cases b <;> rfl
    simp only [SCfg.den, startCfg, same, free]; rfl
  refine Shows.congr go (Shows.seq h ?_ ?_)
  · intro hl m e
    refine ⟨?_, fun cut => by rw [e]; exact resume_halt⟩
    obtain ⟨g, ev⟩ := x
    cases g <;> simp only [SEnd.den, reduceCtorEq] at e
    next d =>
      simp only [resumeAt, SEnd.den] at rest ⊢
      unfold Shows at rest
      split at rest
      · have := rest.2; simp only [SCfg.den, SFocus.den, stop_den] at this; cases this
      · obtain ⟨_, _, _, c⟩ := rest
        rw [← c none nofun]; exact stop_den
    next =>
      simp only [resumeAt, SEnd.den] at rest ⊢
      unfold Shows at rest
      split at rest
      · have := rest.2; simp only [SCfg.den, SFocus.den, out_den] at this; rw [← this]
      · obtain ⟨_, _, _, c⟩ := rest
        rw [← c none nofun]; exact out_den
  · intro m e no
    obtain ⟨g, ev⟩ := x
    cases g <;> simp only [SEnd.den, Cairo.Res.visits, Option.some.injEq, reduceCtorEq] at e <;>
      subst e
    case stop d => exact absurd rfl (no _)
    case out => exact absurd rfl (no _)
    all_goals
      rw [keep]; exact rest

/-- The counter at the start of a callee. -/
theorem call_owes {price v least : Nat} {most : Int} {w₀ : World} {c : Point} {s : State} {cells : List Cells}
    {g : Nat → Term} (ow : s.Owes price w v least most)
    (start : cells.map (cellsDen w) = c.params.map (cellsDen w₀)) (takes : c.takes s cells = true)
    (source : sameSource s.facts g s.src c.fn = true) :
    c.start.Owes price w₀ v least (most + ((s.purse.map (·.rise)).getD 0)) := by
  intro u₀ e
  obtain ⟨i, at_, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [Point.takes, at_, Bool.and_eq_true] at takes
  obtain ⟨mapped, takes⟩ := takes
  split at takes
  case h_2 => cases takes
  next u x some_ arg =>
  split at e
  case h_2 => cases e
  next y param =>
  cases e
  cases fn : c.fn with
  | none => rw [fn] at mapped; cases mapped
  | some z =>
    obtain ⟨b, env⟩ := z
    simp only [fn, sameSource, Bool.and_eq_true] at source
    have here := Start.here_sound source.1
    have on : ∀ b : Start, spentFocus b.focus = false := fun b => by cases b <;> rfl
    have owed := ow u some_
    rw [here, on] at owed
    have same := congrArg (fun l => l[i]?) start
    simp only [List.getElem?_map, arg, param, Option.map_some, cellsDen, words, List.map_cons, List.map_nil,
      Option.some.injEq, List.cons.injEq, and_true] at same
    have value : (Purse.mk y 0).value w₀ = u.value w := by
      simp only [Purse.value, ← same, Term.same_sound takes w]
    simp only [some_, Option.map_some, Option.getD_some, value, Point.start, fn, startCfg, on]
    exact owed.enter

/-- A helper leaves the counter alone. -/
theorem helper_owes {price v least : Nat} {most : Int} {c : Point} {s : State} {cells : List Cells}
    {values : List Term} {args xs : List Nat} {a : Alt} (ow : s.Owes price w v least most) (fn : c.fn = none)
    (takes : c.takes s cells = true) (keep : ∀ i < s.ints, w i = w' i) :
    (s.back c values args xs a).Owes price w' v least most := by
  intro u e
  have none_ : c.purse = none := by
    cases q : c.purse with
    | none => rfl
    | some i => simp [Point.takes, q, fn] at takes
  simp only [State.back, State.purseBack, none_, fn, Option.isSome_none] at e
  obtain ⟨u₀, some_, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  case isFalse => cases e
  next low =>
  cases e
  have := ow u some_
  simp only [State.back, resumeAt, fn]
  rwa [show u.value w' = u.value w by simp only [Purse.value, Term.eval_congr keep low]]

/-- An ending passed no fewer gas sites than the start. -/
theorem shows_later {v v' : Nat} {m : Run} {e : SEnd} (h : Shows v m (e.den w v'))
    (on : spentFocus e.focus = false) : v ≤ v' := by
  obtain ⟨f, env⟩ := e
  cases f <;> first
    | (obtain ⟨n, seen, le, _⟩ := h
       simp only [SEnd.den, Cairo.Res.visits, Option.some.injEq, reduceCtorEq] at seen <;> omega)
    | cases on

/-- A function of the source without a counter leaves the counter alone. -/
theorem still_owes {price v v' least : Nat} {most : Int} {w₁ : World} {m : Run} {c : Point} {s : State}
    {values : List Term} {args xs : List Nat} {a : Alt} {fn : Start × List SV} (ow : s.Owes price w v least most)
    (some_ : c.fn = some fn) (none_ : c.purse = none) (here : spentFocus s.src.focus = false)
    (keep : ∀ i < s.ints, w i = w' i) (sh : Shows v m (a.ending.den w₁ v')) :
    (s.back c values args xs a).Owes price w' v' least most := by
  intro u e
  simp only [State.back, State.purseBack, none_, some_, Option.isSome_some, Bool.true_and] at e
  split at e
  · cases e
  next on =>
  obtain ⟨u₀, paid, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  case isFalse => cases e
  next low =>
  cases e
  have on := Bool.eq_false_iff.mpr on
  have := (here ▸ ow u paid).later (shows_later sh on)
  have after : spentFocus (s.back c values args xs a).src.focus = false := by
    simp only [State.back, resumeAt, some_]
    rw [← spent_subst (c.names' s values) a.ending.focus] at on
    simp only [SEnd.subst]
    revert on
    cases a.ending.focus.subst (c.names' s values) <;> exact id
  rw [after, show u.value w' = u.value w by simp only [Purse.value, Term.eval_congr keep low]]
  exact this

/-- The counter after a function of the source. -/
theorem back_owes {price v least : Nat} {most : Int} {w₁ w₂ : World} {c : Point} {s : State}
    {values : List Term} {args xs : List Nat} {a : Alt} {fn : Start × List SV}
    (after : a.Owes price (a.outs.map (cellsDen w₁)) (a.ending.den w₁ v) v least
      (most + ((s.purse.map (·.rise)).getD 0)))
    (some_ : c.fn = some fn) (counts : c.purse.isSome = true)
    (seen : (fun i => (c.names' s values i).eval w₂) = w₁) :
    (s.back c values args xs a).Owes price w₂ v least most := by
  intro u e
  simp only [State.back, State.purseBack] at e
  split at e
  next none_ => rw [none_] at counts; cases counts
  · split at e
    case h_2 => cases e
    next u₀ i rise has pays =>
    split at e
    case h_2 => cases e
    next x out =>
    cases e
    have owed := after i rise pays
    simp only [has, Option.map_some, Option.getD_some, spent_den] at owed
    have value : (Purse.mk (x.subst (c.names' s values)) (u₀.rise + rise)).value w₂ =
        coin (a.outs.map (cellsDen w₁)) i := by
      simp only [Purse.value, Term.eval_subst, seen, coin, List.getElem?_map, out, Option.map_some, cellsDen,
        words, List.map_cons, List.map_nil]
    have on : spentFocus (s.back c values args xs a).src.focus = spentFocus a.ending.focus := by
      simp only [State.back, resumeAt, some_]
      rw [← spent_subst (c.names' s values) a.ending.focus]
      show spentFocus (SCfg.focus (match (a.ending.subst (c.names' s values)).focus with
        | .stop d => ⟨.stop d, [], []⟩ | .out => ⟨.out, [], []⟩
        | f => ⟨f, s.src.stack, (a.ending.subst (c.names' s values)).env⟩)) = _
      show _ = spentFocus (a.ending.subst (c.names' s values)).focus
      cases (a.ending.subst (c.names' s values)).focus <;> rfl
    rw [value, on]; exact owed.leave

/-- One world serves both sides of a call. It keeps the variables of the caller, and the new names of the
callee have the values from the world `w₁` at the return. -/
theorem names_seen {s : State} {c : Point} {vals : List Term} {w w₁ : World}
    (small : vals.all (Term.below s.ints) = true) (old : ∀ i < c.ints, (vals.getD i (.num 0)).eval w = w₁ i) :
    ∃ w₂ : World, (∀ i < s.ints, w i = w₂ i) ∧ (fun i => (c.names' s vals i).eval w₂) = w₁ := by
  let w₂ : World := fun i => if i < s.ints then w i else w₁ (c.ints + (i - s.ints))
  have keep : ∀ i < s.ints, w i = w₂ i := fun i h => by simp only [w₂, h, ite_true]
  refine ⟨w₂, keep, funext fun i => ?_⟩
  by_cases h : i < c.ints
  · rw [← old i h]
    simp only [Point.names', h, ite_true]
    refine (Term.eval_congr keep ?_).symm
    rw [List.getD_eq_getElem?_getD]
    cases q : vals[i]? with
    | none => rfl
    | some t => exact List.all_eq_true.mp small t (List.mem_of_getElem? q)
  · simp only [Point.names', h, ite_false, Term.eval, w₂]
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-- After a call the caller still has its knowledge, and it has the knowledge of the callee under new names. -/
theorem returned_known {s : State} {c : Point} {vals : List Term} {args xs : List Nat} {a : Alt} {w w₁ w₂ : World}
    (scope : s.within = true) (kn : Known full H w s.facts s.heap) (keep : ∀ i < s.ints, w i = w₂ i)
    (seen : (fun i => (c.names' s vals i).eval w₂) = w₁) (known : Known full H w₁ a.facts a.heap) :
    Known full H w₂ (s.back c vals args xs a).facts (s.back c vals args xs a).heap := by
  simp only [State.within, Bool.and_eq_true] at scope
  suffices all : Known full H w₂ (novel s.facts (a.facts.map (Fact.subst (c.names' s vals))) ++ s.facts)
      (s.back c vals args xs a).heap from
    ⟨fun f m => (List.mem_append.mp m).elim (novel_sound (callFacts_sound all.1 _ _) f) (all.1 f), all.2⟩
  refine Known.append ⟨fun f m => ?_, fun h m => ?_⟩
    ⟨Holds.agree keep scope.1.1.1 kn.1, fun h m => Stored.agree keep (List.all_eq_true.mp scope.1.1.2 h m) (kn.2 h m)⟩
  · obtain ⟨f, m', rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    rw [Fact.holds_subst, seen]; exact known.1 f m'
  · obtain ⟨h, m', rfl⟩ := List.mem_map.mp m
    intro fl i t at_
    rw [List.getElem?_map, Option.map_eq_some_iff] at at_
    obtain ⟨t, at_, rfl⟩ := at_
    rw [Term.eval_subst, Term.eval_subst, seen]
    exact known.2 h m' fl i t at_

theorem call_covered {gs : Guess} {T : List Point} {s : State} {f : SFunc} {args xs : List Nat}
    {g : Option Role} {ss : List State} (none : sourceAt cx.p cx.md s.pc = none)
    (call : directCallAt cx.p cx.md s.pc = some (f, args, xs))
    (table : ∀ c ∈ T, ∀ m < N, (c.goal cx.P cx.price full H).Upto (recorded full cx.p cx.md) H m)
    (e : s.call gs cx T f args xs g = .ok ss) : s.Covered cx full H N ss := by
  intro w v least most kn ow V tr k le vs run
  unfold State.call at e
  split at e
  · cases e
  next cells got =>
  dsimp only at e
  split at e
  case isFalse => cases e
  next scope =>
  split at e
  case h_2 => cases e
  next c found =>
  cases e
  have mem := List.mem_of_find?_eq_some found
  have ok := List.find?_some found
  generalize gs.instantiate c s cells = vals at ok ⊢
  simp only [Point.applies, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨_, ⟨⟨⟨⟨⟨pc, names⟩, small⟩, params⟩, facts⟩, source⟩, takes⟩ := ok
  have code := recorded_call (full := full) none call
  have have_ := tr.get (get_map (cellsDen w) got)
  cases run with
  | ret a => rw [code] at a; cases a
  | invoke a => rw [code] at a; cases a
  | @call _ _ entry ps _ _ cs rets _ n k a g' inner len rest =>
    rw [code] at a; cases a
    rw [have_] at g'; cases g'
    let w₀ : World := fun i => (vals.getD i (.num 0)).eval w
    have start : cells.map (cellsDen w) = c.params.map (cellsDen w₀) := by
      rw [sameValues_sound kn.1 params, List.map_map]
      exact List.map_congr_left fun x _ => words_subst x
    have inv : Known full H w₀ c.facts [] := ⟨fun f m =>
      Fact.holds_subst.mp (shows_sound kn.1 (List.all_eq_true.mp facts f m)), nofun⟩
    -- The counter of the callee starts with what the caller has.
    let base := most + ((s.purse.map (·.rise)).getD 0)
    have owes : c.start.Owes cx.price w₀ v least base := call_owes ow start takes source
    obtain ⟨r, ⟨a, am, w₁, v', old, known, rfl, rfl, after⟩, sh⟩ :=
      table c mem n (by omega) (w₀, v, least, base) ⟨inv, owes⟩ _ (fun _ _ q => q) n (Nat.le_refl _) rets (by
        show ReturnsIn _ _ _ c.pc ((Refine.Env.ofList c.names c.params).map _) _
        rw [Refine.Env.ofList, map_set_all, ← start, pc, names]; exact inner)
    obtain ⟨w₂, keep, seen⟩ := names_seen small old
    refine ⟨_, List.mem_map_of_mem am, w₂, ?_⟩
    have facts' := returned_known (args := args) (xs := xs) scope kn keep seen known
    simp only [State.within, Bool.and_eq_true] at scope
    have track : Tracks ((V.drop args).setAll xs (a.outs.map (cellsDen w₁)))
        ((s.back c vals args xs a).store.map (cellsDen w₂)) := by
      simp only [State.back]
      rw [map_set_all, map_drop, ← store_agree keep scope.1.2, List.map_map]
      have : a.outs.map (cellsDen w₂ ∘ fun x => x.map (Term.subst (c.names' s vals))) =
          a.outs.map (cellsDen w₁) :=
        List.map_congr_left fun x _ => by
          simp only [Function.comp, cellsDen, words_subst, seen]
      rw [this]
      exact (tr.drop _).setAll
    have on : ∃ k' ≤ N, ReturnsIn (recorded full cx.p cx.md) H k'
        (s.back c vals args xs a).pc ((V.drop args).setAll xs (a.outs.map (cellsDen w₁))) vs :=
      ⟨k, by omega, rest⟩
    cases fn : c.fn with
    | none =>
      refine ⟨v, keep, Nat.le_add_right _ _, facts', helper_owes ow fn takes keep, _, track, on,
        fun r h => ?_⟩
      simp only [State.back, resumeAt, fn] at h
      simpa only [SCfg.den_congr keep scope.2] using h
    | some x =>
      obtain ⟨g₀, env⟩ := x
      simp only [fn, sameSource, Bool.and_eq_true] at source
      obtain ⟨at_, same⟩ := source
      have pays : (s.back c vals args xs a).Owes cx.price w₂ v' least most := by
        cases q : c.purse with
        | none =>
          refine still_owes ow fn q ?_ keep sh
          rw [Start.here_sound at_]; cases g₀ <;> rfl
        | some _ => exact back_owes after fn (q ▸ rfl) seen
      refine ⟨v', keep, Nat.le_add_right _ _, facts', pays, _, track, on, fun r h => ?_⟩
      simp only [State.back, resumeAt, fn] at h
      have sc := scope.2
      simp only [SCfg.within, Bool.and_eq_true] at sc
      refine back_shows (x := a.ending.subst (c.names' s vals)) (w' := w₂) (w₀ := w₀) (env := env)
        (Start.here_sound at_) ?_ ?_ ?_ r h
      · rw [SEnd.den_subst, seen]
        simpa only [Point.goal, State.goal, Point.start, fn] using sh
      · rw [SV.agrees_sound kn.1 same, SV.dens_substs]
      · exact List.map_congr_left fun f m =>
          SFrame.den_congr keep (List.all_eq_true.mp sc.1.2 f m)

/-! ## The whole exploration -/

/-- The end of the source has gas if the source has. -/
theorem ending_spent {c : SCfg} {e : SEnd} (h : c.ending? = some e) :
    spentFocus e.focus = spentFocus c.focus := by
  obtain ⟨f, stack, env⟩ := c
  unfold SCfg.ending? at h
  split at h <;> first | (cases h; done) | (cases h; simp_all [spentFocus])

theorem results_den {s : State} (h : Holds w s.facts) (outs : List Cells) :
    (s.results outs).map (cellsDen w) = outs.map (cellsDen w) := by
  simp only [State.results, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, cellsDen, words, List.map_map]
  exact List.map_congr_left fun t _ => by
    simp only [Function.comp, expand_eval (remainders_sound h (among s.hints outs.flatten)) t]

theorem gatherAll_ok {f : State → Except Stop (List Alt)} : ∀ {ss : List State} {as : List Alt},
    gatherAll f ss = .ok as → ∀ s ∈ ss, refuted s.facts = true ∨
      ∃ bs, f s = .ok bs ∧ ∀ a ∈ bs, a ∈ as
  | [], _, _, _, m => by cases m
  | t :: ts, as, e, s, m => by
    simp only [gatherAll] at e
    split at e
    · next no =>
      rcases List.mem_cons.mp m with rfl | m
      · exact .inl no
      · exact gatherAll_ok e s m
    · split at e
      · cases e
      · next bs hb =>
        split at e
        · cases e
        · next cs hc =>
          cases e
          rcases List.mem_cons.mp m with rfl | m
          · exact .inr ⟨bs, hb, fun a h => List.mem_append_left _ h⟩
          · refine (gatherAll_ok hc s m).imp_right fun ⟨ds, a, b⟩ => ⟨ds, a, fun x h => ?_⟩
            exact List.mem_append_right _ (b x h)

theorem gather_ok {f : State → Except Stop (List Alt)} {ss : List State} {as : List Alt}
    (e : gather f ss = .ok as) (s : State) (m : s ∈ ss) :
    refuted s.facts = true ∨ ∃ bs, f s = .ok bs ∧ ∀ a ∈ bs, a ∈ as := by
  unfold gather at e; split at e
  · cases List.mem_singleton.mp m; exact .inr ⟨_, e, fun _ h => h⟩
  · exact gatherAll_ok e s m

/-- One step and then the claims of the next states. -/
theorem Covered.goal {s : State} {ss : List State} {as : List Alt} (h : s.Covered cx full H N ss)
    (next : ∀ s' ∈ ss, refuted s'.facts = true ∨ ∃ bs,
      (s'.goal cx.P cx.price full H bs).Upto (recorded full cx.p cx.md) H N ∧ ∀ a ∈ bs, a ∈ as) :
    (s.goal cx.P cx.price full H as).Upto (recorded full cx.p cx.md) H N := by
  intro ⟨w, v, least, most⟩ ⟨kn, ow⟩ V tr k le vs run
  obtain ⟨s', m, w', v', old, more, kn', ow', V', tr', ⟨k', le', run'⟩, back⟩ :=
    h w v least most kn ow V tr k le vs run
  rcases next s' m with no | ⟨bs, claim, sub⟩
  · exact absurd kn'.1 (refuted_sound no)
  · obtain ⟨r, ⟨a, am, w₂, u, old', rest⟩, sh⟩ := claim (w', v', least, most) ⟨kn', ow'⟩ V' tr' k' le' vs run'
    exact ⟨r, ⟨a, sub a am, w₂, u, fun i lt => (old i lt).trans (old' i (by omega)), rest⟩,
      back r sh⟩

/-- **An exploration lists every ending**, for runs of at most `N` statements, when the table is
right for shorter runs. -/
theorem explore_sound {gs : Guess} {T : List Point}
    (table : ∀ c ∈ T, ∀ m < N, (c.goal cx.P cx.price full H).Upto (recorded full cx.p cx.md) H m) :
    ∀ {n : Nat} {s : State} {as : List Alt}, explore gs cx T n s = .ok as →
      (s.goal cx.P cx.price full H as).Upto (recorded full cx.p cx.md) H N
  | 0, _, _, e => by cases e
  | n + 1, s, as, e => by
    have go : ∀ {r : Except Stop (List State)}, (∀ ss, r = .ok ss → s.Covered cx full H N ss) →
        (match r with
          | .ok ss => gather (explore gs cx T n) ss
          | .error e => .error e) = .ok as →
        (s.goal cx.P cx.price full H as).Upto (recorded full cx.p cx.md) H N := by
      intro r h e
      split at e
      · next ss =>
        exact Covered.goal (h ss rfl) fun s' m => (gather_ok e s' m).imp_right fun ⟨bs, q, sub⟩ =>
          ⟨bs, explore_sound table q, sub⟩
      · cases e
    unfold explore at e
    dsimp only at e
    split at e
    · cases e
    · next args at_ =>
      split at e
      · exact go (fun _ => source_covered) e
      · next x done =>
        split at e
        case h_2 => cases e
        next outs got =>
        cases e
        intro ⟨w, v, least, most⟩ ⟨kn, ow⟩ V tr k le vs run
        have code := recorded_ret (full := full) (md := cx.md) at_
        cases run with
        | invoke a => cases code.symm.trans a
        | call a => cases code.symm.trans a
        | ret a b =>
          cases code.symm.trans a
          rw [tr.get (get_map (cellsDen w) got)] at b; cases b
          have fin := fun cut => SCfg.ending_sound (P := cx.P) (cut := cut) done w v
          refine ⟨x.den w v, ⟨_, .head _, w, v, fun _ _ => rfl, kn,
              (results_den kn.1 _).symm, rfl, fun i rise e => ?_⟩,
            Shows.congr (fun cut => (fin cut).1) (ending_shows x w v (fin none).2)⟩
          obtain ⟨u, some_, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨j, found, e⟩ := Option.map_eq_some_iff.mp e
          cases e
          have owed := ow u some_
          rw [spent_den, ending_spent done, show coin _ i = _ from u.find_coin found w]
          exact owed.weaken (Int.le_max_right _ _)
    · split at e
      · next src =>
        split at e
        · split at e
          · exact go (fun _ => source_covered) e
          · cases e
        · split at e
          · next op args brs no draws =>
            have site : s.src.atSite cx.P = true := by simpa [draws] using no
            refine go (fun ss h => ?_) e
            cases q : s.invoke cx op args brs with
            | error _ => rw [q] at h; cases h
            | ok ts => rw [q] at h; cases h; exact withdraw_covered src draws site q
          · next keeps =>
            exact go (fun _ => invoke_covered src (by simpa using keeps)) e
      · next none =>
        split at e
        · cases e
        · next call =>
          split at e
          · exact go (fun _ => call_covered none call table) e
          · split at e
            · exact go (fun _ => call_covered none call table) e
            · split at e
              · exact go (fun _ => source_covered) e
              · cases e

end HairyCairoChecker.V1.SourceSierra
