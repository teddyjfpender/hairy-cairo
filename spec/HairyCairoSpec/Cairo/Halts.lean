import HairyCairoSpec.Cairo.Check
import HairyCairoSpec.Cairo.Meaning

/-!
# When a run ends

`Source.Defined` allows a run that diverges, so a claim that a program gives a result needs a
second theorem. There are two. Without a gas counter a run ends if the program has no loop and no
call cycle (`Behaves.ends`). With a gas counter that fails at some point, every run of a checked
program ends, whatever its loops do (`Behaves.ends_metered`). Both follow from one induction: on
the gas sites still allowed, then on the round in which a function was settled, and then on the
expression. See docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

variable {α β : Type} {P : Program} {cut : Option Nat} {v : Nat}

/-! ## Computations that end -/

/-- The gas counter has not failed yet. -/
def Within (cut : Option Nat) (n : Nat) : Prop := ∀ k, cut = some k → n ≤ k

/-- From every state with at least `v` gas sites passed, the computation ends. Gas sites are only
added. -/
def Ends (cut : Option Nat) (v : Nat) (m : M α) : Prop :=
  ∀ s, v ≤ s.visits → Within cut s.visits → match m s with
    | .timeout => False
    | .stuck | .halt .. => True
    | .jump _ t | .ok _ t => s.visits ≤ t.visits ∧ Within cut t.visits

namespace Ends

theorem seq {m : M α} {k : Flow α → M β} (hm : Ends cut v m) (hk : ∀ x, Ends cut v (k x)) :
    Ends cut v (M.seq m k) := by
  intro s le w
  have x := hm s le w
  have next : ∀ (f : Flow α) (t : St), s.visits ≤ t.visits ∧ Within cut t.visits →
      match k f t with
        | .timeout => False
        | .stuck | .halt .. => True
        | .jump _ u | .ok _ u => s.visits ≤ u.visits ∧ Within cut u.visits := by
    intro f t h
    have y := hk f t (Nat.le_trans le h.1) h.2
    cases r : k f t <;> rw [r] at y
    case ok => exact ⟨Nat.le_trans h.1 y.1, y.2⟩
    case jump => exact ⟨Nat.le_trans h.1 y.1, y.2⟩
    all_goals exact y
  simp only [M.seq]
  cases r : m s with
  | ok a t => rw [r] at x; exact next (.val a) t x
  | jump j t => rw [r] at x; exact next (.jump j) t x
  | _ => rw [r] at x; exact x

theorem quiet {m : M α} (q : Quiet m) : Ends cut v m := by
  intro s _ w
  have x := q s
  cases r : m s <;> rw [r] at x
  case ok => exact ⟨Nat.le_of_eq x.symm, x.symm ▸ w⟩
  case jump => exact ⟨Nat.le_of_eq x.symm, x.symm ▸ w⟩
  all_goals trivial

theorem bind {m : M α} {k : α → M β} (hm : Ends cut v m) (hk : ∀ a, Ends cut v (k a)) :
    Ends cut v (m >>= k) := hm.seq fun
  | .val a => hk a
  | .jump _ => quiet (.jump _)

theorem after {m : M α} {k : α → M β} (hm : Quiet m) (hk : ∀ a, Ends cut v (k a)) :
    Ends cut v (m >>= k) := (quiet hm).bind hk

theorem andThen {m : M α} {k : α → M β} (hm : Ends cut v m) (hk : ∀ a, Quiet (k a)) :
    Ends cut v (m >>= k) := hm.bind fun a => quiet (hk a)

theorem value {m : M Opd} (hm : Ends cut v m) : Ends cut v (value m) :=
  hm.andThen fun _ => .force _

/-- More passed sites are a special case. -/
theorem succ {m : M α} (h : Ends cut v m) : Ends cut (v + 1) m :=
  fun s le => h s (Nat.le_of_succ_le le)

/-- After a gas site, one more site has been passed. -/
theorem visit_bind {k : Unit → M β} (hk : ∀ u, Ends cut (v + 1) (k u)) :
    Ends cut v (visit cut >>= k) := by
  intro s le w
  by_cases stop : cut = some s.visits
  · simp [Bind.bind, M.seq, visit, stop]
  · have w' : Within cut (s.visits + 1) := fun k e =>
      Nat.lt_of_le_of_ne (w k e) fun same => stop (same ▸ e)
    have x := hk () { s with visits := s.visits + 1 } (Nat.succ_le_succ le) w'
    simp only [Bind.bind, M.seq, visit, stop, ite_false]
    cases r : k () { s with visits := s.visits + 1 } <;> rw [r] at x
    case ok => exact ⟨Nat.le_of_succ_le x.1, x.2⟩
    case jump => exact ⟨Nat.le_of_succ_le x.1, x.2⟩
    all_goals exact x

/-- No state is left once more sites have been passed than the counter allows. -/
theorem spent {k : Nat} {m : M α} (cut_eq : cut = some k) : Ends cut (k + 1) m :=
  fun _ le w => absurd (w k cut_eq) (Nat.not_le.mpr le)

theorem lifted {o : Option α} {k : α → M β} (h : ∀ a, o = some a → Ends cut v (k a)) :
    Ends cut v (lift o >>= k) := by
  cases o with
  | none => exact fun _ _ _ => trivial
  | some a => exact h a rfl

theorem inScope {w : Val} {m : M Opd} (hm : Ends cut v m) : Ends cut v (inScope w m) :=
  after .getEnv fun _ => after (.setEnv _) fun _ => hm.seq fun x => quiet (.leaveScope _ x)

theorem values {ev : Expr → M Opd} : ∀ {es : List Expr}, (∀ e ∈ es, Ends cut v (ev e)) →
    Ends cut v (values ev es)
  | [], _ => quiet (.pure _)
  | e :: es, h => (h e (by simp)).value.bind fun _ =>
      (values (es := es) fun x m => h x (by simp [m])).andThen fun _ => .pure _

theorem operands {ev : Expr → M Opd} : ∀ {es : List Expr}, (∀ e ∈ es, Ends cut v (ev e)) →
    Ends cut v (operands ev es)
  | [], _ => quiet (.pure _)
  | e :: es, h => (h e (by simp)).bind fun _ =>
      (operands (es := es) fun x m => h x (by simp [m])).andThen fun _ => .pure _

theorem fieldValues {ev : Expr → M Opd} : ∀ {fs : List (Nat × Expr)},
    (∀ f ∈ fs, Ends cut v (ev f.2)) → Ends cut v (fieldValues ev fs)
  | [], _ => quiet (.pure _)
  | (k, e) :: fs, h => (h (k, e) (by simp)).value.bind fun _ =>
      (fieldValues (fs := fs) fun x m => h x (by simp [m])).andThen fun _ => .pure _

/-- A call ends if its arguments end and its body ends. The body may count the gas site of the
function. -/
theorem call {ev : Expr → M Opd} {f : Nat} {as : List Expr} {rs : List Place}
    (ha : ∀ e ∈ as, Ends cut v (ev e)) (body : ∀ d, P[f]? = some d →
      if d.site then Ends cut (v + 1) (ev d.body) else Ends cut v (ev d.body)) :
    Ends cut v (step P (visit cut) ev (.call f as rs)) := by
  refine .lifted fun d found => (values ha).bind fun vs => after .getEnv fun caller =>
    after (.lift _) fun ws => after (.require _) fun _ => ?_
  have rest : ∀ {u}, Ends cut u (ev d.body) → Ends cut u (do
      setEnv (vs ++ ws)
      let out ← M.seq (Cairo.value (ev d.body)) returned
      leaveCall d caller rs out) := fun h => after (.setEnv _) fun _ =>
    (h.value.seq fun x => quiet (.returned x)).andThen fun out => .leaveCall d caller rs out
  have h := body d found
  cases site : d.site with
  | true => simp only [site, ite_true] at h; exact visit_bind fun _ => rest h
  | false =>
    simp only [site, Bool.false_eq_true, ite_false] at h
    exact after (.pure _) fun _ => rest h

end Ends

/-! ## The induction -/

/-- What the induction knows about the gas sites after `v`: with a gas counter, all settled
expressions end from there on. -/
def Later (P : Program) (m : Mode) (cut : Option Nat) (v : Nat) : Prop := m = .metered →
  ∀ n e, Expr.settles m (P.free m (P.settled m n)) e = true → Ends cut v (den P cut e)

/-- What is known about the loops, functions and later gas sites when `v` sites have passed. -/
structure Known (P : Program) (m : Mode) (cut : Option Nat) (v : Nat) (done : Nat → Bool) :
    Prop where
  /-- With a gas counter, everything ends after one more gas site. -/
  later : m = .metered → ∀ e, Expr.settles m done e = true → Ends cut (v + 1) (den P cut e)
  /-- The body of a function in `done` ends. It may count the gas site of the function. -/
  calls : ∀ f d, done f = true → P[f]? = some d →
    if d.site then Ends cut (v + 1) (den P cut d.body) else Ends cut v (den P cut d.body)

variable {m : Mode} {done : Nat → Bool}

mutual
/-- A settled expression ends. This is the only case analysis of the proof. -/
theorem den_ends (K : Known P m cut v done) : ∀ e, Expr.settles m done e = true →
    Ends cut v (den P cut e)
  | .lit _, _ | .place _, _ => by rw [den_unfold]; exact .quiet (.pure _)
  | .cont, _ => by rw [den_unfold]; exact .quiet (.jump _)
  | .tuple es, h => by
    rw [den_unfold]
    exact (Ends.operands (den_ends_all K es (by simpa [Expr.settles] using h))).andThen
      fun _ => .pure _
  | .struct fs, h => by
    rw [den_unfold]
    exact (Ends.fieldValues (den_ends_fields K fs (by simpa [Expr.settles] using h))).andThen
      fun _ => (Quiet.lift _).bind fun _ => .pure _
  | .prim _ es, h => by
    rw [den_unfold]
    exact (Ends.values (den_ends_all K es (by simpa [Expr.settles] using h))).andThen
      fun _ => (Quiet.reply _).bind fun _ => .pure _
  | .call f as _, h => by
    simp only [Expr.settles, Bool.and_eq_true] at h
    rw [den_unfold]
    exact .call (den_ends_all K as h.2) fun d found => K.calls f d h.1 found
  | .mat _ e arms, h => by
    simp only [Expr.settles, Bool.and_eq_true] at h
    rw [den_unfold]
    refine (den_ends K e h.1).value.bind fun
      | .enm k w => ?_
      | .felt _ | .int _ _ | .tup _ | .arr _ => .quiet .stuck
    exact .lifted fun a found =>
      (den_ends_all K arms h.2 a (List.mem_of_getElem? found)).inScope.value.andThen fun _ => .pure _
  | .letE _ e b, h => by
    simp only [Expr.settles, Bool.and_eq_true] at h
    rw [den_unfold]
    exact (den_ends K e h.1).value.bind fun _ => (den_ends K b h.2).inScope
  | .seq _ a b, h => by
    simp only [Expr.settles, Bool.and_eq_true] at h
    rw [den_unfold]
    exact (den_ends K a h.1).bind fun _ => den_ends K b h.2
  | .assign _ e, h => by
    rw [den_unfold]
    exact (den_ends K e (by simpa [Expr.settles] using h)).value.andThen
      fun _ => (Quiet.writePlace _ _).bind fun _ => .pure _
  | .loop t b, h => by
    have whole := h
    simp only [Expr.settles, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [den_unfold]
    exact .visit_bind fun _ => (K.later h.1 b h.2).seq fun
      | .val _ | .jump .cont => K.later h.1 _ whole
      | .jump (.brk _) => .quiet (.pure _)
      | .jump (.ret _) => .quiet (.jump _)
  | .brk e, h | .ret e, h => by
    rw [den_unfold]
    exact (den_ends K e (by simpa [Expr.settles] using h)).value.andThen fun _ => .jump _
/-- `den_ends` for each member. -/
theorem den_ends_all (K : Known P m cut v done) : ∀ es, Expr.settlesAll m done es = true →
    ∀ e ∈ es, Ends cut v (den P cut e)
  | [], _, _, x => nomatch x
  | a :: es, h, e, x => by
    simp only [Expr.settlesAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp x with x | x
    · exact x ▸ den_ends K a h.1
    · exact den_ends_all K es h.2 e x
/-- `den_ends` for each field. -/
theorem den_ends_fields (K : Known P m cut v done) : ∀ fs, Expr.settlesFields m done fs = true →
    ∀ f ∈ fs, Ends cut v (den P cut f.2)
  | [], _, _, x => nomatch x
  | (k, a) :: fs, h, f, x => by
    simp only [Expr.settlesFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp x with x | x
    · exact x ▸ den_ends K a h.1
    · exact den_ends_fields K fs h.2 f x
end

/-- All settled expressions end, once this is known for the runs with one more gas site. -/
theorem settled_ends {m : Mode} (halts : P.halts m = true) (later : Later P m cut (v + 1)) :
    ∀ n e, Expr.settles m (P.free m (P.settled m n)) e = true → Ends cut v (den P cut e) := by
  -- A function in the list of some round has a body that was settled in the round before.
  have body : ∀ n f d, (P.settled m n).contains f = true → P[f]? = some d →
      ∃ k < n, Expr.settles m (P.free m (P.settled m k)) d.body = true := by
    intro n f d known found
    cases n with
    | zero => simp [Program.settled] at known
    | succ k =>
      simp only [Program.settled, List.contains_eq_mem, List.mem_filter, decide_eq_true_eq,
        found] at known
      exact ⟨k, Nat.lt_succ_self k, known.2⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine den_ends ⟨fun gas => later gas n, fun f d free found => ?_⟩
    simp only [Program.free, found, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at free
    rcases free with known | ⟨gas, site⟩
    · obtain ⟨k, low, x⟩ := body n f d known found
      have h := ih k low _ x
      split
      · exact h.succ
      · exact h
    · have all := List.all_eq_true.mp halts f
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
      obtain ⟨k, _, x⟩ := body _ f d all found
      simpa [site] using later gas k _ x

/-- With a gas counter that fails after `k` sites, all settled expressions end. -/
theorem later_all {m : Mode} (halts : P.halts m = true) {k : Nat} (cut_eq : cut = some k) :
    ∀ d v, v + d = k + 1 → Later P m cut v
  | 0, _, e => fun _ _ _ _ => by
      obtain rfl := Nat.add_zero _ ▸ e
      exact .spent cut_eq
  | d + 1, _, e => fun _ => settled_ends halts (later_all halts cut_eq d _ (by omega))

/-! ## Runs -/

/-- A run ends if the program halts in the mode, and in metered mode the counter must fail at
some point. -/
theorem exec_ends {m : Mode} (halts : P.halts m = true) (gas : m = .metered → cut.isSome = true)
    (i : Invocation) : ∃ n, exec P cut n i ≠ .timeout := by
  have start : Later P m cut 1 := by
    intro metered
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.mp (gas metered)
    exact later_all halts e k 1 (by omega) metered
  have call : Ends cut 0 (den P cut
      (.call i.entry (i.args.map .lit) (Place.slots 0 i.refs.length))) := by
    rw [den_unfold]
    refine .call (fun e x => ?_) fun d found => ?_
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp x
      rw [den_unfold]; exact .quiet (.pure _)
    · have all := List.all_eq_true.mp halts i.entry
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
      have h : Ends cut 0 (den P cut d.body) := by
        cases len : P.length with
        | zero => simp [len, Program.settled] at all
        | succ n =>
          simp only [len, Program.settled, List.contains_eq_mem, List.mem_filter,
            decide_eq_true_eq, found] at all
          exact settled_ends halts start n _ all.2
      split
      · exact h.succ
      · exact h
  obtain ⟨N, limit⟩ := den_limit P cut
    (.call i.entry (i.args.map .lit) (Place.slots 0 i.refs.length)) ⟨i.refs, 0⟩
  refine ⟨N, fun t => ?_⟩
  have x := call ⟨i.refs, 0⟩ (Nat.zero_le _) fun k _ => Nat.zero_le k
  rw [← limit N (Nat.le_refl N)] at x
  simp only [exec] at t
  rw [t] at x
  exact x

theorem Behaves.not_diverged {τ : Tariff} {i : Invocation} {r : Ending} {n : Nat}
    (b : Behaves P τ i (some r)) (h : exec P (τ.cut i) n i ≠ .timeout) : r ≠ .diverged := by
  rintro rfl
  cases b with
  | diverged _ never => exact h (never n)
  | done m _ _ e => exact Res.ending?_ne_diverged e

/-- **Termination without gas.** A program without loops and call cycles never diverges, under
any tariff. -/
theorem Behaves.ends {τ : Tariff} {i : Invocation} {r : Ending} (b : Behaves P τ i (some r))
    (halts : P.halts .unmetered = true) : r ≠ .diverged := by
  obtain ⟨n, h⟩ := exec_ends (cut := τ.cut i) halts nofun i
  exact b.not_diverged h

/-- A tariff with a finite number of gas sites for each invocation. Every withdrawal costs gas and
budgets are finite, so an artifact has such a tariff. -/
def Tariff.Finite (τ : Tariff) : Prop := ∀ i, (τ.cut i).isSome = true

/-- **Termination with gas.** A checked program never diverges under a finite tariff. -/
theorem Behaves.ends_metered {τ : Tariff} {i : Invocation} {r : Ending}
    (b : Behaves P τ i (some r)) (check : P.check = true) (finite : τ.Finite) :
    r ≠ .diverged := by
  simp only [Program.check, Bool.and_eq_true] at check
  obtain ⟨n, h⟩ := exec_ends check.2 (fun _ => finite i) i
  exact b.not_diverged h

end HairyCairoSpec.Cairo
