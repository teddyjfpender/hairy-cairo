import HairyCairoSpec.EndToEnd.Observation

/-!
# When a metered program is an improvement of another

`Preserves` compares gas exactly, so a cheaper program can never satisfy it. This file states the
relation for optimized metered programs: the same requests, replies, ending and data with at least
as much gas at every point where gas can be seen, until the old run lacks gas. What may happen
after that point is bounded by a second clause, which compares the two programs with every gas
test left open.

A run may be unfinished. Without unfinished runs the relation would be false for good rewrites:
where the old program fails a withdrawal that the new one can pay, the old run need not finish at
all. See docs/spec/25-improvement.md.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.Source HairyCairoSpec.EndToEnd

/-! ## Runs -/

/-- What one step of a metered run shows. A failed withdrawal is a ghost event: no caller sees it,
and it makes the escape clause of `Upto` auditable. -/
inductive Mark where
  /-- One exchange with the host. -/
  | ask (request : Request) (reply : Reply)
  /-- A `withdraw_gas` that found too little gas. -/
  | short
deriving DecidableEq, Repr

/-- A finished run. -/
abbrev Shown := List Mark × Outcome

/-- A run that may be unfinished. `none` says only that the marks so far were shown. -/
abbrev Seen := List Mark × Option Outcome

/-- Same request with at least as much gas. -/
structure Request.Le (q q' : Request) : Prop where
  /-- Same system call. -/
  selector : q.selector = q'.selector
  /-- Same data. -/
  args : q.args = q'.args
  /-- The new program hands over at least as much. -/
  gas : q.gas ≤ q'.gas

/-- Same reply with at least as much gas. -/
structure Reply.Le (r r' : Reply) : Prop where
  /-- Same answer and data. -/
  answer : r.answer = r'.answer
  /-- The new program gets back at least as much. -/
  gas : r.gas ≤ r'.gas

/-- Same ending with at least as much gas. -/
structure Outcome.Le (o o' : Outcome) : Prop where
  /-- Return and panic stay distinct and carry the same data. -/
  ending : o.ending = o'.ending
  /-- The new program leaves at least as much. -/
  gas : o.gas ≤ o'.gas

theorem Request.Le.refl (q : Request) : Request.Le q q := ⟨rfl, rfl, Nat.le_refl _⟩
theorem Reply.Le.refl (r : Reply) : Reply.Le r r := ⟨rfl, Nat.le_refl _⟩
theorem Outcome.Le.refl (o : Outcome) : Outcome.Le o o := ⟨rfl, Nat.le_refl _⟩

theorem Request.Le.trans {a b c : Request} (h : Request.Le a b) (g : Request.Le b c) :
    Request.Le a c := ⟨h.1.trans g.1, h.2.trans g.2, Nat.le_trans h.3 g.3⟩
theorem Reply.Le.trans {a b c : Reply} (h : Reply.Le a b) (g : Reply.Le b c) : Reply.Le a c :=
  ⟨h.1.trans g.1, Nat.le_trans h.2 g.2⟩
theorem Outcome.Le.trans {a b c : Outcome} (h : Outcome.Le a b) (g : Outcome.Le b c) :
    Outcome.Le a c := ⟨h.1.trans g.1, Nat.le_trans h.2 g.2⟩

/-- Answers that mean that the callee ran out of gas. The verifier chooses this set and prints it.
The empty set is the strictest choice. -/
abbrev Starved := Answer → Bool

/-! ## The relation on runs -/

/-- Old run first. The runs agree and the new one is never behind in gas. The comparison ends
where the old run lacks gas: it fails a withdrawal, or it gets a starved reply. -/
inductive Upto (σ : Starved) : Seen → Seen → Prop
  /-- Both runs are unfinished after the same marks. -/
  | cut : Upto σ ([], none) ([], none)
  /-- Both runs finished. -/
  | stop {o o'} : Outcome.Le o o' → Upto σ ([], some o) ([], some o')
  /-- The same exchange, with at least as much gas. -/
  | ask {q q' r r' t t' o o'} : Request.Le q q' → Reply.Le r r' → Upto σ (t, o) (t', o') →
      Upto σ (.ask q r :: t, o) (.ask q' r' :: t', o')
  /-- Both fail the withdrawal. -/
  | short {t t' o o'} : Upto σ (t, o) (t', o') → Upto σ (.short :: t, o) (.short :: t', o')
  /-- The old run fails a withdrawal here. -/
  | lacked {y} : Upto σ ([.short], none) y
  /-- The old run gets a starved reply here. -/
  | starved {q q' r r' t' o'} : Request.Le q q' → σ r.answer = true →
      Upto σ ([.ask q r], none) (.ask q' r' :: t', o')

variable {σ : Starved}

theorem Upto.refl : ∀ x : Seen, Upto σ x x
  | ([], none) => .cut
  | ([], some o) => .stop (.refl o)
  | (.ask q r :: t, o) => .ask (.refl q) (.refl r) (Upto.refl (t, o))
  | (.short :: t, o) => .short (Upto.refl (t, o))

/-- The marks show no lack of gas. -/
def Solvent (σ : Starved) (t : List Mark) : Prop :=
  ∀ m ∈ t, match m with | .short => False | .ask _ r => σ r.answer = false

/-- `x'` is `x`, or the part of `x` up to a point where it lacks gas. -/
def Stopped (σ : Starved) (x x' : Seen) : Prop :=
  x' = x ∨ (¬ Solvent σ x.1 ∧ ∃ t, x.1 = x'.1 ++ t ∧ x'.2 = none)

private theorem Stopped.cons {m : Mark} {t : List Mark} {o : Option Outcome} {x' : Seen}
    (h : Stopped σ (t, o) x') : Stopped σ (m :: t, o) (m :: x'.1, x'.2) := by
  rcases h with rfl | ⟨s, u, eq, none⟩
  · exact .inl rfl
  · exact .inr ⟨fun g => s fun n h => g n (List.mem_cons_of_mem _ h), u, by simpa using eq, none⟩

/-- Improvements of runs compose. The outer comparison may end before the inner one, and then the
old run lacks gas at that point. -/
theorem Upto.trans {x y z : Seen} (h : Upto σ x y) :
    Upto σ y z → ∃ x' : Seen, Upto σ x' z ∧ Stopped σ x x' := by
  induction h generalizing z with
  | cut => intro g; cases g; exact ⟨_, .cut, .inl rfl⟩
  | stop a => intro g; cases g with | stop b => exact ⟨_, .stop (a.trans b), .inl rfl⟩
  | @ask q q' r r' t t' o o' a b _ ih =>
    intro g
    cases g with
    | ask a' b' g =>
      obtain ⟨x', e, s⟩ := ih g
      exact ⟨_, .ask (a.trans a') (b.trans b') e, s.cons⟩
    | starved a' s =>
      refine ⟨([.ask q r], none), .starved (a.trans a') (b.answer ▸ s), .inr ⟨fun g => ?_, t, rfl, rfl⟩⟩
      have := g _ (List.mem_cons_self ..)
      simp only [b.answer, s] at this
      cases this
  | @short t t' o o' _ ih =>
    intro g
    cases g with
    | short g => obtain ⟨x', e, s⟩ := ih g; exact ⟨_, .short e, s.cons⟩
    | lacked =>
      exact ⟨([.short], none), .lacked, .inr ⟨fun g => g _ (List.mem_cons_self ..), t, rfl, rfl⟩⟩
  | lacked => exact fun _ => ⟨_, .lacked, .inl rfl⟩
  | starved a s =>
    intro g
    cases g with
    | ask a' _ _ | starved a' _ => exact ⟨_, .starved (a.trans a') s, .inl rfl⟩

/-- Equal content. Gas is ignored. -/
inductive Same : Seen → Seen → Prop
  /-- Both unfinished. -/
  | cut : Same ([], none) ([], none)
  /-- The same ending with the same data. -/
  | stop {e g g'} : Same ([], some ⟨e, g⟩) ([], some ⟨e, g'⟩)
  /-- Both fail the withdrawal. -/
  | short {t t' o o'} : Same (t, o) (t', o') → Same (.short :: t, o) (.short :: t', o')
  /-- The same request and answer. -/
  | ask {q q' r r' t t' o o'} : q.selector = q'.selector → q.args = q'.args →
      r.answer = r'.answer → Same (t, o) (t', o') → Same (.ask q r :: t, o) (.ask q' r' :: t', o')

theorem Same.refl : ∀ x : Seen, Same x x
  | ([], none) => .cut
  | ([], some ⟨_, _⟩) => .stop
  | (.ask _ _ :: t, o) => .ask rfl rfl rfl (Same.refl (t, o))
  | (.short :: t, o) => .short (Same.refl (t, o))

theorem Same.ended {x y : Seen} (h : Same x y) : x.2.isSome = y.2.isSome := by
  induction h <;> first | rfl | assumption

theorem Same.trans {x y z : Seen} (h : Same x y) (g : Same y z) : Same x z := by
  induction h generalizing z with
  | cut => exact g
  | stop => cases g; exact .stop
  | short _ ih => cases g with | short g => exact .short (ih g)
  | ask a b c _ ih => cases g with
    | ask a' b' c' g => exact .ask (a.trans a') (b.trans b') (c.trans c') (ih g)

/-! ## Reading the relation when gas never runs short -/

/-- The exchanges of a run. -/
def asks : List Mark → Trace Request Reply
  | [] => []
  | .ask q r :: t => ⟨q, r⟩ :: asks t
  | .short :: t => asks t

/-- Same requests, replies and ending, with at least as much gas at each. No escape clause. -/
inductive AtLeast : Trace Request Reply × Outcome → Trace Request Reply × Outcome → Prop
  /-- Finished. -/
  | stop {o o'} : Outcome.Le o o' → AtLeast ([], o) ([], o')
  /-- One exchange. -/
  | ask {q q' r r' t t' o o'} : Request.Le q q' → Reply.Le r r' → AtLeast (t, o) (t', o') →
      AtLeast (⟨q, r⟩ :: t, o) (⟨q', r'⟩ :: t', o')

/-- If the old run never lacks gas, the new run is not short either, both finish or neither
does, and nothing visible differs except more gas. -/
theorem Upto.solvent {x y : Seen} (h : Upto σ x y) : Solvent σ x.1 → Solvent σ y.1 ∧
    ((x.2 = none ∧ y.2 = none) ∨
      ∃ o o', x.2 = some o ∧ y.2 = some o' ∧ AtLeast (asks x.1, o) (asks y.1, o')) := by
  induction h with
  | cut => exact fun s => ⟨s, .inl ⟨rfl, rfl⟩⟩
  | stop a => exact fun s => ⟨s, .inr ⟨_, _, rfl, rfl, .stop a⟩⟩
  | ask a b _ ih =>
    intro s
    obtain ⟨u, v⟩ := ih fun m h => s m (List.mem_cons_of_mem _ h)
    refine ⟨fun m h => ?_, ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · have := s _ (List.mem_cons_self ..); simpa only [← b.answer] using this
      · exact u m h
    · rcases v with v | ⟨o, o', e, e', v⟩
      · exact .inl v
      · exact .inr ⟨o, o', e, e', .ask a b v⟩
  | short _ _ => exact fun s => (s _ (List.mem_cons_self ..)).elim
  | lacked => exact fun s => (s _ (List.mem_cons_self ..)).elim
  | starved _ e =>
    intro s
    have := s _ (List.mem_cons_self ..)
    simp only [e] at this
    cases this

/-! ## Programs -/

variable {P Q W I : Type}

/-- One metered level: its exact meaning, its unfinished runs, and its meaning with every gas test
and the gas that the host sees left open. An instance must give `runs` every unfinished run (`Values.level_prefix`). -/
structure Level (P I : Type) where
  /-- The exact meaning. -/
  real : Semantics P I Shown
  /-- Accepted runs, finished or not. -/
  runs : P → I → Seen → Prop
  /-- Runs in which a withdrawal may succeed or fail whatever the wallet holds, and the host may answer as it would to
  the same request at another gas level (`Told`). -/
  free : P → I → Seen → Prop
  /-- No honest open run gets stuck. -/
  steady : P → I → Prop
  /-- The finished runs are the possible observations. -/
  finished : ∀ {p i t o}, real.possible p i (t, o) ↔ runs p i (t, some o)
  /-- A real run is an open run. -/
  runs_free : ∀ {p i x}, runs p i x → free p i x

/-- ADVERSARIAL half: every accepted run of the new program, whatever the prover supplies. No
progress of the old program is assumed. `ok` is the premise on the input under which gas is
compared. The clause on behaviour does not use it. -/
structure Cheaper (σ : Starved) (ok : I → Prop) (S : Level P I) (T : Level Q I) (a : P) (b : Q) :
    Prop where
  /-- Legality is kept. -/
  legal : S.real.admissible a → T.real.admissible b
  /-- Gas and behaviour until the old run lacks gas. -/
  reflect : ∀ i, ok i → ∀ y, T.runs b i y → ∃ x, S.runs a i x ∧ Upto σ x y
  /-- Behaviour at every budget: the new run follows a path of the old code. -/
  follow : ∀ i y, T.free b i y → ∃ x, S.free a i x ∧ Same x y

/-- HONEST half: the reference prover can still prove what it could prove before. -/
structure Realizes (σ : Starved) (ok : I → Prop) (S : Level P I) (T : Level Q I) (a : P) (b : Q) :
    Prop where
  /-- A finished honest run that never lacks gas is matched by a finished honest run. -/
  realize : ∀ i, ok i → ∀ x, S.real.honest a i (some x) → Solvent σ x.1 →
    ∃ y, T.real.honest b i (some y) ∧ Upto σ (x.1, some x.2) (y.1, some y.2)
  /-- No new way to get stuck, at any budget. -/
  steady : ∀ i, S.steady a i → T.steady b i

variable {ok : I → Prop} {S : Level P I} {T : Level Q I} {U : Level W I} {a : P} {b : Q} {c : W}

theorem Cheaper.refl : Cheaper σ ok S S a a :=
  ⟨id, fun _ _ y h => ⟨y, h, .refl y⟩, fun _ y h => ⟨y, h, .refl y⟩⟩

/-- A level whose runs are closed under stopping early. `trans` needs it, because the outer
comparison may end before the inner one. -/
def Level.Closed (S : Level P I) : Prop :=
  ∀ {p i t u o}, S.runs p i (t ++ u, o) → S.runs p i (t, none)

/-- Improvements compose. -/
theorem Cheaper.trans (closed : S.Closed) (h : Cheaper σ ok S T a b) (g : Cheaper σ ok T U b c) :
    Cheaper σ ok S U a c where
  legal := g.legal ∘ h.legal
  reflect i k z hz := by
    obtain ⟨y, hy, e⟩ := g.reflect i k z hz
    obtain ⟨x, hx, e'⟩ := h.reflect i k y hy
    obtain ⟨⟨t, o⟩, u, rfl | ⟨_, v, eq, none⟩⟩ := e'.trans e
    · exact ⟨_, hx, u⟩
    · simp only at eq none
      subst none
      exact ⟨_, closed (o := x.2) (u := v) (by rw [← eq]; exact hx), u⟩
  follow i z hz := by
    obtain ⟨y, hy, e⟩ := g.follow i z hz; obtain ⟨x, hx, e'⟩ := h.follow i y hy
    exact ⟨x, hx, e'.trans e⟩

theorem Realizes.refl : Realizes σ ok S S a a :=
  ⟨fun _ _ x h _ => ⟨x, h, .refl _⟩, fun _ => id⟩

theorem Realizes.trans (h : Realizes σ ok S T a b) (g : Realizes σ ok T U b c) :
    Realizes σ ok S U a c where
  realize i k x hx s := by
    obtain ⟨y, hy, e⟩ := h.realize i k x hx s
    obtain ⟨z, hz, e'⟩ := g.realize i k y hy (e.solvent s).1
    obtain ⟨x', u, rfl | ⟨no, _⟩⟩ := e.trans e'
    · exact ⟨z, hz, u⟩
    · exact (no s).elim
  steady i s := g.steady i (h.steady i s)

/-! ## What a reader gets -/

/-- **Enough gas.** At an input where no run of the old program lacks gas, every accepted
observation of the new program is one of the old program with at least as much gas. -/
theorem Cheaper.enough (h : Cheaper σ ok S T a b) {i : I} (k : ok i)
    (funded : ∀ x, S.runs a i x → Solvent σ x.1) {y : Shown} (run : T.real.possible b i y) :
    ∃ x, S.real.possible a i x ∧ AtLeast (asks x.1, x.2) (asks y.1, y.2) := by
  obtain ⟨⟨t, o⟩, hx, u⟩ := h.reflect i k _ (T.finished.mp run)
  obtain ⟨_, ⟨_, no⟩ | ⟨p, p', e, e', least⟩⟩ := u.solvent (funded _ hx)
  · cases no
  · cases e'; simp only at e; subst e
    exact ⟨(t, p), S.finished.mpr hx, least⟩

/-- **Any gas.** At every budget the new observation has the content of a path of the old code. -/
theorem Cheaper.path (h : Cheaper σ ok S T a b) {i : I} {y : Shown}
    (run : T.real.possible b i y) : ∃ x, S.free a i x ∧ Same x (y.1, some y.2) :=
  h.follow i _ (T.runs_free (T.finished.mp run))

/-- An exact pass after an improvement, such as Sierra to CASM, needs neither unfinished runs nor
an open meaning of its own. -/
theorem Cheaper.then_exact {t : Semantics W I Shown} (h : Cheaper σ ok S T a b)
    (g : Preserves T.real t b c) {i : I} (k : ok i) {y : Shown} (run : t.possible c i y) :
    (∃ x, S.runs a i x ∧ Upto σ x (y.1, some y.2)) ∧ ∃ x, S.free a i x ∧ Same x (y.1, some y.2) :=
  have r := g.reflect i y run
  ⟨h.reflect i k _ (T.finished.mp r), h.path r⟩

/-- An exact pass before an improvement. The new program improves the source of that pass. -/
theorem Cheaper.after_exact {s : Semantics W I Shown} (g : Preserves s S.real c a)
    (h : Cheaper σ ok S T a b) {i : I} (k : ok i) (funded : ∀ x, S.runs a i x → Solvent σ x.1)
    {y : Shown} (run : T.real.possible b i y) :
    ∃ x, s.possible c i x ∧ AtLeast (asks x.1, x.2) (asks y.1, y.2) :=
  let ⟨x, hx, le⟩ := h.enough k funded run
  ⟨x, g.reflect i x hx, le⟩

end HairyCairoSpec.Improve
