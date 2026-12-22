import HairyCairoSpec.Casm.Deterministic
import HairyCairoSpec.EndToEnd.Arrival
import HairyCairoSpec.EndToEnd.Observation
import HairyCairoSpec.EndToEnd.Statement

/-!
# Controls for the end-to-end statement

Small systems that must satisfy the statement, and wrong variants that must not. The platforms
execute one real `ret` instruction, so acceptance ranges over actual `Casm.Step` runs in every
total memory. They are test data: no release claim refers to them.
-/

namespace HairyCairoSpec.EndToEnd.Controls

open HairyCairoSpec.Source HairyCairoSpec.Casm

/-! ## The test bench -/

/-- The word of `ret`. -/
def ret : Int := 0x208b7fff7fff7ffe

/-- Public cells: one word of code, the argument, the saved frame and the padding. -/
def cells (word : Int) (x : Felt) : List (Nat × Felt) :=
  [(1, Felt.ofInt word), (97, x), (98, 100), (99, 200),
    (200, Felt.ofInt (spin.words[0]'(by decide))), (201, 0)]

/-- What a test reader reports: trace and outcome. -/
abbrev View := Memory → Trace Request Reply × Outcome

/-- One word of code, a fixed placement, and a reader under test. The only counter is steps. -/
def machine (word : Int) (view : View) :
    Platform Unit Felt Request Reply Outcome (Usage Unit) Unit where
  admissible _ := True
  refuses _ _ := none
  fits _ _ _ := True
  start _ _ _ := ⟨1, 100, 100⟩
  cells _ x _ := cells word x
  halt _ := 200
  rules _ _ _ _ _ _ := True
  read _ _ _ mem n _ := ((view mem).1, (view mem).2, fun _ => n)

/-- Total memory with the public cells. A prover chooses every other cell. -/
def image (x : Felt) (more : Nat → Felt) : Memory :=
  fun a => some (((cells ret x).lookup a).getD (more a))

/-- The prover that leaves every other cell at zero. -/
def zero : Nat → Felt := fun _ => 0

/-- The public cells hold their values. -/
def Loads (mem : Memory) (word : Int) (x : Felt) : Prop := ∀ c ∈ cells word x, mem c.1 = some c.2

theorem image_loads (x : Felt) (more : Nat → Felt) : Loads (image x more) ret x := by
  intro c hc
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One real step of the machine. -/
theorem step {mem : Memory} {x : Felt} (h : Loads mem ret x) :
    Step mem ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ :=
  .mk (w := Felt.ofInt ret) (i := retInstruction) (o := ⟨100, 200, 200, some 200⟩)
    (dstA := 98) (op0A := 99) (op1A := 99)
    (h _ (.head _)) (by decide) trivial (by decide) (by decide)
    (h _ (.tail _ (.tail _ (.head _)))) (h _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide)
    (h _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide) trivial (by decide) (by decide) (by decide)

/-- The run is the same in every accepted memory. -/
theorem only {mem : Memory} {x : Felt} {n : Nat} {t : Registers} (h : Loads mem ret x)
    (run : RunS mem (fun s => s.pc ≠ 200) n ⟨1, 100, 100⟩ t) (last : t.pc = 200) :
    n = 1 ∧ t = ⟨200, 100, 100⟩ := by
  cases run with
  | done => exact absurd last (by decide)
  | step _ st rest =>
    cases st.det (step h)
    cases rest with
    | done => exact ⟨rfl, rfl⟩
    | step no _ _ => exact (no rfl).elim

/-- Exactly what an adversary can show on the bench. -/
theorem shows_iff {view : View} {x : Felt} {mem : Memory} {tr : Trace Request Reply}
    {o : Outcome} {k : Usage Unit} :
    Shows (machine ret view) () x () mem tr o k ↔
      (∀ a, (mem a).isSome) ∧ Loads mem ret x ∧ view mem = (tr, o) ∧ k = fun _ => 1 := by
  constructor
  · rintro (no | ⟨-, run, eq⟩)
    · cases no
    obtain ⟨rfl, -⟩ := only run.loaded run.run run.halted
    cases eq
    exact ⟨run.total, run.loaded, rfl, rfl⟩
  · rintro ⟨total, loads, eq, rfl⟩
    exact .ran rfl ⟨total, loads, .step (by decide : (1 : Nat) ≠ 200) (step loads) (.done _), rfl,
      trivial⟩ (by simp only [machine, eq])

/-- Source programs of the bench. -/
abbrev Code := Felt → Tree Request Reply Outcome

/-- Every behaviour of a tree costs `n` steps. -/
def steps (n : Nat) : Meter (trees Felt Request Reply Outcome) (Usage Unit) where
  cost p x tr o k := (p x).takes tr o ∧ k = fun _ => n
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- Successful replies carry no data; revert data has at most eight cells. -/
def host : Interface Felt Request Reply := hosted (fun _ _ _ data => data = []) 8

/-- The claim on the bench. -/
abbrev Holds (mode : Allowance) (n : Nat) (p : Code)
    (m : Platform Unit Felt Request Reply Outcome (Usage Unit) Unit) : Prop :=
  Correct host (within fun _ _ => mode) Outcome.Settled (steps n) m p ()

/-- One wrong view in one accepted memory refutes the claim. -/
theorem caught {mode : Allowance} {n : Nat} {p : Code} {view : View} (x : Felt)
    (more : Nat → Felt) (allowed : host.Conforms x [] (view (image x more)).1)
    (wrong : ¬ (p x).takes (view (image x more)).1 (view (image x more)).2) :
    ¬ Holds mode n p (machine ret view) := by
  intro h
  obtain ⟨-, _, ⟨run, -⟩, -⟩ := h.sound (l := ()) allowed trivial
    (shows_iff.mpr ⟨fun _ => rfl, image_loads x more, rfl, rfl⟩)
  exact wrong run

/-! ## A closed program: return the argument -/

/-- The source. -/
def echo : Code := fun x => .done ⟨.returned [x], 0⟩

/-- Read the result from a cell. Cell 97 is public. Nothing constrains cell 100. -/
def answer (cell : Nat) : View := fun mem =>
  ([], match mem cell with | some v => ⟨.returned [v], 0⟩ | none => ⟨.malformed, 0⟩)

theorem echo_defined : Defined ((trees Felt Request Reply Outcome).under host) echo :=
  trees_defined ⟨0⟩ fun _ _ _ => rfl

/-- **Positive.** The whole claim, over every memory, with an exact step count. -/
theorem identity : Holds .exact 1 echo (machine ret (answer 97)) where
  real := ⟨trivial, trivial, ⟨0⟩, fun _ => ⟨(), trivial⟩⟩
  sound := by
    intro x _ mem tr o k _ _ run
    obtain ⟨-, loads, eq, rfl⟩ := shows_iff.mp run
    have h : mem 97 = some x := loads (97, x) (by simp [cells])
    simp only [answer, h] at eq
    cases eq
    exact ⟨trivial, _, ⟨rfl, rfl⟩, fun _ => rfl⟩
  provable := fun {x _ _} _ _ =>
    ⟨image x zero, _, _, _, shows_iff.mpr ⟨fun _ => rfl, image_loads x zero, rfl, rfl⟩, trivial⟩

/-- The composable form is inhabited too. -/
theorem identity_receipt : EndToEnd host (within fun _ _ => .exact) Outcome.Settled (steps 1)
    (machine ret (answer 97)) echo () :=
  identity.endToEnd echo_defined fun _ _ _ => trees_unique

/-- A source that may return its argument or stop for lack of gas. -/
def either : Component Unit Felt Request Reply Outcome where
  admissible _ := True
  accepts _ x tr o := tr = [] ∧ (o = ⟨.returned [x], 0⟩ ∨ o = ⟨.exhausted, 0⟩)
  honest _ x _ y := y = some ([], ⟨.returned [x], 0⟩)
  honest_accepts h := by cases h; exact ⟨rfl, .inl rfl⟩
  honest_follows h := by cases h; trivial

/-- Every behaviour costs one step. -/
def eitherSteps : Meter either (Usage Unit) where
  cost p x tr o k := either.accepts p x tr o ∧ k = fun _ => 1
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- **The two claims differ for a source with two behaviours.** The artifact always returns, which
the source allows, so `Correct` holds. There is one placement, so no prover realises both
behaviours. -/
theorem two_behaviours :
    Correct host (within fun _ _ => .exact) Outcome.Settled eitherSteps
      (machine ret (answer 97)) () () ∧
    ¬ EndToEnd host (within fun _ _ => .exact) Outcome.Settled eitherSteps
      (machine ret (answer 97)) () () := by
  refine ⟨⟨⟨trivial, identity.real.2⟩, ?_, identity.provable⟩, fun h => ?_⟩
  · intro x l mem tr o k c f run
    obtain ⟨settled, _, ⟨takes, rfl⟩, eq⟩ := identity.sound c f run
    have : tr = [] ∧ o = ⟨.returned [x], 0⟩ := by
      cases tr with
      | nil => exact ⟨rfl, takes⟩
      | cons => exact takes.elim
    exact ⟨settled, _, ⟨⟨this.1, .inl this.2⟩, rfl⟩, eq⟩
  · have same := h.one_behaviour ⟨(0, host.answer 0), host.answer_ok 0⟩ (fun _ _ _ _ => rfl)
      (y := ([], ⟨.returned [0], 0⟩)) (z := ([], ⟨.exhausted, 0⟩))
      ⟨⟨rfl, .inl rfl⟩, trivial⟩ ⟨⟨rfl, .inr rfl⟩, trivial⟩
    cases same

/-- Every argument reaches a return, on the source and therefore on the artifact. -/
theorem identity_reaches (x : Felt) : ∃ i l mem tr o k, x = i ∧ (machine ret (answer 97)).fits () i l ∧
    Shows (machine ret (answer 97)) () i l mem tr o k ∧ ∃ data, o.ending = .returned data :=
  identity_receipt.reaches (kind := fun x i => x = i)
    (fun x => ⟨x, [], _, rfl, trivial, rfl, [x], rfl⟩) x

/-- **Hint.** Honest runs may put the argument in cell 100 and pass every test. Another prover
does not. -/
theorem hint_hole : ¬ Holds .atMost 1 echo (machine ret (answer 100)) :=
  caught 0 (fun _ => 1) trivial (by simp only [echo, answer, Tree.takes]; decide)

/-- **Resources.** One step more than the source allows. -/
theorem dearer : ¬ Holds .atMost 0 echo (machine ret (answer 97)) := by
  intro h
  obtain ⟨-, _, ⟨-, rfl⟩, bound⟩ := h.sound (i := 0) (l := ()) (tr := []) trivial trivial
    (shows_iff.mpr ⟨fun _ => rfl, image_loads 0 zero, rfl, rfl⟩)
  exact absurd (bound ()) (by simp [Allowance.Holds])

/-- One step fewer passes as a bound and fails as an equation. -/
theorem cheaper : Holds .atMost 2 echo (machine ret (answer 97)) ∧
    ¬ Holds .exact 2 echo (machine ret (answer 97)) := by
  refine ⟨⟨identity.real, ?_, identity.provable⟩, ?_⟩
  · intro x l mem tr o k c f run
    obtain ⟨settled, _, ⟨takes, rfl⟩, eq⟩ := identity.sound c f run
    refine ⟨settled, _, ⟨takes, rfl⟩, fun u => ?_⟩
    have : k u = 1 := eq u
    simp [Allowance.Holds, this]
  · intro h
    obtain ⟨-, _, ⟨-, rfl⟩, bound⟩ := h.sound (i := 0) (l := ()) (tr := []) trivial trivial
      (shows_iff.mpr ⟨fun _ => rfl, image_loads 0 zero, rfl, rfl⟩)
    exact absurd (bound ()) (by simp [Allowance.Holds])

/-- **Exhaustion.** An artifact that always reports out of gas. -/
theorem always_exhausted :
    ¬ Holds .atMost 1 echo (machine ret fun _ => ([], ⟨.exhausted, 0⟩)) :=
  caught 0 zero trivial (by simp [echo, Tree.takes])

/-- **Gas.** One unit of gas too many is left. -/
theorem wrong_gas_left :
    ¬ Holds .atMost 1 echo (machine ret fun mem => ([], { (answer 97 mem).2 with gas := 1 })) :=
  caught 0 zero trivial (by simp [echo, Tree.takes])

/-- **Refusal.** A host that turns every invocation away, although the source returns. -/
theorem always_refused : ¬ Holds .atMost 1 echo
    { machine ret (answer 97) with refuses := fun _ _ => some (⟨.refused [], 0⟩, fun _ => 0) } := by
  intro h
  exact absurd (h.refusal (i := 0) rfl) (by simp [echo, trees, Tree.takes])

/-- **Vacuity.** Contradictory rules make `sound` hold trivially. `provable` still fails. -/
theorem no_rules : ¬ Holds .atMost 1 echo
    { machine ret (answer 97) with rules := fun _ _ _ _ _ _ => False } := by
  intro h
  obtain ⟨_, _, _, _, no | ⟨-, run, -⟩, -⟩ :=
    h.provable (i := 0) (l := ()) (host.answer_ok 0) trivial
  · cases no
  · exact run.rules

/-- **Vacuity.** There is no placement. -/
theorem no_room : ¬ Holds .atMost 1 echo
    { machine ret (answer 97) with fits := fun _ _ _ => False } := by
  intro h
  exact (h.real.2.2.2 0).choose_spec

/-- **Stuck.** The first word is no instruction. No memory has a run, so nothing wrong is ever
shown, and the claim is still false. -/
theorem undecodable : ¬ Holds .atMost 1 echo (machine (ret + 2 ^ 50) (answer 97)) := by
  intro h
  obtain ⟨mem, _, _, _, no | ⟨-, run, -⟩, -⟩ :=
    h.provable (i := 0) (l := ()) (host.answer_ok 0) trivial
  · cases no
  have word : mem 1 = some (Felt.ofInt (ret + 2 ^ 50)) := run.loaded _ (.head _)
  have last := run.halted
  obtain ⟨_, _, path, _, _⟩ := run
  cases path with
  | done => exact absurd last (by decide)
  | step _ st _ =>
    cases st with
    | mk fetch dec =>
      cases Option.some.inj (fetch.symm.trans word)
      exact absurd dec (by rw [show decode (Felt.ofInt (ret + 2 ^ 50)).val = none by decide]; nofun)

/-- **Endings.** Artifact and source agree on a malformed result, or on divergence. Neither can
be certified. -/
theorem unsettled {o : Outcome} (bad : ¬ o.Settled) :
    ¬ Holds .exact 1 (fun _ => .done o) (machine ret fun _ => ([], o)) := by
  intro h
  exact bad (h.sound (i := 0) (l := ()) (tr := []) trivial trivial
    (shows_iff.mpr ⟨fun _ => rfl, image_loads 0 zero, rfl, rfl⟩)).1

theorem unsettled_endings (gas : Nat) :
    ¬ Outcome.Settled ⟨.malformed, gas⟩ ∧ ¬ Outcome.Settled ⟨.diverged, gas⟩ := ⟨id, id⟩

/-! ## Panics -/

/-- Panic with one word. -/
def panics (word : Felt) : Code := fun _ => .done ⟨.panicked [word], 0⟩

/-- Changed panic data, and a panic reported as a return with the same data. -/
theorem wrong_panic :
    ¬ Holds .atMost 1 (panics 1) (machine ret fun _ => ([], ⟨.panicked [2], 0⟩)) ∧
    ¬ Holds .atMost 1 (panics 1) (machine ret fun _ => ([], ⟨.returned [1], 0⟩)) :=
  ⟨caught 0 zero trivial (by simp only [panics, Tree.takes]; decide),
    caught 0 zero trivial (by simp [panics, Tree.takes])⟩

/-! ## Memory and padding -/

/-- Only the public cells are set. -/
def sparse (x : Felt) : Memory := fun a => (cells ret x).lookup a

/-- A partial memory can have a run and still leave the result unset. It is not accepted, and
its total extension is. -/
theorem partial_memory (x : Felt) :
    RunS (sparse x) (fun s => s.pc ≠ 200) 1 ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ ∧
    (answer 100 (sparse x)).2.ending = .malformed ∧
    (∀ n t, ¬ Accepts (machine ret (answer 97)) () x () (sparse x) n t) ∧
    Accepts (machine ret (answer 97)) () x () (sparse x).fill 1 ⟨200, 100, 100⟩ := by
  have loads : Loads (sparse x) ret x := by
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have run : RunS (sparse x) (fun s => s.pc ≠ 200) 1 ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ :=
    .step (by decide : (1 : Nat) ≠ 200) (step loads) (.done _)
  refine ⟨run, rfl, fun n t h => absurd (h.total 100) (by simp [sparse, cells, List.lookup]), ?_⟩
  exact ⟨Memory.fill_total _, fun c hc => Memory.fill_le _ _ _ (loads c hc), run.fill, rfl,
    trivial⟩

/-- A trace padded with one more step arrives after the first. -/
theorem padded (x : Felt) : Run (image x zero) 2 ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ ∧
    ∃ k, k ≤ 2 ∧ RunS (image x zero) (fun s => s.pc ≠ 200) k ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ := by
  have run : Run (image x zero) 2 ⟨1, 100, 100⟩ ⟨200, 100, 100⟩ := by
    refine .step (step (image_loads x zero)) (.step ?_ (.refl _))
    exact .mk (w := Felt.ofInt (spin.words[0]'(by decide))) (i := spin.repr.1)
      (o := ⟨200, 200, 0, some 0⟩) (dstA := 99) (op0A := 99) (op1A := 201)
      rfl (by decide) trivial (by decide) (by decide) rfl rfl (by decide) rfl (by decide)
      trivial (by decide) (by decide) (by decide)
  refine ⟨run, run.arrives (by decide) ?_ rfl⟩
  intro k lt
  have : k < 2 := lt
  match k, this with
  | 0, _ => rfl
  | 1, _ => rfl

/-! ## An open program: one request -/

/-- The request. -/
def question : Request := ⟨7, 50, []⟩

/-- Ask once, then return the argument with whatever gas came back. -/
def asker : Code := fun x => .ask question fun r => .done ⟨.returned [x], r.gas⟩

/-- A cell of a total memory. -/
def cell (mem : Memory) (a : Nat) : Felt := (mem a).getD 0

/-- Read a reply: gas, flag, length of the revert data, revert data. -/
def reply (mem : Memory) : Reply :=
  ⟨(cell mem 230).val,
    if cell mem 231 = 0 then .done []
    else if cell mem 231 = 1 then
      .failed ((List.range (cell mem 232).val).map fun k => cell mem (233 + k))
    else .garbled⟩

/-- The reader of the open program. -/
def talk : View := fun mem =>
  ([⟨question, reply mem⟩], ⟨.returned [cell mem 97], (reply mem).gas⟩)

/-- Write a reply of the host into memory. -/
def record : Reply → Nat → Felt
  | ⟨gas, answer⟩, a =>
    if a = 230 then Felt.ofNat' gas else match answer with
    | .done _ => 0
    | .failed e => if a = 231 then 1 else if a = 232 then Felt.ofNat' e.length else e.getD (a - 233) 0
    | .garbled => 2

theorem cell_image {x : Felt} {more : Nat → Felt} {a : Nat} (far : 201 < a) :
    cell (image x more) a = more a := by
  have none : (cells ret x).lookup a = none := by
    simp only [cells, List.lookup]
    repeat rw [show (a == _) = false by simp; omega]
  simp [cell, image, none]

/-- Replies that the test reader understands. -/
def Short (r : Reply) : Prop := r.gas ≤ 50 ∧ match r.answer with
  | .done data => data = []
  | .failed reason => reason.length ≤ 8
  | .garbled => False

/-- Every such reply can be written down and is read back. The host of `question` gives no
other. -/
theorem reply_record {x : Felt} {r : Reply} (ok : Short r) : reply (image x (record r)) = r := by
  obtain ⟨g, answer⟩ := r
  obtain ⟨gas, shape⟩ := ok
  have big : (50 : Nat) < PRIME := by decide
  have g_lt : g < PRIME := Nat.lt_of_le_of_lt gas big
  simp only [reply, cell_image (show 201 < 230 by decide), cell_image (show 201 < 231 by decide),
    cell_image (show 201 < 232 by decide)]
  cases answer with
  | done data =>
    cases show data = [] from shape
    simp [record, Felt.val_ofNat', Nat.mod_eq_of_lt g_lt]
  | failed e =>
    have short : e.length < PRIME :=
      Nat.lt_of_le_of_lt (show e.length ≤ 8 from shape) (by decide)
    have one : (1 : Felt) ≠ 0 := by decide
    have data : ((List.range e.length).map fun k => cell (image x (record ⟨g, .failed e⟩)) (233 + k))
        = e := by
      refine List.ext_getElem (by simp) fun k h _ => ?_
      have lt : k < e.length := by simpa using h
      simp only [List.getElem_map, List.getElem_range, cell_image (show 201 < 233 + k by omega)]
      have a : 233 + k ≠ 230 := by omega
      have b : 233 + k ≠ 231 := by omega
      have c : 233 + k ≠ 232 := by omega
      simp [record, a, b, c, lt]
    simp [record, Felt.val_ofNat', Nat.mod_eq_of_lt g_lt, Nat.mod_eq_of_lt short, one] at data ⊢
    exact data
  | garbled => exact shape.elim

/-- **Positive, open.** Against every allowed host the artifact shows the request, the reply it
got and the gas it kept. -/
theorem conversation : Holds .exact 1 asker (machine ret talk) where
  real := ⟨trivial, trivial, ⟨0⟩, fun _ => ⟨(), trivial⟩⟩
  sound := by
    intro x _ mem tr o k _ _ run
    obtain ⟨-, loads, eq, rfl⟩ := shows_iff.mp run
    have h : cell mem 97 = x := by simp [cell, loads (97, x) (.tail _ (.head _))]
    simp only [talk, h] at eq
    cases eq
    exact ⟨trivial, _, ⟨⟨rfl, rfl⟩, rfl⟩, fun _ => rfl⟩
  provable := by
    intro x _ e meets _
    refine ⟨image x (record (e [] question)), _, _, _,
      shows_iff.mpr ⟨fun _ => rfl, image_loads x _, rfl, rfl⟩, ?_, trivial⟩
    exact reply_record (meets [] question)

/-- The reply of a prover that leaves the record at zero is allowed. -/
theorem zero_allowed (x : Felt) : host.Conforms x [] (talk (image x zero)).1 :=
  ⟨⟨Nat.zero_le _, rfl⟩, trivial⟩

/-- **Trace.** The request is made but not reported. -/
theorem dropped_event : ¬ Holds .atMost 1 asker (machine ret fun mem => ([], (talk mem).2)) :=
  caught 0 zero trivial id

/-- **Trace.** The request carries less gas than the source hands over. -/
theorem wrong_gas_passed : ¬ Holds .atMost 1 asker (machine ret fun mem =>
    ([⟨{ question with gas := 49 }, reply mem⟩], (talk mem).2)) :=
  caught 0 zero ⟨⟨Nat.zero_le _, rfl⟩, trivial⟩ fun h => absurd h.1 (by decide)

/-- **Gas.** The artifact keeps the gas it handed over instead of the gas it got back. -/
theorem kept_gas : ¬ Holds .atMost 1 asker (machine ret fun mem =>
    ((talk mem).1, ⟨.returned [cell mem 97], 50⟩)) :=
  caught 0 zero (zero_allowed 0) fun h =>
    absurd (show 50 = (reply (image 0 zero)).gas from congrArg Outcome.gas h.2) (by decide)

/-- **Host.** Rules that only allow the empty reply. Every run shown is right, but other allowed
hosts cannot be answered. -/
theorem deaf : ¬ Holds .atMost 1 asker
    { machine ret talk with rules := fun _ _ _ mem _ _ => reply mem = ⟨0, .done []⟩ } := by
  intro h
  let other : Reply := ⟨1, .done []⟩
  obtain ⟨mem, tr, o, k, no | ⟨-, run, eq⟩, follows⟩ := h.provable (i := 0) (l := ())
    (e := fun _ q => if q = question then other else ⟨0, .failed []⟩)
    (fun _ q => by
      by_cases eq : q = question
      · simp only [eq, ite_true]; exact ⟨show 1 ≤ 50 by decide, rfl⟩
      · simp only [eq, ite_false]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) trivial
  · cases no
  · cases eq
    have said : reply mem = other := by simpa using follows.1
    have rule : reply mem = ⟨0, .done []⟩ := run.rules
    exact absurd (rule.symm.trans said) (by decide)

/-- Report at most the gas that was handed over. -/
def capped : View := fun mem =>
  ((talk mem).1, ⟨.returned [cell mem 97], min (reply mem).gas 50⟩)

/-- **Host.** An artifact may rely on the interface. The claim then holds under it. -/
theorem relies_on_host : Holds .exact 1 asker (machine ret capped) where
  real := conversation.real
  sound := by
    intro x _ mem tr o k allowed _ run
    obtain ⟨-, loads, eq, rfl⟩ := shows_iff.mp run
    have h : cell mem 97 = x := by simp [cell, loads (97, x) (.tail _ (.head _))]
    simp only [capped, talk, h] at eq
    cases eq
    have bound : (reply mem).gas ≤ 50 := allowed.1.1
    exact ⟨trivial, _, ⟨⟨rfl, by simp only [Nat.min_eq_left bound, Tree.takes]⟩, rfl⟩, fun _ => rfl⟩
  provable := by
    intro x _ e meets _
    exact ⟨image x (record (e [] question)), _, _, _,
      shows_iff.mpr ⟨fun _ => rfl, image_loads x _, rfl, rfl⟩,
      reply_record (meets [] question), trivial⟩

/-- Two requests in order. -/
def twice (p q : Request) : Code := fun _ => .ask p fun _ => .ask q fun _ => .done ⟨.returned [], 0⟩

/-- **Trace.** Two events in the wrong order. -/
theorem reordered : ¬ Refines host (trees Felt Request Reply Outcome) (trees ..)
    (twice question ⟨8, 50, []⟩) (twice ⟨8, 50, []⟩ question) :=
  Refines.refuse (i := 0) (o := ⟨.returned [], 0⟩)
    (tr := [⟨⟨8, 50, []⟩, ⟨0, .done []⟩⟩, ⟨question, ⟨0, .done []⟩⟩])
    ⟨⟨Nat.zero_le _, rfl⟩, ⟨Nat.zero_le _, rfl⟩, trivial⟩ ⟨rfl, rfl, rfl⟩
    fun h => absurd h.1 (by decide)

/-- **Stuck source.** An ill-typed source refines nothing, not even itself. -/
theorem stuck_source : ¬ Refines host (trees Felt Request Reply Outcome) (trees ..)
    (fun _ => .stuck) (fun _ => .stuck) :=
  fun h => h.source.safe ⟨(0, host.answer 0), host.answer_ok 0⟩ rfl

/-! ## The host contract -/

/-- A reply with more gas than its request, and a garbled reply, are not allowed. -/
theorem host_refuses (x : Felt) (h : Trace Request Reply) :
    ¬ host.ok x h question ⟨51, .failed []⟩ ∧ ¬ host.ok x h question ⟨0, .garbled⟩ :=
  ⟨fun bad => absurd bad.1 (by decide), fun bad => bad.2⟩

/-- The same host without the bound on gas. -/
def generous : Interface Felt Request Reply where
  ok i h q r := host.ok i h q { r with gas := 0 }
  answer := host.answer
  answer_ok _ _ _ := ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Without that bound the artifact of `relies_on_host` is wrong. -/
theorem relies_on_bound : ¬ Correct generous (within fun _ _ => .exact) Outcome.Settled (steps 1)
    (machine ret capped) asker () := by
  intro h
  have body : ({ reply (image 0 (record ⟨51, .done []⟩)) with gas := 0 } : Reply) = ⟨0, .done []⟩ := by
    decide
  have allowed : generous.ok 0 [] question (reply (image 0 (record ⟨51, .done []⟩))) := by
    change host.ok 0 [] question _
    rw [body]
    exact ⟨Nat.zero_le _, rfl⟩
  obtain ⟨-, _, ⟨run, -⟩, -⟩ := h.sound (i := 0) (l := ())
    (tr := (capped (image 0 (record ⟨51, .done []⟩))).1) ⟨allowed, trivial⟩ trivial
    (shows_iff.mpr ⟨fun _ => rfl, image_loads 0 _, rfl, rfl⟩)
  exact absurd (congrArg Outcome.gas run.2) (by decide)

/-- A metered loop: hand over all gas but ten units until less than ten are left. The first
argument unfolds it so many times, and running out of it is divergence. -/
def loop : Nat → Nat → Tree Request Reply Outcome
  | 0, _ => .done ⟨.diverged, 0⟩
  | n + 1, gas =>
    if gas < 10 then .done ⟨.panicked [], gas⟩
    else .ask ⟨7, gas - 10, []⟩ fun r => loop n r.gas

/-- **Gas.** A host that may add gas keeps the loop alive for ever. -/
theorem endless (x : Felt) : ∃ e, generous.Meets x e ∧
    ∀ n h, ((loop n 100).run e h).map (·.2.ending) = some .diverged := by
  refine ⟨fun _ _ => ⟨100, .failed []⟩, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun n => ?_⟩
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    have next := ih (h ++ [⟨⟨7, 100 - 10, []⟩, ⟨100, .failed []⟩⟩])
    simp only [Option.map_eq_some_iff] at next
    obtain ⟨y, run, eq⟩ := next
    simp [loop, Tree.run, run, eq]

/-- With the bound the loop ends against every host. -/
theorem ends {x : Felt} {e : Env Request Reply} (meets : host.Meets x e) : ∀ n h gas, gas < n →
    ((loop n gas).run e h).map (·.2.ending) = some (.panicked [])
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, h, gas, lt => by
    unfold loop
    split
    · rfl
    · have bound : (e h ⟨7, gas - 10, []⟩).gas ≤ gas - 10 := (meets h ⟨7, gas - 10, []⟩).1
      have next := ends meets n (h ++ [⟨⟨7, gas - 10, []⟩, e h ⟨7, gas - 10, []⟩⟩])
        (e h ⟨7, gas - 10, []⟩).gas (by omega)
      simp only [Option.map_eq_some_iff] at next
      obtain ⟨y, run, eq⟩ := next
      simp [Tree.run, run, eq]

/-- **Realizability.** Without a limit on revert data some allowed reply fits in no memory, so
the correct program above could not be certified. -/
theorem unlimited : ¬ Correct (hosted (fun _ _ _ data => data = []) PRIME)
    (within fun _ _ => .exact) Outcome.Settled (steps 1) (machine ret talk) asker () := by
  intro h
  let long : Reply := ⟨0, .failed (List.replicate PRIME 0)⟩
  obtain ⟨mem, tr, o, k, run, follows⟩ := h.provable (i := 0) (l := ()) (e := fun _ _ => long)
    (fun _ _ => ⟨Nat.zero_le _, by simp [long]⟩) trivial
  obtain ⟨-, -, eq, -⟩ := shows_iff.mp run
  cases eq
  have same : (reply mem).answer = .failed (List.replicate PRIME 0) :=
    congrArg Reply.answer follows.1
  simp only [reply] at same
  split at same
  · cases same
  · split at same
    · have size := congrArg List.length (Answer.failed.inj same)
      simp only [List.length_map, List.length_range, List.length_replicate] at size
      exact absurd size (Nat.ne_of_lt (cell mem 232).isLt)
    · cases same

/-! ## Reaching a return -/

/-- A source that always runs out of gas can be refined exactly. Only the printed `Reaches`
fact exposes it. -/
theorem useless : Holds .exact 1 (fun _ => .done ⟨.exhausted, 0⟩)
      (machine ret fun _ => ([], ⟨.exhausted, 0⟩)) ∧
    ¬ Reaches host (trees Felt Request Reply Outcome) (fun _ => .done ⟨.exhausted, 0⟩)
      (fun (_ : Unit) _ => True) (fun o => ∃ data, o.ending = .returned data) := by
  refine ⟨⟨⟨trivial, trivial, ⟨0⟩, fun _ => ⟨(), trivial⟩⟩, ?_, ?_⟩, ?_⟩
  · intro x _ mem tr o k _ _ run
    obtain ⟨-, -, eq, rfl⟩ := shows_iff.mp run
    cases eq
    exact ⟨trivial, _, ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro x _ _ _ _
    exact ⟨image x zero, _, _, _, shows_iff.mpr ⟨fun _ => rfl, image_loads x zero, rfl, rfl⟩,
      trivial⟩
  · intro h
    obtain ⟨i, tr, o, -, -, run, data, eq⟩ := h ()
    cases tr with
    | nil => cases run; cases eq
    | cons => exact run

end HairyCairoSpec.EndToEnd.Controls
