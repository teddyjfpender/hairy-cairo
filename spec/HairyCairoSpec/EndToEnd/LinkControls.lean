import HairyCairoSpec.EndToEnd.Controls
import HairyCairoSpec.EndToEnd.Link

/-!
# Two linked contracts, and why each premise is needed

A caller asks a callee. The callee writes to storage and panics. The caller catches the panic and
returns its data. Both artifacts are executed `ret` instructions whose reader finds one reply in
memory. Both are proved separately, under different interfaces, for every budget of gas. Neither
proof knows about frames, depths or the other contract. The theorems after `certain`
drop one premise of `Correct.link` at a time and refute its conclusion.
-/

namespace HairyCairoSpec.EndToEnd.LinkControls

open HairyCairoSpec.Source HairyCairoSpec.Casm Controls

/-! ## Contracts that make one request -/

/-- A contract that makes one request and turns the reply into an outcome. -/
structure Single where
  /-- The request. -/
  request : Request
  /-- The outcome. -/
  finish : Reply → Outcome

/-- The outcome with too little gas to start. -/
def poor (g : Nat) : Outcome := ⟨.refused [], g⟩

/-- Its source meaning. A budget of less than 50 units is refused. -/
def Single.tree (p : Single) : Nat → Tree Request Reply Outcome := fun g =>
  if g < 50 then .done (poor g) else .ask p.request fun r => .done (p.finish r)

/-- Its artifact: one `ret`, with the reply in unconstrained memory. -/
def Single.machine (p : Single) :
    Platform Unit Nat Request Reply Outcome (Usage Unit) Unit where
  admissible _ := True
  refuses _ g := if g < 50 then some (poor g, fun _ => 0) else none
  fits _ _ _ := True
  start _ _ _ := ⟨1, 100, 100⟩
  cells _ _ _ := cells ret 0
  halt _ := 200
  rules _ _ _ _ _ _ := True
  read _ _ _ mem n _ := ([⟨p.request, reply mem⟩], p.finish (reply mem), fun _ => n)

/-- Behaviour of a contract that makes the request of `p`, with budget `g`. -/
def Single.Does (p : Single) (g : Nat) (t : Trace Request Reply) (o : Outcome)
    (k : Usage Unit) : Prop :=
  if g < 50 then t = [] ∧ o = poor g ∧ k = fun _ => 0
  else ∃ r, t = [⟨p.request, r⟩] ∧ o = p.finish r ∧ k = fun _ => 1

/-- One step for a run that starts, none for a refused one. -/
def single : Meter (trees Nat Request Reply Outcome) (Usage Unit) where
  cost p g t o k := (p g).takes t o ∧ k = fun _ => if g < 50 then 0 else 1
  exact := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem Single.source {p : Single} {g : Nat} {t : Trace Request Reply} {o : Outcome}
    {k : Usage Unit} : single.cost p.tree g t o k ↔ p.Does g t o k := by
  simp only [single, Single.tree, Single.Does]
  split
  · cases t <;> simp [Tree.takes]
  · match t with
    | [] => simp [Tree.takes]
    | [⟨q, r⟩] => simp only [Tree.takes, List.cons.injEq, Event.mk.injEq, and_true]; grind
    | _ :: _ :: _ => simp [Tree.takes]

/-- Everything any prover can show for the artifact. -/
theorem Single.target {p : Single} {g : Nat} {mem : Memory} {t : Trace Request Reply}
    {o : Outcome} {k : Usage Unit} (h : Shows p.machine () g () mem t o k) : p.Does g t o k := by
  unfold Single.Does
  cases h with
  | refused eq =>
    simp only [Single.machine] at eq
    split at eq
    · cases eq
      simp [*]
    · cases eq
  | ran no run eq =>
    simp only [Single.machine] at no
    split at no
    · cases no
    obtain ⟨rfl, -⟩ := only run.loaded run.run run.halted
    cases eq
    simp [*]

/-- The exact step count, as the only counter. -/
abbrev same (I : Type) : I → Usage Unit → Usage Unit → Prop := within fun _ _ => .exact

/-- **Contracts one by one.** The artifact of `q` implements the source `p`, if both make the same
request and finish alike on every reply that the interface allows. -/
theorem Single.correct {A : Interface Nat Request Reply} {p q : Single}
    (asks : q.request = p.request) (short : ∀ i h r, A.ok i h p.request r → Short r)
    (alike : ∀ i h r, A.ok i h p.request r → q.finish r = p.finish r)
    (settled : ∀ i h r, A.ok i h p.request r → (p.finish r).Settled) :
    Correct A (same Nat) Outcome.Settled single q.machine p.tree () where
  real := ⟨trivial, trivial, ⟨0⟩, fun _ => ⟨(), trivial⟩⟩
  sound := by
    intro i _ mem t o k c _ run
    have does : p.Does i t o k ∧ o.Settled := by
      have d := Single.target run
      unfold Single.Does at d ⊢
      split at d
      · obtain ⟨rfl, rfl, rfl⟩ := d
        exact ⟨by simp [*], trivial⟩
      · obtain ⟨r, rfl, rfl, rfl⟩ := d
        rw [asks] at c ⊢
        rw [alike _ _ _ c.1]
        exact ⟨by simp [*], settled _ _ _ c.1⟩
    exact ⟨does.2, k, Single.source.mpr does.1, within_refl _ _ _⟩
  provable := by
    intro i _ e meets _
    by_cases low : i < 50
    · exact ⟨fun _ => none, [], _, _, .refused (by simp only [Single.machine, low, ite_true]; rfl),
        trivial⟩
    · refine ⟨image 0 (record (e [] q.request)), _, _, _,
        .ran (n := 1) (t := ⟨200, 100, 100⟩) (by simp [Single.machine, low])
          ⟨fun _ => rfl, image_loads 0 _, .step (by decide : (1 : Nat) ≠ 200)
            (step (image_loads 0 _)) (.done _), rfl, trivial⟩ rfl, ?_, trivial⟩
      exact reply_record (short i [] _ (asks ▸ meets [] q.request))

/-! ## The two contracts and their host -/

/-- A frame: which contract runs, how deep calls may still nest, and its budget. -/
structure Frame where
  /-- The callee, or the caller. -/
  callee : Bool
  /-- Calls that may still nest. -/
  depth : Nat
  /-- Gas handed over by whoever started the frame. -/
  gas : Nat

/-- The class of a frame, and what its contract is given: the budget. -/
abbrev who (i : Frame) : Bool := i.callee

/-- See `who`. -/
abbrev budget (i : Frame) : Nat := i.gas

/-- Give away 50 units with a call, and return what came back: `[1]`, or 0 and the revert data. -/
def caller : Single where
  request := ⟨7, 50, []⟩
  finish r := ⟨match r.answer with
    | .done _ => .returned [1]
    | .failed e => .returned (0 :: e)
    | .garbled => .malformed, r.gas⟩

/-- Write 9 to storage and panic. -/
def callee : Single := ⟨⟨9, 40, [[9]]⟩, fun r => ⟨.panicked [42], r.gas⟩⟩

/-- Every request may fail, with at most eight words. -/
def wary : Interface Nat Request Reply := hosted (fun _ _ _ data => data = []) 8

/-- Requests with this selector succeed. Nothing is promised about any other request. -/
def sure (selector : Felt) : Interface Nat Request Reply where
  ok _ _ q r := q.selector = selector → r.gas ≤ q.gas ∧ r.answer = .done []
  answer _ _ q := ⟨q.gas, .done []⟩
  answer_ok _ _ q := fun _ => ⟨Nat.le_refl q.gas, rfl⟩

/-- The caller expects failures. The callee relies on its write. -/
def terms : Bool → Interface Nat Request Reply
  | false => wary
  | true => sure 9

/-- The word that Cairo 2.22.0 appends to the panic data of a callee, `ENTRYPOINT_FAILED`. -/
def failure : Felt := 0x454e545259504f494e545f4641494c4544

/-- The world is one storage cell. Selector 9 writes it and selector 7 starts the callee. The rule
for failed frames is a parameter. -/
def hostWith (commit : Frame → Felt → Felt → Outcome → Felt) :
    Host Frame Request Reply Outcome Felt where
  child i w q := if q.selector = 7 ∧ 0 < i.depth then some (⟨true, i.depth - 1, q.gas⟩, w) else none
  serve _ w q := if q.selector = 9 then (⟨q.gas, .done []⟩, q.args.flatten.headD 0)
    else (⟨q.gas, .failed []⟩, w)
  reply _ _ o := ⟨o.gas, match o.ending with
    | .returned _ => .done []
    | .panicked data => .failed (data ++ [failure])
    | _ => .failed [failure]⟩
  commit := commit

/-- Only a frame that returns keeps its writes. -/
def rollback (_ : Frame) (w w' : Felt) (o : Outcome) : Felt := match o.ending with
  | .returned _ => w'
  | _ => w

/-- The host of the example. -/
abbrev chain : Host Frame Request Reply Outcome Felt := hostWith rollback

/-- Calls get less deep. -/
theorem less {commit : Frame → Felt → Felt → Outcome → Felt} {i j : Frame} {w u : Felt}
    {q : Request} (h : (hostWith commit).child i w q = some (j, u)) :
    j.depth < i.depth := by
  simp only [hostWith] at h
  split at h
  · cases h
    change i.depth - 1 < i.depth
    omega
  · cases h

/-- A pair of contracts by class. -/
def pair (p q : Single) : Bool → Single
  | false => p
  | true => q

/-- The linked claim for a pair of sources and a pair of artifacts, with exact total steps. -/
abbrev Joint (H : Host Frame Request Reply Outcome Felt) (p q : Bool → Single) : Prop :=
  Linked H (.counts Unit) (same Unit ()) Outcome.Settled who budget (fun _ => single)
    (fun j => (q j).machine) (fun j => (p j).tree) (fun _ => ())

/-- Costs of the source frames. -/
abbrev sources (p : Bool → Single) : Frames Frame Request Reply Outcome (Usage Unit) :=
  costs who budget (fun _ => single) fun j => (p j).tree

theorem caller_correct : Correct wary (same Nat) Outcome.Settled single caller.machine
    caller.tree () :=
  Single.correct rfl (fun _ _ _ ok => ok) (fun _ _ _ _ => rfl) fun _ _ r ok => by
    obtain ⟨_, answer⟩ := r
    cases answer with
    | garbled => exact ok.2.elim
    | _ => trivial

theorem callee_correct : Correct (sure 9) (same Nat) Outcome.Settled single callee.machine
    callee.tree () := by
  refine Single.correct rfl (fun _ _ r ok => ?_) (fun _ _ _ _ => rfl) fun _ _ _ _ => trivial
  obtain ⟨_, _⟩ := r
  obtain ⟨gas, rfl⟩ := ok rfl
  exact ⟨Nat.le_trans gas (by decide), rfl⟩

/-- The obligations about the source contracts, each on its own: a frame never returns more gas
than it got, and its panic data is short. The rule for `commit` plays no part. -/
theorem contracts (commit : Frame → Felt → Felt → Outcome → Felt) :
    Contracts (route terms who budget) (hostWith commit) (sources (pair caller callee))
      (fun _ _ _ _ => True)
      fun i _ o _ => o.gas ≤ i.gas ∧ ∀ data, o.ending = .panicked data → data.length ≤ 7 where
  start _ _ := trivial
  serve := by
    rintro ⟨_ | _, _, _⟩ _ _ w q - _ <;> refine ⟨?_, trivial⟩ <;> simp only [hostWith]
    · split
      · exact ⟨Nat.le_refl _, rfl⟩
      · exact ⟨Nat.le_refl _, Nat.zero_le _⟩
    · intro eq
      simp [eq]
  call := by
    rintro ⟨_ | _, _, _⟩ _ _ w q j _ o _ - to ⟨gas, short⟩ <;> refine ⟨?_, trivial⟩ <;>
      simp only [hostWith] at to ⊢ <;> split at to <;> cases to
    · refine ⟨gas, ?_⟩
      cases eq : o.ending with
      | returned => rfl
      | panicked data => simpa using short data eq
      | _ => exact (by decide : 1 ≤ 8)
    · rename_i is
      intro eq
      exact absurd (is.1.symm.trans eq) (by decide)
  frame := by
    rintro ⟨who, _, gas⟩ _ t o _ k c run -
    have d := Single.source.mp run
    unfold Single.Does at d
    split at d
    · obtain ⟨-, rfl, -⟩ := d
      exact ⟨Nat.le_refl _, nofun⟩
    · rename_i rich
      replace rich : 50 ≤ gas := Nat.not_lt.mp rich
      obtain ⟨r, rfl, rfl, -⟩ := d
      cases who with
      | false =>
        have bound : r.gas ≤ 50 := c.1.1
        refine ⟨Nat.le_trans bound rich, fun data eq => ?_⟩
        simp only [pair, caller] at eq
        split at eq <;> cases eq
      | true =>
        have bound : r.gas ≤ 40 := (c.1 rfl).1
        exact ⟨by simp only [pair, callee]; omega, fun data eq => by cases eq; decide⟩

theorem world : Nonempty (Frame × Felt) := ⟨⟨false, 0, 0⟩, 0⟩

/-- All premises of the theorem except those about the contracts and their interfaces. -/
theorem join {A : Bool → Interface Nat Request Reply} {p q : Bool → Single}
    (commit : Frame → Felt → Felt → Outcome → Felt)
    (each : ∀ j, Correct (A j) (same Nat) Outcome.Settled single (q j).machine (p j).tree ())
    (closed : Closed (route A who budget) (hostWith commit) (.counts Unit) (sources p)) :
    Joint (hostWith commit) p q :=
  Correct.link world each closed (measure Frame.depth).wf (fun h => less h)
    (fun h => h) (within_refl _ () _) (within_total fun _ => .exact).2

theorem each (j : Bool) : Correct (terms j) (same Nat) Outcome.Settled single
    (pair caller callee j).machine (pair caller callee j).tree () := by
  cases j
  · exact caller_correct
  · exact callee_correct

/-- **Positive.** Two separate claims, under two interfaces, give the claim about the system. -/
theorem linked : Joint chain (pair caller callee) (pair caller callee) :=
  join rollback each (contracts _).closed

/-- The composable form, from the same receipts, each with a prover of its own. -/
theorem linked_receipts : ∃ w : Bool → Prover Unit Nat Request Reply Unit,
    Preserves (link who budget (fun _ => trees Nat Request Reply Outcome) terms chain)
      (link who budget (fun j => (pair caller callee j).machine.component (w j)) terms chain)
      (fun j => (pair caller callee j).tree) (fun _ => ()) := by
  refine EndToEnd.link (rel := fun _ => same Nat) (fine := Outcome.Settled)
    (src := fun _ => single) world (fun j => (each j).endToEnd ?_ fun _ _ _ => trees_unique)
    ?_ (measure Frame.depth).wf (fun h => less h)
  · refine trees_defined ⟨0⟩ fun i e _ => ?_
    unfold Single.tree
    split <;> rfl
  · intro i w t w' n p
    obtain ⟨_, q, -⟩ := Play.map (ok := fun _ _ => True) (tot := fun _ _ => True)
      (T' := .counts Unit) (g := sources (pair caller callee)) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ x => ⟨_, ⟨x, rfl⟩, trivial⟩) trivial (fun _ _ => trivial) p
    exact (contracts _).closed _ _ _ _ _ q

/-! ## The run in full -/

/-- The caller, with 100 units of gas and one call allowed. -/
def top : Frame := ⟨false, 1, 100⟩

section Run

variable {f : Frames Frame Request Reply Outcome (Usage Unit)} {p : Bool → Single}
  {commit : Frame → Felt → Felt → Outcome → Felt} {w w' : Felt} {o : Outcome} {k : Usage Unit}

/-- The callee's frame, if its budget is `g`. -/
def below (g : Nat) : Frame := ⟨true, 0, g⟩

/-- The only linked run, for any two contracts of which the first calls and the second writes. -/
theorem outcome (does : ∀ i t o k, f i t o k → (p i.callee).Does i.gas t o k)
    {g : Nat} (rich : 50 ≤ g) (calls : (p false).request = ⟨7, g, []⟩)
    (writes : (p true).request = ⟨9, 40, [[9]]⟩)
    (run : Runs (hostWith commit) (.counts Unit) f top w o w' k) :
    let low := (p true).finish ⟨40, .done []⟩
    o = (p false).finish ((hostWith commit).reply top (p false).request low) ∧
      w' = commit top w (commit (below g) w 9 low) o ∧ k = fun _ => 2 := by
  intro low
  cases run with
  | run own play =>
    obtain ⟨r, rfl, rfl, rfl⟩ : ∃ r, _ := by
      simpa only [Single.Does, top, show ¬ 100 < 50 by decide, ite_false] using does _ _ _ _ own
    simp only [calls] at play ⊢
    cases play with
    | serve no => simp [hostWith, top] at no
    | call to inner rest =>
      cases rest
      obtain ⟨rfl, rfl⟩ : below g = _ ∧ w = _ := by simpa [hostWith, top, below] using to
      cases inner with
      | run own' play' =>
        obtain ⟨r, rfl, rfl, rfl⟩ : ∃ r, _ := by
          simpa only [Single.Does, below, Nat.not_lt.mpr rich, ite_false] using does _ _ _ _ own'
        simp only [writes] at play' ⊢
        cases play' with
        | call no => simp [hostWith, below] at no
        | serve _ rest => cases rest; exact ⟨rfl, rfl, rfl⟩

end Run

/-- Frames of the artifacts, at any allowed placement. -/
abbrev artifacts (q : Bool → Single) : Frames Frame Request Reply Outcome (Usage Unit) :=
  shown who budget (fun j => (q j).machine) (fun _ => ())
    (allowed who budget (fun j => (q j).machine) fun _ => ())

theorem sources_do {p : Bool → Single} (i t o k) (h : sources p i t o k) :
    (p i.callee).Does i.gas t o k := Single.source.mp h

theorem artifacts_do {q : Bool → Single} (i t o k) (h : artifacts q i t o k) :
    (q i.callee).Does i.gas t o k := h.elim fun _ x => x.elim fun _ run => Single.target run.2

/-- **What the linked artifacts do.** Whatever the provers of both frames choose, the caller returns
the callee's panic data with the word of the host, 40 units of gas are left, the callee's write
is undone, and both frames together take two steps. Such a run exists. -/
theorem certain :
    (∃ o w' k, Runs chain (.counts Unit) (artifacts (pair caller callee)) top 5 o w' k) ∧
    ∀ {o w' k}, Runs chain (.counts Unit) (artifacts (pair caller callee)) top 5 o w' k →
      o = ⟨.returned [0, 42, failure], 40⟩ ∧ w' = 5 ∧ k = fun _ => 2 :=
  ⟨linked.run top 5, fun run => by
    obtain ⟨rfl, rfl, rfl⟩ := outcome (commit := rollback) artifacts_do (by decide) rfl rfl run
    exact ⟨rfl, rfl, rfl⟩⟩

/-! ## Each premise is needed -/

/-- Where the claim holds, every linked run of the artifacts is one of the sources. -/
theorem Linked.agree {H : Host Frame Request Reply Outcome Felt} {p q : Bool → Single}
    (h : Joint H p q) : ∃ o w' k n, Runs H (.counts Unit) (artifacts q) top 5 o w' k ∧
      Runs H (.counts Unit) (sources p) top 5 o w' n := by
  obtain ⟨o, w', k, run⟩ := h.run top 5
  obtain ⟨-, n, run', -⟩ := h.sound run
  exact ⟨o, w', k, n, run, run'⟩

/-- Ignores the failure of its callee. -/
def careless : Single := ⟨caller.request, fun r => ⟨.returned [1], r.gas⟩⟩

/-- `terms`, except that the caller expects success. -/
def trusting : Bool → Interface Nat Request Reply
  | false => sure 7
  | true => sure 9

/-- **`Closed`, failures.** Under an interface that promises successful calls, the careless artifact
is correct for `caller`, and so is the callee. The linked claim is false, so `Closed` must be. -/
theorem needs_closed :
    Correct (sure 7) (same Nat) Outcome.Settled single careless.machine caller.tree () ∧
    ¬ Joint chain (pair caller callee) (pair careless callee) ∧
    ¬ Closed (route trusting who budget) chain
      (.counts Unit) (sources (pair caller callee)) := by
  have alone : Correct (sure 7) (same Nat) Outcome.Settled single careless.machine
      caller.tree () := by
    refine Single.correct rfl (fun _ _ r ok => ?_) (fun _ _ r ok => ?_) fun _ _ r ok => ?_ <;>
      obtain ⟨_, _⟩ := r <;> obtain ⟨gas, rfl⟩ := ok rfl
    · exact ⟨gas, rfl⟩
    · rfl
    · trivial
  have wrong : ¬ Joint chain (pair caller callee) (pair careless callee) := by
    intro h
    obtain ⟨o, _, _, _, x, y⟩ := Linked.agree h
    have x := (outcome (commit := rollback) artifacts_do (by decide) rfl rfl x).1
    have y := (outcome (commit := rollback) sources_do (by decide) rfl rfl y).1
    exact absurd (x.symm.trans y) (by decide)
  refine ⟨alone, wrong, fun closed => wrong (join (A := trusting) rollback (fun j => ?_) closed)⟩
  cases j
  · exact alone
  · exact callee_correct

/-- Returns more gas than it was given. -/
def minting : Single := ⟨callee.request, fun _ => ⟨.returned [], 60⟩⟩

/-- Returns at most the gas it gave away. The two agree on every allowed reply. -/
def bounded : Single := ⟨caller.request, fun r => ⟨(caller.finish r).ending, min r.gas 50⟩⟩

/-- **`Closed`, gas.** Both contracts are correct one by one. The callee breaks the gas clause of
the caller's interface, and the linked claim is false. -/
theorem needs_gas_bound :
    Correct wary (same Nat) Outcome.Settled single bounded.machine caller.tree () ∧
    Correct (sure 9) (same Nat) Outcome.Settled single minting.machine minting.tree () ∧
    ¬ Joint chain (pair caller minting) (pair bounded minting) := by
  refine ⟨Single.correct rfl (fun _ _ _ ok => ok) (fun _ _ r ok => ?_) fun _ _ r ok => ?_,
    Single.correct rfl (fun _ _ r ok => ?_) (fun _ _ _ _ => rfl) fun _ _ _ _ => trivial,
    fun h => ?_⟩
  · have : r.gas ≤ 50 := ok.1
    simp [bounded, caller, Nat.min_eq_left this]
  · exact (caller_correct.sound (i := 100) (l := ()) (mem := image 0 (record r)) (k := fun _ => 1)
      (tr := [⟨caller.request, r⟩]) ⟨ok, trivial⟩ trivial (by
        refine .ran (n := 1) (t := ⟨200, 100, 100⟩) rfl ⟨fun _ => rfl, image_loads 0 _,
          .step (by decide : (1 : Nat) ≠ 200) (step (image_loads 0 _)) (.done _), rfl, trivial⟩ ?_
        simp only [Single.machine, reply_record (x := 0) (show Short r from ok)])).1
  · obtain ⟨_, _⟩ := r
    obtain ⟨gas, rfl⟩ := ok rfl
    exact ⟨Nat.le_trans gas (by decide), rfl⟩
  · obtain ⟨o, _, _, _, x, y⟩ := Linked.agree h
    have x := (outcome (commit := rollback) artifacts_do (by decide) rfl rfl x).1
    have y := (outcome (commit := rollback) sources_do (by decide) rfl rfl y).1
    exact absurd (x.symm.trans y) (by decide)

/-- Hands over one unit of gas less. -/
def stingy : Single := { caller with request := ⟨7, 49, []⟩ }

/-- **Exact gas.** The artifact differs from its source only in the gas of its request, which a
looser observation could forget. The callee branches on its budget, so the linked claim is
false. -/
theorem needs_exact_gas :
    (∀ {i mem t o k}, Shows stingy.machine () i () mem t o k → ∃ t', caller.Does i t' o k ∧
      t'.map (fun x => ({ x.request with gas := 0 }, x.response)) =
        t.map (fun x => ({ x.request with gas := 0 }, x.response))) ∧
    ¬ Joint chain (pair caller callee) (pair stingy callee) := by
  refine ⟨fun {i mem t o k} run => ?_, fun h => ?_⟩
  · have d := Single.target run
    unfold Single.Does at d ⊢
    split at d
    · exact ⟨t, by simp [*], rfl⟩
    · obtain ⟨r, rfl, rfl, rfl⟩ := d
      exact ⟨[⟨caller.request, r⟩], by simp [*, stingy], rfl⟩
  · obtain ⟨o, _, _, _, x, y⟩ := Linked.agree h
    have eq := (outcome (commit := rollback) sources_do (by decide) rfl rfl y).1
    clear y
    cases x with
    | run own play =>
      obtain ⟨r, rfl, rfl, -⟩ : ∃ r, _ := artifacts_do _ _ _ _ own
      cases play with
      | serve no => exact absurd no (by decide)
      | call to inner rest =>
        cases to
        cases inner with
        | run own' _ =>
          obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := artifacts_do _ _ _ _ own'
          exact absurd (congrArg Outcome.ending eq) (by decide)

/-- A callee whose artifact has no accepted run. -/
def dead : (j : Bool) → Platform Unit Nat Request Reply Outcome (Usage Unit) Unit
  | false => caller.machine
  | true => { callee.machine with rules := fun _ _ _ _ _ _ => False }

/-- **Defined callees.** The callee shows nothing wrong, because it shows nothing. A caller that is
correct by itself then has no accepted run either. -/
theorem needs_live_callee :
    (∀ {i mem t o k}, Shows (dead true) () i () mem t o k → callee.Does i t o k) ∧
    ¬ Linked chain (.counts Unit) (same Unit ()) Outcome.Settled who budget (fun _ => single) dead
      (fun j => (pair caller callee j).tree) (fun _ => ()) := by
  refine ⟨fun run => ?_, fun h => ?_⟩
  · cases run with
    | refused no => exact Single.target (mem := fun _ => none) (.refused no)
    | ran _ run _ => exact run.rules.elim
  · obtain ⟨o, w', k, run⟩ := h.run top 5
    cases run with
    | run own play =>
      obtain ⟨_, _, _, own⟩ := own
      obtain ⟨r, rfl, -, -⟩ : ∃ r, _ := Single.target (p := caller) own
      cases play with
      | serve no => exact absurd no (by decide)
      | call to inner _ =>
        cases to
        cases inner with
        | run own' _ =>
          obtain ⟨_, _, _, no | ⟨_, run, _⟩⟩ := own'
          · cases no
          · exact run.rules

/-- Every request starts the other contract, without any limit. -/
def forever : Host Frame Request Reply Outcome Felt :=
  { hostWith rollback with child := fun i w _ => some (⟨!i.callee, i.depth, 100⟩, w) }

section Nesting

variable {f : Frames Frame Request Reply Outcome (Usage Unit)}

mutual
/-- Two contracts that call each other have no run. -/
theorem no_end (does : ∀ i t o k, f i t o k → caller.Does i.gas t o k) {i : Frame} {w w' : Felt}
    {o : Outcome} {k : Usage Unit} (rich : ¬ i.gas < 50) :
    ¬ Runs forever (.counts Unit) f i w o w' k
  | .run own play => by
    have d := does _ _ _ _ own
    simp only [Single.Does, rich, ite_false] at d
    obtain ⟨_, eq, -, -⟩ := d
    exact no_answer does (by simp [eq]) play

/-- No request is ever answered. -/
theorem no_answer (does : ∀ i t o k, f i t o k → caller.Does i.gas t o k) {i : Frame} {w w' : Felt}
    {t : Trace Request Reply} {n : Usage Unit} (some : t ≠ []) :
    ¬ Play forever (.counts Unit) f i w t w' n
  | .nil => some rfl
  | .serve no _ => nomatch no
  | .call to inner _ => by
    refine no_end does ?_ inner
    cases to
    exact (by decide : ¬ 100 < 50)
end

end Nesting

/-- **Nesting.** Two copies of the caller call each other for ever. Both are correct and `Closed`
holds, but no run ends. Only the decreasing measure is missing. -/
theorem needs_measure :
    (∀ j, Correct wary (same Nat) Outcome.Settled single (pair caller caller j).machine
      (pair caller caller j).tree ()) ∧
    Closed (route (fun _ => wary) who budget) forever (.counts Unit)
      (sources (pair caller caller)) ∧
    ¬ Joint forever (pair caller caller) (pair caller caller) := by
  have both : ∀ j, pair caller caller j = caller := fun j => by cases j <;> rfl
  refine ⟨fun j => by cases j <;> exact caller_correct, ?_, fun h => ?_⟩
  · intro i w t w' n play
    cases t with
    | nil => trivial
    | cons => exact (no_answer (fun _ _ _ _ h => both _ ▸ sources_do _ _ _ _ h) (by simp) play).elim
  · obtain ⟨_, _, _, run⟩ := h.run top 5
    exact no_end (fun _ _ _ _ h => both _ ▸ artifacts_do _ _ _ _ h) (by decide) run

/-- **Host model.** With a host that keeps the writes of failed frames the linked claim still holds,
because both sides use the same host, and the final storage is wrong. No premise catches this. The
host has to be reviewed and tested. -/
theorem trusts_commit : Joint (hostWith fun _ _ w' _ => w') (pair caller callee)
      (pair caller callee) ∧
    ∀ {o w' k}, Runs (hostWith fun _ _ w' _ => w') (.counts Unit)
      (artifacts (pair caller callee)) top 5 o w' k → w' = 9 :=
  ⟨join _ each (contracts _).closed,
    fun run => (outcome (commit := fun _ _ w' _ => w') artifacts_do (by decide) rfl rfl run).2.1⟩

/-! ## Re-entrant calls -/

/-- Write 9. -/
def write : Request := ⟨9, 0, [[9]]⟩

/-- Read storage. -/
def look : Request := ⟨8, 0, []⟩

/-- Call the second entry point. -/
def again : Request := ⟨7, 0, []⟩

/-- One contract with two entry points. The first reads storage, makes a call and reads again. The
second writes 9. -/
def visitor (i : Frame) : Tree Request Reply Outcome :=
  if i.callee then .ask write fun _ => .done ⟨.returned [], 0⟩
  else .ask look fun a => .ask again fun _ => .ask look fun b =>
    .done ⟨if a = b then .returned [] else .panicked [1], 0⟩

/-- Its frames. -/
def visits : Frames Frame Request Reply Outcome Unit := fun i t o _ => (visitor i).takes t o

/-- `chain` with a read under selector 8. -/
def store : Host Frame Request Reply Outcome Felt :=
  { hostWith rollback with serve := fun i w q =>
      if q.selector = 8 then (⟨q.gas, .done [[w]]⟩, w) else chain.serve i w q }

/-- A tempting promise: two reads in one frame agree. The frame does not write in between. -/
def stable : Interface Frame Request Reply where
  ok _ h q r := q.selector = 8 → ∀ x, h.find? (fun x => x.request = q) = some x → x.response = r
  answer _ h q := ((h.find? fun x => x.request = q).map (·.response)).getD ⟨0, .done []⟩
  answer_ok _ h q := fun _ x eq => by simp [eq]

/-- **Re-entrancy.** The call comes back into the contract and changes what it reads next. The run
exists, so the promise is not one that this host keeps. -/
theorem reentrant : (∃ w' k, Runs store .unit visits ⟨false, 1, 0⟩ 5 ⟨.panicked [1], 0⟩ w' k) ∧
    ¬ Closed stable store .unit visits := by
  have writes : visits ⟨true, 0, 0⟩ [⟨write, ⟨0, .done []⟩⟩] ⟨.returned [], 0⟩ () :=
    ⟨rfl, rfl⟩
  have inner : Runs store .unit visits ⟨true, 0, 0⟩ 5 ⟨.returned [], 0⟩ 9 () :=
    .run (n := ()) writes (.serve (q := write) (by decide) .nil)
  have play : Play store .unit visits ⟨false, 1, 0⟩ 5
      [⟨look, ⟨0, .done [[5]]⟩⟩, ⟨again, ⟨0, .done []⟩⟩, ⟨look, ⟨0, .done [[9]]⟩⟩]
      9 () :=
    .serve (q := look) (by decide) (.call (q := again) (k := ()) (n := ()) rfl inner
      (.serve (q := look) (by decide) .nil))
  have own : visits ⟨false, 1, 0⟩ [⟨look, ⟨0, .done [[5]]⟩⟩, ⟨again, ⟨0, .done []⟩⟩,
      ⟨look, ⟨0, .done [[9]]⟩⟩] ⟨.panicked [1], 0⟩ () := ⟨rfl, rfl, rfl,
        (by decide : (⟨.panicked [1], 0⟩ : Outcome) = ⟨if (⟨0, .done [[5]]⟩ : Reply) =
          ⟨0, .done [[9]]⟩ then .returned [] else .panicked [1], 0⟩)⟩
  refine ⟨⟨_, _, .run own play⟩, fun closed => ?_⟩
  have := (closed _ _ _ _ _ play).2.2.1 rfl _ rfl
  exact absurd this (by decide)

/-! ## Deployment -/

/-- A deployer asks for a deployment. The constructor calls the new contract back, which the host
answers by looking the address up in the world. The constructor reports what it was told. -/
def deployment (i : Frame) : Tree Request Reply Outcome :=
  if i.callee then .ask look fun r => .done ⟨match r.answer with
    | .done _ => .returned []
    | _ => .panicked [1], 0⟩
  else .ask again fun r => .done ⟨match r.answer with
    | .done _ => .returned []
    | _ => .panicked [2], 0⟩

/-- The world says whether the one address exists, and a failure removes it. `early`
is what the constructor's world says. -/
def deployer (early : Bool) : Host Frame Request Reply Outcome Bool where
  child i _ q := if q.selector = 7 ∧ 0 < i.depth then some (⟨true, 0, 0⟩, early) else none
  serve _ w _ := (⟨0, if w then .done [] else .failed []⟩, w)
  reply _ _ o := ⟨0, match o.ending with
    | .returned _ => .done []
    | _ => .failed []⟩
  commit _ _ w' o := match o.ending with
    | .returned _ => w'
    | _ => false

/-- **Deployment.** The runner of 2.22.0 registers the address before the constructor runs. With
that rule every deployment here succeeds and the address stays. A host that starts the constructor
in the caller's world makes every one fail. `child` can say which. -/
theorem deploys {early : Bool} {o : Outcome} {w' : Bool} {k : Unit}
    (h : Runs (deployer early) .unit (fun i t o _ => (deployment i).takes t o) ⟨false, 1, 0⟩ false
      o w' k) : o = ⟨if early then .returned [] else .panicked [2], 0⟩ ∧ w' = early := by
  cases h with
  | run own play =>
    cases play with
    | nil => exact own.elim
    | serve no =>
      obtain ⟨rfl, -⟩ := own
      exact absurd no (by simp [deployer, again])
    | call to inner rest =>
      obtain ⟨rfl, own⟩ := own
      cases to
      cases inner with
      | run own' play' =>
        cases play' with
        | nil => exact own'.elim
        | call no => exact absurd no (by simp [deployer])
        | serve _ rest' =>
          obtain ⟨rfl, own'⟩ := own'
          cases rest' with
          | nil =>
            cases rest with
            | nil => cases early <;> cases own' <;> cases own <;> exact ⟨rfl, rfl⟩
            | serve | call => exact own.elim
          | serve | call => exact own'.elim

end HairyCairoSpec.EndToEnd.LinkControls
