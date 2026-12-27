import HairyCairoSpec.Improve.Alike
import HairyCairoSpec.Improve.Carry
import HairyCairoSpec.Improve.Laws
import HairyCairoSpec.Improve.Reach
import HairyCairoSpec.Improve.Rules

/-!
# An example of carried properties, and four that do not carry

The contract is a switch, written by hand as a small model and not compiled. Its entry point `close` withdraws gas, writes 1 to the address 9 of the storage, and
returns. If the write fails it panics with 1, and without gas for the start it panics with 2. The old program computes a constant
that it never uses. The new one does not, and it withdraws 70 in place of 100.

Three properties are proved about the old program alone. `Cheaper.carry` and the others give them for the new one:

* `carried_cost`: a call costs at most 120 (`Rising`), up to where the old program lacks gas;
* `carried_writes`: the only thing that a call asks for is to write 1 to address 9 (`GasBlind`), always;
* `stays_closed`: once the storage holds 1, it does after every history of calls.

The last part has true properties of the old program that are false for the new one: an exact amount of gas, the
exact gas of a request, a property that ends where the old program lacks gas, and a property that holds only for
the answers that the host gives at the gas of the old program.
-/

namespace HairyCairoSpec.Improve.CarryControls

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Listing Row Lts)

/-! ## The contract -/

private def decl : Nat → Option Decl
  | 0 => some (.known .withdraw)
  | 1 => some (.syscall [2, 2])
  | 2 => some (.known (.const (.word 0)))
  | 3 => some (.known (.const (.word 1)))
  | 4 => some (.known (.const (.word 2)))
  | 5 => some (.known .drop)
  | _ => none

/-- `close` as it was written. -/
def before : Listing where
  funcs := #[(0, [0, 1])]
  rows := #[
    .op 0 0 [0, 1] [(1, [2, 3]), (7, [2, 3])],
    .op 2 1 [] [(2, [7])],
    .op 5 2 [7] [(3, [])],
    .op 1 3 [2, 3] [(4, [4, 5]), (6, [4, 5])],
    .op 2 4 [] [(5, [6])],
    .ret [4, 5, 6],
    .op 3 6 [] [(5, [6])],
    .op 4 7 [] [(8, [6])],
    .ret [2, 3, 6]]

/-- `close` after the optimization. -/
def after : Listing where
  funcs := #[(0, [0, 1])]
  rows := #[
    .op 0 0 [0, 1] [(1, [2, 3]), (5, [2, 3])],
    .op 1 1 [2, 3] [(2, [4, 5]), (4, [4, 5])],
    .op 2 2 [] [(3, [6])],
    .ret [4, 5, 6],
    .op 3 4 [] [(3, [6])],
    .op 4 5 [] [(6, [6])],
    .ret [2, 3, 6]]

/-- The withdrawal at statement 0. -/
def charge (n : Nat) : Tariff := ⟨fun i => if i = 0 then n else 0, fun _ => []⟩

/-- The request of a call: write 1 to the address 9 of the domain 0. -/
def write : Felt × List (List Felt) := (1, [[0], [9], [1]])

/-- The system call. The other operations are known. -/
private def others : Others where
  accept _ _ _ _ := False
  run _ _ := none
  sound := nofun
  apply _ _ := none
  earned _ _ := 0
  request _ _ := some write
  reply _ _
    | .done _ => some (0, [.token, .token])
    | .failed _ => some (1, [.token, .token])
    | .garbled => none

private theorem shaped : others.Shaped decl := by
  intro lib widths h vs a _ fine
  match lib, h with
  | 0, h | 2, h | 3, h | 4, h | 5, h | _ + 6, h => cases h
  | 1, h =>
    cases h
    cases a with
    | done => exact ⟨0, _, rfl, rfl⟩
    | failed => exact ⟨1, _, rfl, rfl⟩
    | garbled => exact (fine rfl).elim

/-- The last result says how the call ended. -/
def decode : List Val → Ending
  | [_, _, .word 0] => .returned []
  | [_, _, .word (n + 1)] => .panicked [Felt.ofNat' (n + 1)]
  | _ => .malformed

private abbrev meaning : Model Val := model others decl

/-- The old program at its price. -/
def old : Level Listing {i // (fun _ : Input Val => True) i} :=
  level meaning decode (fun _ => True) ((charge 100).price fun _ => 0)

/-- The new program at its price. -/
def new : Level Listing {i // (fun _ : Input Val => True) i} :=
  level meaning decode (fun _ => True) ((charge 70).price fun _ => 0)

private def node (src tgt : Nat) (xs xs' : List Nat) (tag : Tag) (here : Lead) (rank : Nat := 0) : Node :=
  ⟨src, tgt, params xs, params xs', [], [], [], [], tag, here, [], rank, 0⟩

private def graph : Array Node := #[
  node 0 0 [0, 1] [0, 1] (.op [1, 6]) [],
  node 1 1 [2, 3] [2, 3] (.left 2) [30] 2,
  ⟨2, 1, params [2, 3, 7], params [2, 3], [], [], [], [], .left 3, [30], [], 1, 0⟩,
  node 3 1 [2, 3] [2, 3] (.op [4, 5]) [30],
  node 4 2 [4, 5] [4, 5] (.op [8]) [30],
  node 6 4 [4, 5] [4, 5] (.op [8]) [30],
  node 7 5 [2, 3] [2, 3] (.op [7]) [],
  node 8 6 [2, 3, 6] [2, 3, 6] .ret [],
  node 5 3 [4, 5, 6] [4, 5, 6] .ret [30]]

/-- The checker accepts the optimization. -/
theorem checked :
    accepts Rules.library decl before after (charge 100) (charge 70) Laws.library #[] graph 8 [0] = true := by
  decide +kernel

/-- **The new program is an improvement of the old one.** All theorems below use only this. -/
theorem improvement (σ : Starved) : Cheaper σ (fun i => Lossless σ i.1.host) old new before after :=
  (accepted checked shaped (fun _ => 0) decode).cheaper

/-! ## What each program does

The host of the examples takes 20 for a write. With less than that the call fails and says so. -/

/-- The answer of a call that ran out of gas. -/
def empty : Answer := .failed [0]

/-- The host. -/
def host : EndToEnd.Env Request Reply := fun _ q => if q.gas < 20 then ⟨q.gas, empty⟩ else ⟨q.gas - 20, .done []⟩

/-- Its only answer that means a lack of gas. -/
def starved : Starved := (· == empty)

/-- **The premise about the host can be met.** -/
theorem lossless : Lossless starved host := by
  intro h h' q q' _ le
  have := le.gas
  by_cases poor : q.gas < 20
  · exact .inl ⟨by simp [host, poor, starved], by simp [host, poor, empty]⟩
  · have rich : ¬ q'.gas < 20 := by omega
    exact .inr ⟨by simp [host, poor, rich], by simp only [host, poor, rich, ite_false]; omega⟩

/-- A call with this much gas after the entry charge. -/
def call (gas : Nat) (host : EndToEnd.Env Request Reply := host) : {i // (fun _ : Input Val => True) i} :=
  ⟨⟨0, [.token, .token], gas, host⟩, trivial⟩

/-- An operation that leaves the prover no choice and pays nothing back. -/
def Plain : Act Val → Prop
  | .pure accept honest _ => ∀ vs b outs, accept vs b outs → honest vs = some (b, outs)
  | .earn .. => False
  | _ => True

/-- Every operation of a program is so. -/
def Forced (M : Model Val) : Prop := ∀ lib act, M lib = some act → Plain act

/-- No operation of the contract leaves the prover a choice. -/
private theorem plain : Forced meaning := by
  intro lib act h
  match lib with
  | 0 | 1 => cases h; trivial
  | 2 | 3 | 4 | 5 => cases h; exact fun _ _ _ r => r
  | _ + 6 => cases h

variable {M : Model Val}

private theorem forced (plain : Forced M) {w : Bool} {h : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing}
    {s t : State Val} {e : List Mark} (step : Step M ⟨w, false⟩ h price p s e t) : Step M ⟨true, false⟩ h price p s e t := by
  cases step with
  | @op _ lib _ _ _ _ _ _ _ _ _ _ row act get does br len =>
    refine .op row act get ?_ br len
    cases does with
    | pure r => cases w with
      | false => exact .pure (plain _ _ act _ _ _ r)
      | true => exact .pure r
    | earn => exact (plain _ _ act).elim
    | paid r => exact .paid (r.imp nofun id)
    | short r => exact .short (r.imp nofun id)
    | refund => exact .refund
    | ask a b c => exact .ask a (b.imp id fun x => nomatch x.1) c
  | call a b c => exact .call a b c
  | ret a b c d => exact .ret a b c d
  | skip a => exact .skip a

private theorem forced_all (plain : Forced M) {w : Bool} {h : EndToEnd.Env Request Reply} {price : Nat → Nat} {p : Listing}
    {decode : List Val → Ending} {n : Nat} {s t : State Val} {es : List Mark}
    (run : (values M decode ⟨w, false⟩ h price p).Steps n s es t) :
    (values M decode ⟨true, false⟩ h price p).Steps n s es t := by
  induction run with
  | refl => exact .refl _
  | cons a _ ih => exact .cons (forced plain a) ih

/-- What the interpreter shows for a program of such operations is what every run shows. -/
theorem only_run (plain : Forced M) {decode : List Val → Ending} {price : Nat → Nat} {p : Listing}
    (one : p.funcs = #[(0, [0, 1])]) {gas : Nat} {x : Seen} {y : Shown} {host : EndToEnd.Env Request Reply}
    (shown : (level M decode (fun _ => True) price).runs p (call gas host) x)
    (runs : Simulation.runNext (next M decode host price p) 9
      ⟨0, .ofList [0, 1] [.token, .token], [], ⟨gas, []⟩⟩ = some y) :
    (∃ rest, y.1 = x.1 ++ rest) ∧ ∀ o, x.2 = some o → (x.1, o) = y := by
  obtain ⟨w, s, ⟨f, named, -, rfl⟩, n, t, run, fin⟩ := shown
  rw [one] at named
  cases named
  obtain ⟨k, there⟩ := Simulation.runNext_sound runs
  rw [next_iff] at there
  have det := honest_determinate M decode (host := host) (price := price) (p := p)
  have run := forced_all plain run
  refine ⟨?_, fun o eq => det.unique (n := n) (b := (x.1, o)) ⟨t, run, fin o eq⟩ there⟩
  obtain ⟨m, b, u, more, last⟩ := det.completes_after there run
  exact ⟨b.1, congrArg (·.1) (det.unique (c := (x.1 ++ b.1, b.2)) there ⟨u, run.trans more, last⟩)⟩

/-- What a call shows if the withdrawal takes `price`. -/
def expected (price gas : Nat) : Shown :=
  if gas < price then ([.short], ⟨.panicked [Felt.ofNat' 2], gas⟩) else
    let q : Request := ⟨1, gas - price, [[0], [9], [1]]⟩
    if gas - price < 20 then ([.ask q ⟨gas - price, empty⟩], ⟨.panicked [Felt.ofNat' 1], gas - price⟩)
    else ([.ask q ⟨gas - price - 20, .done []⟩], ⟨.returned [], gas - price - 20⟩)

private theorem before_runs (gas : Nat) :
    Simulation.runNext (next meaning decode host ((charge 100).price fun _ => 0) before) 9
    ⟨0, .ofList [0, 1] [.token, .token], [], ⟨gas, []⟩⟩ = some (expected 100 gas) := by
  have price : (charge 100).price (fun _ => 0) 0 = 100 := rfl
  by_cases poor : gas < 100
  · have : ¬ 100 ≤ gas := by omega
    simp [Simulation.runNext, next, before, model, decl, Op.act, Act.eval, price, this, expected, poor, decode, Op.run,
      Refine.Env.ofList, Refine.Env.setAll, Refine.Env.set, Refine.Env.get, Refine.Env.find?, Refine.Env.drop]
  · have : 100 ≤ gas := by omega
    by_cases low : gas - 100 < 20 <;>
    simp [Simulation.runNext, next, before, model, decl, Op.act, Act.eval, price, this, expected, poor, low, decode,
      Op.run, host, others, write, empty,
      Refine.Env.ofList, Refine.Env.setAll, Refine.Env.set, Refine.Env.get, Refine.Env.find?, Refine.Env.drop]

private theorem after_runs (gas : Nat) :
    Simulation.runNext (next meaning decode host ((charge 70).price fun _ => 0) after) 9
    ⟨0, .ofList [0, 1] [.token, .token], [], ⟨gas, []⟩⟩ = some (expected 70 gas) := by
  have price : (charge 70).price (fun _ => 0) 0 = 70 := rfl
  by_cases poor : gas < 70
  · have : ¬ 70 ≤ gas := by omega
    simp [Simulation.runNext, next, after, model, decl, Op.act, Act.eval, price, this, expected, poor, decode, Op.run,
      Refine.Env.ofList, Refine.Env.setAll, Refine.Env.set, Refine.Env.get, Refine.Env.find?, Refine.Env.drop]
  · have : 70 ≤ gas := by omega
    by_cases low : gas - 70 < 20 <;>
    simp [Simulation.runNext, next, after, model, decl, Op.act, Act.eval, price, this, expected, poor, low, decode,
      Op.run, host, others, write, empty,
      Refine.Env.ofList, Refine.Env.setAll, Refine.Env.set, Refine.Env.get, Refine.Env.find?, Refine.Env.drop]

/-- **The old program shows exactly this**, for every budget. -/
theorem old_shows {gas : Nat} {x : Shown} : old.real.possible before (call gas) x ↔ x = expected 100 gas := by
  refine ⟨fun h => (only_run plain rfl ((Level.finished _).mp h) (before_runs gas)).2 _ rfl, ?_⟩
  rintro rfl
  exact old.real.honest_possible (run_sound meaning decode _ ⟨_, rfl, rfl, rfl⟩ (before_runs gas))

/-- **And the new one this.** So neither side of a theorem below is empty. -/
theorem new_shows {gas : Nat} {x : Shown} : new.real.possible after (call gas) x ↔ x = expected 70 gas := by
  refine ⟨fun h => (only_run plain rfl ((Level.finished _).mp h) (after_runs gas)).2 _ rfl, ?_⟩
  rintro rfl
  exact new.real.honest_possible (run_sound meaning decode _ ⟨_, rfl, rfl, rfl⟩ (after_runs gas))

/-! ## A limit of the cost -/

/-- A call that starts with `gas` costs at most 120. -/
def Cheap (gas : Nat) (x : Observation) : Prop := gas - 120 ≤ x.2.gas

theorem cheap_rising (gas : Nat) : Rising (Cheap gas) := rising_gas fun _ _ _ => rfl

/-- Proved about the old program only. -/
theorem old_cheap (gas : Nat) : ∀ x, old.real.possible before (call gas) x → Cheap gas (observed x) := by
  intro x h
  cases old_shows.mp h
  simp only [Cheap, observed, expected]
  split
  · exact Nat.sub_le _ _
  · split
    · show gas - 120 ≤ gas - 100; omega
    · show gas - 120 ≤ gas - 100 - 20; omega

/-- **Carried to the new program**, up to where the old one lacks gas. -/
theorem carried_cost (gas : Nat) {y : Shown} (run : new.real.possible after (call gas) y) :
    Cheap gas (observed y) ∨ Lacked starved old before (call gas) y :=
  (improvement starved).carry lossless (cheap_rising gas) (old_cheap gas) run

/-- With enough gas there is no exception. -/
theorem carried_cost_funded {gas : Nat} (enough : 120 ≤ gas) {y : Shown} (run : new.real.possible after (call gas) y) :
    Cheap gas (observed y) := by
  refine (improvement starved).carry_funded lossless (cheap_rising gas) (fun x path m mem => ?_) (old_cheap gas) run
  obtain ⟨rest, all⟩ := (only_run plain rfl path (before_runs gas)).1
  have mem : m ∈ (expected 100 gas).1 := all ▸ List.mem_append_left _ mem
  have a : ¬ gas < 100 := by omega
  have b : ¬ gas - 100 < 20 := by omega
  simp only [expected, a, b, ite_false, List.mem_singleton] at mem
  subst mem
  rfl

/-! ## What a call asks for -/

/-- Every request writes 1 to address 9. -/
def OnlyCloses (x : Observation) : Prop := ∀ e ∈ x.1, (e.request.selector, e.request.args) = write

theorem onlyCloses_blind : GasBlind OnlyCloses := gasBlind_exchanges fun selector args _ => (selector, args) = write

/-- Proved about the old program only, on all paths, for every input and every host. -/
theorem old_closes (i : {i // (fun _ : Input Val => True) i}) (x : Shown) (path : old.free before i (x.1, some x.2)) :
    OnlyCloses (observed x) := by
  rintro ⟨q, r⟩ mem
  obtain ⟨w, s, -, n, t, run, -⟩ := path
  obtain ⟨_, lib, _, _, _, request, reply, vs, -, -, act, sent⟩ :=
    Reach.asked_within (S := fun _ => True) (fun _ _ _ _ _ _ => trivial) run ⟨trivial, fun _ _ => trivial⟩
      (mem_asks.mp mem)
  match lib, act with
  | 1, act => cases act; exact (Option.some.inj sent).symm
  | 0, act | 2, act | 3, act | 4, act | 5, act | _ + 6, act => cases act

/-- **Carried to the new program without an exception**, for every input and every host. -/
theorem carried_writes (i : {i // (fun _ : Input Val => True) i}) {y : Shown} (run : new.real.possible after i y) :
    OnlyCloses (observed y) :=
  (improvement starved).carry_blind onlyCloses_blind (old_closes i) run

/-! ## A history of calls -/

/-- The value that an exchange leaves at address 9. -/
def written (selector : Felt) (args : List (List Felt)) (answer : Answer) : Option Felt :=
  match args, answer with
  | [[a], [b], [v]], .done _ => if selector = 1 ∧ a = 0 ∧ b = 9 then some v else none
  | _, _ => none

/-- The value at address 9 after a call. A call that did not return leaves it as it was. -/
def store (w : Felt) (x : Observation) : Felt :=
  match x.2.ending with
  | .returned _ => ((x.1.filterMap fun e => written e.request.selector e.request.args e.response.answer).getLast?).getD w
  | _ => w

theorem store_blind (w : Felt) (x y : Observation) (same : content x = content y) : store w x = store w y := by
  have view (x : Observation) : store w x = match (content x).2 with
      | .returned _ => (((content x).1.filterMap fun c => written c.1 c.2.1 c.2.2).getLast?).getD w
      | _ => w := by simp only [store, content, List.filterMap_map]; rfl
  rw [view, view, same]

/-- **A closed switch stays closed in the new program**, after every finite history of calls with any inputs
and hosts. The proof looks at one call of the old program. -/
theorem stays_closed {w : Felt}
    (history : Leads (new.real.possible after) (fun _ _ => True) (fun w _ => store w) 1 w) : w = 1 := by
  refine (improvement starved).invariant (Inv := (· = 1)) (fun w _ => store_blind w) ?_ rfl history
  rintro _ i x rfl - path
  have only := old_closes i x path
  unfold store
  split
  · cases last : (List.filterMap _ _).getLast? with
    | none => rfl
    | some v =>
      obtain ⟨e, mem, eq⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
      obtain ⟨same, args⟩ := Prod.mk.inj (only e mem)
      rw [same, args] at eq
      cases answer : e.response.answer <;> simp [written, answer] at eq
      simpa using eq.symm
  · rfl

/-- Such histories exist: one call with enough gas closes the switch. -/
theorem closes : Leads (new.real.possible after) (fun _ _ => True) (fun w _ => store w) 0 1 :=
  .step (i := call 1000) trivial (new_shows.mpr rfl) (by
    rw [show store 0 (observed (expected 70 1000)) = 1 by decide +kernel]; exact .refl _)

/-! ## What does not carry -/

/-- **An exact amount of gas.** With 1000 gas the old program always leaves 880, and the new one never. -/
theorem exact_gas : (∀ x, old.real.possible before (call 1000) x → (observed x).2.gas = 880) ∧
    (∀ y, new.real.possible after (call 1000) y → (observed y).2.gas ≠ 880) ∧
    (∃ y, new.real.possible after (call 1000) y) ∧ ¬ Rising fun x => x.2.gas = 880 := by
  refine ⟨fun x h => ?_, fun y h => ?_, ⟨_, new_shows.mpr rfl⟩, fun rising => ?_⟩
  · cases old_shows.mp h; decide +kernel
  · cases new_shows.mp h; decide +kernel
  · exact absurd (rising ([], ⟨.returned [], 880⟩) ([], ⟨.returned [], 881⟩) (.stop ⟨rfl, by decide⟩) rfl) (by decide)

/-- **The exact gas of a request.** The new program hands over more. -/
theorem exact_request : (∀ x, old.real.possible before (call 1000) x → ∀ e ∈ (observed x).1, e.request.gas = 900) ∧
    ∀ y, new.real.possible after (call 1000) y → ¬ ∀ e ∈ (observed y).1, e.request.gas = 900 := by
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · cases old_shows.mp h; decide +kernel
  · cases new_shows.mp h; decide +kernel

/-- **The exception is needed.** With 80 gas the old program cannot start, so it asks for nothing. This property
is `GasBlind`, and it is true of every run of the old program at this gas. The new program can start, and it asks. -/
theorem beyond_lack : (∀ x, old.real.possible before (call 80) x → (observed x).1 = []) ∧
    ∃ y, new.real.possible after (call 80) y ∧ (observed y).1 ≠ [] ∧ Lacked starved old before (call 80) y := by
  refine ⟨fun x h => ?_, _, new_shows.mpr rfl, by decide +kernel, ?_⟩
  · cases old_shows.mp h; decide +kernel
  · refine (((improvement starved).carry lossless (φ := fun x => x.1 = []) (GasBlind.rising fun x y same none => ?_)
      (fun x h => ?_) (new_shows.mpr rfl)).resolve_left (by decide +kernel))
    · have := congrArg (·.1.length) same
      simp only [content, List.length_map, none, List.length_nil] at this
      exact List.length_eq_zero_iff.mp this.symm
    · cases old_shows.mp h; decide +kernel

/-- A host that writes only for a request with at most 900 gas. -/
def moody : EndToEnd.Env Request Reply := fun _ q => ⟨q.gas, if q.gas ≤ 900 then .done [] else .failed [7]⟩

/-- No request of the call fails. -/
def NoFailure (x : Observation) : Prop := ∀ e ∈ x.1, e.response.answer = .done []

/-- **Other answers at another gas level.** With 1000 gas and the host `moody`, the old program asks with 900 gas and no
request fails, nor does one if its gas test fails (statement 7). The property is `GasBlind`. The new program asks with 930 gas, and
its request fails. So `Cheaper.carry_blind` asks for the property also at the answers that the host gives to the same request at
another gas level. -/
theorem other_answers : GasBlind NoFailure ∧
    (∀ x, old.real.possible before (call 1000 moody) x → NoFailure (observed x)) ∧
    (∃ x, Simulation.runNext (next meaning decode moody ((charge 100).price fun _ => 0) before) 9
      ⟨7, .ofList [2, 3] [.token, .token], [], ⟨1000, []⟩⟩ = some x ∧ NoFailure (observed x)) ∧
    ∃ y, new.real.possible after (call 1000 moody) y ∧ ¬ NoFailure (observed y) := by
  refine ⟨gasBlind_exchanges fun _ _ answer => answer = .done [], fun x h => ?_,
    ⟨([], ⟨.panicked [2], 1000⟩), by decide +kernel, nofun⟩, ?_⟩
  · have ran := (only_run plain rfl ((Level.finished _).mp h)
      (y := ([.ask ⟨1, 900, [[0], [9], [1]]⟩ ⟨900, .done []⟩], ⟨.returned [], 900⟩)) (by decide +kernel)).2 _ rfl
    rcases x with ⟨t, o⟩
    cases ran
    unfold NoFailure; decide +kernel
  · refine ⟨([.ask ⟨1, 930, [[0], [9], [1]]⟩ ⟨930, .failed [7]⟩], ⟨.panicked [1], 930⟩),
      new.real.honest_possible (run_sound meaning decode _ (fuel := 9) ⟨_, rfl, rfl, rfl⟩ (by decide +kernel)), ?_⟩
    unfold NoFailure; decide +kernel

end HairyCairoSpec.Improve.CarryControls
