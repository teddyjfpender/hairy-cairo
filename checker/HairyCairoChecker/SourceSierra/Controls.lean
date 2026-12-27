import HairyCairoChecker.SourceSierra.WholeMetered
import HairyCairoSpec.Cairo.SourceExamples

/-!
# Controls for the source-to-Sierra check

* `less_validated`: the kernel runs the whole check on the bytes of a file and on a Sierra program.
* `swapped_wrong`: the claim is false for the program with exchanged operands. So `Validated` is
  not true of everything.
* The refusals: exchanged operands, another constant, another operation, another parameter order,
  and two functions of equal type exchanged in the table.
* `unverified_refused`: a 128-bit product whose token is not verified in the same function.
* `contradiction_refused`: a proposed cut point with a false fact applies to no call.
* `down_validated`: the kernel runs the whole check on a recursive function.
* `false_invariant_refused`: wrong assumed endings of that function do not close.
* `forever_wrong`: the claim is false for a program that never returns, if the source has no loop and
  no recursion. `forever_validated` is the limit: for a source with recursion the claim allows it.
* `counter_decides`: a program without a gas counter never gets the weaker claims with one.
* `metered_ends`: which endings the claim with a gas counter allows. `less` has no gas site, so a
  program that always runs out of gas is wrong for it. A failure after the last site is no failure.
* `only_gas_words`: the composed claim with words allows one panic for a call that returns and reaches
  a gas site, the one with the words "Out of gas".
* `any_panic` is the limit of the claim without words: it allows a panic with any words for that call.
  `no_panic`: for a call that reaches no gas site it allows none.
* `exits_ordered`: exchanged exits of a withdrawal, and a program that always runs out of gas, put a
  failure of Sierra next to a value of the source.
* `lookalike_unreadable`: a type with the form of a panic result that is not the one of the corelib,
  and a real one without its name or with a value of an unknown type, have no reading.
* `stop_runs`: a run of a panicking program that records its appends, so a claim with
  `full := True` is not empty. It ends with the exact words of the panic in memory.

spec/HairyCairoSpec/Target/ControlsEndToEnd.lean has the controls for the last step to CASM: a legal placement
that is not honest (`packed_legal`), a program without any accepted run that satisfies a claim without a run
(`idle_sound`), and a wrong message at any placement (`wrong_words_refused`).

tools/check_source_sierra.py tests the compiled checker with compiled programs, including changed
panic words and removed overflow checks. tools/check_source_runs.lean compares runs of the Cairo VM with the source. The kernel does not run the check for panic results,
because their type is found by a Keccak hash whose loops do not reduce in the kernel.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra.Controls

open HairyCairoSpec
open HairyCairoSpec.SourceSierra
open HairyCairoSpec.Cairo.SourceExamples (bytes)

/-! ## A file that the kernel checks -/

private def felt : Lean.Json := json% {"Type": {"id": 0}}

private def sizesOf (types : List (Nat × Decl)) : Sierra.TypeSizes :=
  Sierra.typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map typeArgOf⟩)

private def types : List (Nat × Decl) := [(0, ⟨"felt252", []⟩)]

/-- A function with one binary operation. `params` are its parameter variables. -/
def binary (op : String) (args : List Nat) (params : List Nat := [0, 1]) : V1.Sierra where
  types := types
  libfuncs := [(0, ⟨op, []⟩), (1, ⟨"store_temp", [felt]⟩)]
  stmts := #[.invoke 0 args [⟨none, [2]⟩], .invoke 1 [2] [⟨none, [2]⟩], .ret [2]]
  funcs := [⟨0, 0, params.map (·, 0), [0]⟩]
  sizes := sizesOf types
  declared := [(0, [true, true, true, false])]

/-- A file with a subtraction. -/
def lessText : String := "fn less(x: felt252, y: felt252) -> felt252 {
    x - y
}
"

/-- The check on this file, with functions in the given table. -/
abbrev checkLess (p : V1.Sierra) := check p {} .deterministic (bytes lessText) [(0, 0)] []

/-- **From the bytes to the claim, in the kernel.** -/
theorem less_validated :
    Validated (binary "felt252_sub" [0, 1]) {} .deterministic (bytes lessText) [(0, 0)] :=
  check_sound (roles := []) (lim := {}) (by decide +kernel)

/-- Exchanged operands. -/
theorem swapped_refused : (checkLess (binary "felt252_sub" [1, 0])).isOk = false := by
  decide +kernel

/-- Another operation. -/
theorem operation_refused : (checkLess (binary "felt252_add" [0, 1])).isOk = false := by
  decide +kernel

/-- Another order of the parameters. -/
theorem parameters_refused : (checkLess (binary "felt252_sub" [0, 1] [1, 0])).isOk = false := by
  decide +kernel

/-- Two functions of equal type. -/
def two : V1.Sierra where
  types := types
  libfuncs := [(0, ⟨"felt252_sub", []⟩), (1, ⟨"store_temp", [felt]⟩), (2, ⟨"felt252_add", []⟩)]
  stmts := #[.invoke 0 [0, 1] [⟨none, [2]⟩], .invoke 1 [2] [⟨none, [2]⟩], .ret [2],
    .invoke 2 [0, 1] [⟨none, [2]⟩], .invoke 1 [2] [⟨none, [2]⟩], .ret [2]]
  funcs := [⟨0, 0, [(0, 0), (1, 0)], [0]⟩, ⟨1, 3, [(0, 0), (1, 0)], [0]⟩]
  sizes := sizesOf types
  declared := [(0, [true, true, true, false])]

/-- The file of `two`. -/
def twoText : String := lessText ++ "fn more(x: felt252, y: felt252) -> felt252 {
    x + y
}
"

/-- The table is checked: the exchanged one is refused. -/
theorem table_checked :
    (check two {} .deterministic (bytes twoText) [(0, 0), (1, 1)] []).isOk = true ∧
    (check two {} .deterministic (bytes twoText) [(0, 1), (1, 0)] []).isOk = false := by
  decide +kernel

/-! ## Tokens -/

/-- **A product, a wide division and an inverse need their verifiers.** The machine relation of the library
function alone does not bind the limbs, so the check refuses tokens that no statement of the same function
verifies. -/
theorem unverified_refused {cx : Context} {s : State} {op : Impl} {args : List Nat} {brs : List SBranch}
    (tokens : (checkedSem op).isSome = true) (unpaired : pairedAt cx.p cx.md s.pc = false) :
    (s.invoke cx op args brs).isOk = false := by
  unfold State.invoke
  split
  · rfl
  · simp only [unverified, tokens, unpaired, Bool.not_false, ite_true]
    split <;> rfl

/-! ## Cut points -/

/-- The cut point of the helper of `stop` below, for the word 28271, with proposed facts. -/
def helper (facts : List Fact) : Point where
  ints := 0
  facts := facts
  pc := 8
  names := [0]
  params := [[.num 28271]]
  fn := none
  alts := []

/-- **A cut point with contradictory facts cannot be used.** Everything holds at such a point, so a
call must show its facts first. The call below shows a true fact and not a false one. -/
theorem contradiction_refused :
    (helper [.nonneg (.num 1)]).applies (helper []).start 8 [0] [[.num 28271]] [] = true ∧
    (helper [.nonneg (.num (-1))]).applies (helper []).start 8 [0] [[.num 28271]] [] = false := by
  decide +kernel

/-! ## Recursion -/

/-- A recursive function, with one constant for its result. -/
def down (result : Nat) : V1.Sierra where
  types := [(0, ⟨"felt252", []⟩), (1, ⟨"NonZero", [felt]⟩),
    (2, ⟨"Const", [felt, .mkObj [("Value", .arr #[1, .arr #[.num result]])]]⟩),
    (3, ⟨"Const", [felt, json% {"Value": [1, [1]]}]⟩)]
  libfuncs := [(0, ⟨"dup", [felt]⟩), (1, ⟨"felt252_is_zero", []⟩), (2, ⟨"drop", [felt]⟩),
    (3, ⟨"const_as_immediate", [json% {"Type": {"id": 2}}]⟩), (4, ⟨"store_temp", [felt]⟩),
    (5, ⟨"drop", [json% {"Type": {"id": 1}}]⟩),
    (6, ⟨"const_as_immediate", [json% {"Type": {"id": 3}}]⟩), (7, ⟨"felt252_sub", []⟩),
    (8, ⟨"function_call", [json% {"UserFunc": {"id": 0}}]⟩), (9, ⟨"branch_align", []⟩)]
  stmts := #[.invoke 0 [0] [⟨none, [0, 1]⟩], .invoke 1 [1] [⟨none, []⟩, ⟨some 7, [2]⟩],
    .invoke 9 [] [⟨none, []⟩], .invoke 2 [0] [⟨none, []⟩], .invoke 3 [] [⟨none, [3]⟩],
    .invoke 4 [3] [⟨none, [3]⟩], .ret [3],
    .invoke 9 [] [⟨none, []⟩], .invoke 5 [2] [⟨none, []⟩], .invoke 6 [] [⟨none, [4]⟩],
    .invoke 7 [0, 4] [⟨none, [5]⟩], .invoke 4 [5] [⟨none, [5]⟩], .invoke 8 [5] [⟨none, [6]⟩],
    .ret [6]]
  funcs := [⟨0, 0, [(0, 0)], [0]⟩]
  sizes := sizesOf [(0, ⟨"felt252", []⟩), (1, ⟨"NonZero", [felt]⟩),
    (2, ⟨"Const", [felt, .mkObj [("Value", .arr #[1, .arr #[.num result]])]]⟩),
    (3, ⟨"Const", [felt, json% {"Value": [1, [1]]}]⟩)]
  declared := [(0, [true, true, true, false]), (1, [true, true, false, false])]

/-- The file of `down 7`. -/
def downText : String := "fn down(x: felt252) -> felt252 {
    if x == 0 {
        7
    } else {
        down(x - 1)
    }
}
"

/-- **A recursive function, checked by the kernel.** It has no gas counter, so the claim speaks about
the runs that end. -/
theorem down_validated :
    Validated (down 7) {} .deterministic (bytes downText) [(0, 0)] :=
  check_sound (roles := [(0, .fn 0 false)]) (lim := {}) (by decide +kernel)

/-- Another result in the base case. -/
theorem down_refused : (check (down 8) {} .deterministic (bytes downText) [(0, 0)]
    [(0, .fn 0 false)]).isOk = false := by decide +kernel

/-- Tries assumed endings of `down 7`, each with a Sierra result and a source result. -/
def assumed (ends : List (Int × Int)) : Bool :=
  match Cairo.read (bytes downText) with
  | .error _ => false
  | .ok P =>
    let alts := ends.map fun (a, b) =>
      (⟨1, [], [], [[.num a]], ⟨.give (.val (.felt (.num b))), [.felt (.var 0)]⟩, [], none⟩ : Alt)
    let c : Point := ⟨1, [], 0, [0], [[.var 0]], some (.fn 0, [.felt (.var 0)]), alts, none⟩
    (closeEach guess ⟨down 7, {}, P, [(0, .fn 0 false)], [(0, 0)], false, 0⟩ 200 [c] [c]).isOk

/-- **A false invariant does not close.** The recursive call alone supports every ending, because it
assumes what is claimed. The base case refutes a wrong result, and an empty list of endings. -/
theorem false_invariant_refused : assumed [(7, 7)] = true ∧ assumed [(7, 8)] = false ∧
    assumed [(8, 8)] = false ∧ assumed [] = false := by decide +kernel

/-! ## Running out of gas -/

/-- The program of a file. -/
def program (text : String) : Cairo.Program := (Cairo.read (bytes text)).toOption.getD []

/-- `down(2)` passes three gas sites. -/
theorem down_passes (g : Nat) : EndsAfter (program downText) ⟨0, [.felt 2], [], g⟩ 3 :=
  ⟨60, show (Cairo.exec (program downText) none 60 ⟨0, [.felt 2], [], 0⟩).visits = some 3 by decide +kernel⟩

/-- **The endings with a gas counter.** `down(2)` passes three gas sites, so it can end with 7 or run
out of gas. If the fourth withdrawal is the one to fail, it still ends with 7. With at most 100 for a
gas site it runs out of gas only if it starts with less than 300. `less(0, 1)` passes no gas site, so it
cannot run out of gas. -/
theorem metered_ends :
    EndsMetered (program downText) 100 ⟨0, [.felt 2], [], 0⟩ (.returned (.felt 7) []) ∧
    EndsMetered (program downText) 100 ⟨0, [.felt 2], [], 299⟩ .outOfGas ∧
    ¬ EndsMetered (program downText) 100 ⟨0, [.felt 2], [], 300⟩ .outOfGas ∧
    ¬ Cairo.Behaves (program downText) (stopAt 3) ⟨0, [.felt 2], [], 0⟩ (some .outOfGas) ∧
    ¬ EndsMetered (program lessText) 100 ⟨0, [.felt 0, .felt 1], [], 0⟩ .outOfGas := by
  have less : ∀ τ : Cairo.Tariff, τ.refuses ⟨0, [.felt 0, .felt 1], [], 0⟩ = false →
      Cairo.Behaves (program lessText) τ ⟨0, [.felt 0, .felt 1], [], 0⟩
        (some (.returned (.felt (0 - 1)) [])) := fun τ no => .done 20 _ no rfl
  refine ⟨.inl ⟨.done 60 _ rfl (by decide +kernel), nofun⟩,
    .inr ⟨rfl, 2, .done 60 _ rfl (by decide +kernel), by decide⟩,
    fun h => (h.funded (down_passes 300) (by decide)).free.2 rfl, fun h => ?_, fun h => ?_⟩
  · have := h.unique (.done 60 (some (.returned (.felt 7) [])) rfl (by decide +kernel))
    cases this
  · rcases h with ⟨h, _⟩ | ⟨_, k, h, _⟩
    · cases h.unique (less .free rfl)
    · cases h.unique (less (stopAt k) rfl)

private theorem reads {text : String} {P : Cairo.Program} (r : Cairo.read (bytes text) = .ok P) :
    P = program text := by
  simp only [program, r, Except.toOption, Option.getD_some]

/-- **A wrong message is wrong for the claim with words.** `down(2)` returns 7 and reaches a gas site. Without
gas the source side of `WholeMetered.wordsSoundOnly` allows a panic for it with the words "Out of gas" only. -/
theorem only_gas_words {j : MeteredCall (bytes downText)} (two : j.1.1 = ⟨0, [.felt 2], [], 0⟩)
    (words : List Felt) (g : Nat) : (sourceMetered (bytes downText) 100).possible (bytes downText) j
      ⟨.panicked words, g⟩ ↔ words = Cairo.gasMessage := by
  obtain ⟨P, r, _⟩ := j.1.2
  rw [panic_told r, two, reads r]
  constructor
  · rintro (h | ⟨h, _⟩)
    · cases h.unique (.done 60 (some (.returned (.felt 7) [])) rfl (by decide +kernel))
    · exact h
  · exact fun h => .inr ⟨h, 2, .done 60 _ rfl (by decide +kernel), by decide⟩

/-- **With enough gas every panic is wrong for it.** Three gas sites need at most 300. -/
theorem enough_gas {j : MeteredCall (bytes downText)} (two : j.1.1 = ⟨0, [.felt 2], [], 300⟩)
    (words : List Felt) (g : Nat) : ¬ (sourceMetered (bytes downText) 100).possible (bytes downText) j
      ⟨.panicked words, g⟩ := by
  obtain ⟨P, r, _⟩ := j.1.2
  rw [panic_funded (n := 3) r (by rw [two, reads r]; exact down_passes 300) (by rw [two]; decide), two, reads r]
  intro h
  cases h.unique (.done 60 (some (.returned (.felt 7) [])) rfl
    (show (Cairo.exec (program downText) none 60 ⟨0, [.felt 2], [], 0⟩).ending? = _ by decide +kernel))

/-- **The limit of the claim without words.** `down(2)` returns 7. Without gas the source side of
`WholeMetered.soundOnly` allows a panic with any words for it, because it reaches a gas site. -/
theorem any_panic {j : MeteredCall (bytes downText)} (two : j.1.1 = ⟨0, [.felt 2], [], 0⟩)
    (words : List Felt) : ((sourceMetered (bytes downText) 100).map Target.blur).possible (bytes downText) j
      (Target.blur ⟨.panicked words, 0⟩) := by
  obtain ⟨P, r, _⟩ := j.1.2
  refine (panic_allowed r words 0).mpr (.inr ?_)
  rw [two, reads r]
  exact ⟨2, .done 60 _ rfl (by decide +kernel), by decide⟩

/-- `less(0, 1)` reaches no gas site and does not panic, so every panic is wrong for it. -/
theorem no_panic {j : MeteredCall (bytes lessText)}
    (one : j.1.1 = ⟨0, [.felt 0, .felt 1], [], 0⟩) (words : List Felt) :
    ¬ ((sourceMetered (bytes lessText) 100).map Target.blur).possible (bytes lessText) j
      (Target.blur ⟨.panicked words, 0⟩) := by
  obtain ⟨P, r, _⟩ := j.1.2
  intro h
  have ends : ∀ τ : Cairo.Tariff, τ.refuses ⟨0, [.felt 0, .felt 1], [], 0⟩ = false →
      Cairo.Behaves (program lessText) τ ⟨0, [.felt 0, .felt 1], [], 0⟩
        (some (.returned (.felt (0 - 1)) [])) := fun τ no => .done 20 _ no rfl
  have h := (panic_allowed r words 0).mp h
  rw [one, reads r] at h
  rcases h with ⟨_, h⟩ | ⟨k, h, _⟩
  · cases h.unique (ends .free rfl)
  · cases h.unique (ends (stopAt k) rfl)

/-- `down(0)` with a withdrawal, without its panic types: the paid path gives 7 and the other one 8.
`exits` are the targets of the two exits. -/
def paying (exits : Nat × Nat) : V1.Sierra where
  types := [(0, ⟨"felt252", []⟩), (1, ⟨"RangeCheck", []⟩), (2, ⟨"GasBuiltin", []⟩),
    (3, ⟨"Const", [felt, json% {"Value": [1, [7]]}]⟩), (4, ⟨"Const", [felt, json% {"Value": [1, [8]]}]⟩)]
  libfuncs := [(0, ⟨"withdraw_gas", []⟩), (1, ⟨"branch_align", []⟩),
    (2, ⟨"const_as_immediate", [json% {"Type": {"id": 3}}]⟩),
    (3, ⟨"const_as_immediate", [json% {"Type": {"id": 4}}]⟩)]
  stmts := #[.invoke 0 [0, 1] [⟨some exits.1, [0, 1]⟩, ⟨some exits.2, [0, 1]⟩],
    .invoke 1 [] [⟨none, []⟩], .invoke 2 [] [⟨none, [3]⟩], .ret [0, 1, 3],
    .invoke 1 [] [⟨none, []⟩], .invoke 3 [] [⟨none, [3]⟩], .ret [0, 1, 3]]
  funcs := [⟨0, 0, [(0, 1), (1, 2), (2, 0)], [1, 2, 0]⟩]
  sizes := sizesOf [(0, ⟨"felt252", []⟩), (1, ⟨"RangeCheck", []⟩), (2, ⟨"GasBuiltin", []⟩),
    (3, ⟨"Const", [felt, json% {"Value": [1, [7]]}]⟩), (4, ⟨"Const", [felt, json% {"Value": [1, [8]]}]⟩)]
  declared := []

/-- **Which claim a program gets.** Without a gas counter it has the claims of `Whole.lean`, also if it is compiled
with gas. With one it has those of `WholeMetered.lean`. The compiler decides this, not the command line. -/
theorem counter_decides : counted (paying (1, 4)) = true ∧ counted (down 7) = false := by decide

/-- The endings of `paying` for the function with this body, where a withdrawal may take `price`. It takes
1070, and the counter is the second parameter. -/
def endings (exits : Nat × Nat) (text : String) (price : Nat) : Option (List Alt) :=
  let c : Point := ⟨2, [], 0, [0, 1, 2], [[.var 0], [.var 1], [.num 0]],
    some (.fn 0, [.felt (.num 0)]), [], some 1⟩
  (explore guess ⟨paying exits, { gas := [(0, 1070)] }, program text, [], [], true, price⟩ [] 100
    c.start).toOption

/-- **A withdrawal above the stated amount is not accepted.** With the right amount the exploration follows the
counter to both ends. With less it loses the counter, and then no run may end out of gas. -/
theorem price_checked :
    (endings (1, 4) downText 1070).map (·.map (·.purse)) = some [some (1, 0), some (1, 0)] ∧
    (endings (1, 4) downText 1069).map (·.map (·.purse)) = some [none, none] := by decide +kernel

/-- The endings that the exploration of `paying` lists for the function with this body: the last
result of Sierra, and the value of the source. `none` is a source without gas. -/
def paths (exits : Nat × Nat) (text : String := downText) : Option (List (Option Int × Option Int)) :=
  (endings exits text 1070).map fun alts => (alts.map fun a =>
      (match a.outs.getLast? with
        | some [.num n] => some n
        | _ => none,
      match a.ending.focus with
        | .give (.val (.felt (.num n))) => some n
        | _ => none))

/-- **Which source ending belongs to which exit.** The paid exit goes with the value of the source, and
the other exit with a source without gas. With exchanged exits, or with both exits at the failure, the
failure 8 stands next to the source value 7, and the comparison of the results refuses it. A withdrawal
where the source has no gas site is refused at once. -/
theorem exits_ordered :
    paths (1, 4) = some [(some 7, some 7), (some 8, none)] ∧
    paths (4, 1) = some [(some 8, some 7), (some 7, none)] ∧
    paths (4, 4) = some [(some 8, some 7), (some 8, some 7)] ∧
    paths (1, 4) "fn seven(x: felt252) -> felt252 { 7 }" = none := by decide +kernel

/-! ## The claim is false for a wrong program -/

/-- The call `less(0, 1)`. -/
def call : Call (bytes lessText) :=
  ⟨⟨⟨0, [.felt 0, .felt 1], [], 0⟩, by
    have ok : (Cairo.read (bytes lessText)).toOption.any
        (·.admits .unmetered ⟨0, [.felt 0, .felt 1], [], 0⟩) = true := by decide +kernel
    cases r : Cairo.read (bytes lessText) with
    | error e => rw [r] at ok; cases ok
    | ok P => rw [r] at ok; exact ⟨P, rfl, ok⟩⟩, 0, by decide⟩

private theorem call_args :
    userArgs (declOf (bytes lessText) call.1.1) call.1.1 = [[0], [1]] := by decide +kernel

/-- An accepted claim relates every Sierra run of the call to the source. -/
theorem shows {op : String} {args : List Nat} {x : Felt}
    (v : Validated (binary op args) {} .deterministic (bytes lessText) [(0, 0)])
    (run : (Automatic.evaluate (binary op args) {} ⟨0, 0, [(0, 0), (1, 0)], [0]⟩
      [[0], [1]]).toOption = some [[x]]) :
    (source (bytes lessText)).possible (bytes lessText) call ⟨.returned [x], 0⟩ := by
  obtain ⟨L, follows, _⟩ := v.follows
  obtain ⟨k, at_, f⟩ := L.entry call
  cases (show some 0 = some k from at_)
  have f : (L.place call).f = ⟨0, 0, [(0, 0), (1, 0)], [0]⟩ := (Option.some.inj f).symm
  have same := (L.args call).trans call_args
  rw [f] at same
  have placed : (L.place call).args = [[0], [1]] := by
    obtain ⟨ins, dom, typed⟩ := (L.place call).typed
    rw [f] at dom
    have long := typed.length.trans (Automatic.inputDomains_length dom)
    match e : (L.place call).args, long with
    | [a, b], _ => rw [e] at same; exact same
  cases e : Automatic.evaluate (binary op args) {} ⟨0, 0, [(0, 0), (1, 0)], [0]⟩ [[0], [1]] with
  | error _ => rw [e] at run; cases run
  | ok vs =>
    rw [e] at run
    cases Option.some.inj run
    have ret := (Automatic.evaluate_sound e ⟨fun _ => none, 0⟩).2.2.2.1
    obtain ⟨_, o, possible, reads⟩ := follows False call ⟨fun _ => none, 0⟩ [[x]]
      (by rw [f, placed]; exact recorded_runs ret)
    rw [f] at reads
    cases reads with
    | returned => exact possible
    | panicked no => cases no

/-- **The claim is false for exchanged operands.** The source gives `0 - 1`, the program `1 - 0`. -/
theorem swapped_wrong :
    ¬ Validated (binary "felt252_sub" [1, 0]) {} .deterministic (bytes lessText) [(0, 0)] := by
  intro v
  obtain ⟨a, ha, p⟩ := shows (x := 0 - 1) less_validated (by decide +kernel)
  obtain ⟨b, hb, q⟩ := shows (x := 1 - 0) v (by decide +kernel)
  cases Cairo.meaning_unique ha hb
  have : (⟨.returned [0 - 1], 0⟩ : EndToEnd.Outcome) = ⟨.returned [1 - 0], 0⟩ := p.symm.trans q
  revert this
  decide +kernel

/-! ## A program that never returns -/

/-- A function that calls itself with its own arguments, and does nothing else. -/
def forever (params : List Nat) : V1.Sierra where
  types := types
  libfuncs := [(0, ⟨"dup", [felt]⟩), (1, ⟨"function_call", [json% {"UserFunc": {"id": 0}}]⟩)]
  stmts := #[.invoke 1 params [⟨none, [2]⟩], .ret [2]]
  funcs := [⟨0, 0, params.map (·, 0), [0]⟩]
  sizes := sizesOf types
  declared := [(0, [true, true, true, false])]

/-- The check refuses it for `x - y`. -/
theorem forever_refused : (check (forever [0, 1]) {} .deterministic (bytes lessText) [(0, 0)]
    [(0, .fn 0 false)]).isOk = false ∧
    (check (forever [0, 1]) {} .deterministic (bytes lessText) [(0, 0)] []).isOk = false := by
  decide +kernel

private theorem forever_long (H : Sierra.RunContext) : ∀ n, Runs (recorded False (forever [0, 1]) {}) H n
    0 (Refine.Env.ofList [0, 1] [[0], [1]])
  | 0 => .start
  | n + 1 => .inside (recorded_call rfl rfl) rfl (forever_long H n)

/-- **The claim itself is false for it**, although no finished run contradicts the source. Only the
bound on the length of the runs excludes it. -/
theorem forever_wrong :
    ¬ Validated (forever [0, 1]) {} .deterministic (bytes lessText) [(0, 0)] := by
  intro v
  obtain ⟨L, _, _, bound⟩ := v.follows
  obtain ⟨k, at_, f⟩ := L.entry call
  cases (show some 0 = some k from at_)
  have f : (L.place call).f = ⟨0, 0, [(0, 0), (1, 0)], [0]⟩ := (Option.some.inj f).symm
  have same := (L.args call).trans call_args
  rw [f] at same
  have placed : (L.place call).args = [[0], [1]] := by
    obtain ⟨ins, dom, typed⟩ := (L.place call).typed
    rw [f] at dom
    have long := typed.length.trans (Automatic.inputDomains_length dom)
    match e : (L.place call).args, long with
    | [a, b], _ => rw [e] at same; exact same
  have straight : Straight (bytes lessText) := by
    have ok : (Cairo.read (bytes lessText)).toOption.any (·.halts .unmetered) = true := by
      decide +kernel
    cases r : Cairo.read (bytes lessText) with
    | error e => rw [r] at ok; cases ok
    | ok P => rw [r] at ok; exact ⟨P, r, ok⟩
  obtain ⟨N, most⟩ := bound straight call
  rw [f, placed] at most
  have := most False ⟨fun _ => none, 0⟩ (N + 1) (forever_long _ _)
  omega

/-- **The limit of the claim.** The source of `down` is recursive, and the claim holds for a program
that never returns, although `down(0)` is 7. Without a gas counter it speaks only about the runs that
end, and here there are none. -/
theorem forever_validated :
    Validated (forever [0]) {} .deterministic (bytes downText) [(0, 0)] :=
  check_sound (roles := []) (lim := {}) (by decide +kernel)

/-! ## A run that panics -/

private def ty (n : Nat) : Lean.Json := .mkObj [("Type", .mkObj [("id", .num n)])]

private def fn (n : Nat) : Lean.Json := .mkObj [("UserFunc", .mkObj [("id", .num n)])]

private def tuple : Lean.Json := json% {"UserType": {"id": [1380714691, 777545161, 640624565,
  3564344830, 2506258596, 2515665124, 462026948, 49159723], "debug_name": "Tuple"}}

private def marker : Lean.Json := json% {"UserType": {"id": [2208749170, 1797821712, 129214108,
  2539384922, 764199911, 1378060934, 2080739472, 23743629], "debug_name": "core::panics::Panic"}}

private def result : Lean.Json := json% {"UserType": {"id": [3781419609, 1294779531, 2850182087,
  4225787322, 3600103873, 2077540448, 3810641450, 1056827],
  "debug_name": "core::panics::PanicResult::<(core::felt252,)>"}}

private def stopTypes : List (Nat × Decl) := [(1, ⟨"Struct", [marker]⟩), (0, ⟨"felt252", []⟩),
  (2, ⟨"Array", [ty 0]⟩), (3, ⟨"Struct", [tuple, ty 1, ty 2]⟩),
  (4, ⟨"Const", [ty 0, json% {"Value": [1, [28271]]}]⟩), (5, ⟨"Struct", [tuple, ty 0]⟩),
  (6, ⟨"Enum", [result, ty 5, ty 3]⟩)]

/-- What the compiler gives for `fn stop() -> felt252 { assert(false, 'no'); 0 }`, with short
identifiers. -/
def stop : V1.Sierra where
  types := stopTypes
  libfuncs := [(0, ⟨"function_call", [fn 1]⟩), (1, ⟨"enum_init", [ty 6, json% {"Value": [1,
    [1]]}]⟩),
    (2, ⟨"store_temp", [ty 6]⟩), (3, ⟨"const_as_immediate", [ty 4]⟩), (4, ⟨"store_temp", [ty 0]⟩),
    (5, ⟨"function_call", [fn 2]⟩), (6, ⟨"array_new", [ty 0]⟩), (7, ⟨"array_append", [ty 0]⟩),
    (8, ⟨"struct_construct", [ty 1]⟩), (9, ⟨"struct_construct", [ty 3]⟩),
    (10, ⟨"store_temp", [ty 3]⟩)]
  stmts := #[.invoke 0 [] [⟨none, [0]⟩], .invoke 1 [0] [⟨none, [1]⟩], .invoke 2 [1] [⟨none, [1]⟩],
    .ret [1],
    .invoke 3 [] [⟨none, [0]⟩], .invoke 4 [0] [⟨none, [0]⟩], .invoke 5 [0] [⟨none, [1]⟩], .ret [1],
    .invoke 6 [] [⟨none, [1]⟩], .invoke 7 [1, 0] [⟨none, [2]⟩], .invoke 8 [] [⟨none, [3]⟩],
    .invoke 9 [3, 2] [⟨none, [4]⟩], .invoke 10 [4] [⟨none, [4]⟩], .ret [4]]
  funcs := [⟨0, 0, [], [6]⟩, ⟨1, 4, [], [3]⟩, ⟨2, 8, [(0, 0)], [3]⟩]
  sizes := sizesOf stopTypes

/-- `stop` with another declaration of its panic result, and `Result<felt252, felt252>` as type 7. -/
def relabelled (tag : Lean.Json) (value : Nat) : V1.Sierra :=
  let types := stopTypes.dropLast ++ [(7, ⟨"Enum", [json% {"UserType": {"id": [1]}}, ty 0, ty 0]⟩),
    (8, ⟨"Struct", [tuple, ty 7]⟩), (6, ⟨"Enum", [tag, ty value, ty 3]⟩)]
  { stop with types, sizes := sizesOf types }

/-- **Only the panic results of the corelib are read as panic results**, under the exact policy. The
first type is a user's `Result<(felt252,), (Panic, Array<felt252>)>`. `wrapped` keeps its wrapper, and
the entry is refused as well, because of the form of the type. The second is a panic result without its
name, with a value that the typing gate does not read. Its wrapper stays, so without this rule the
check would accept it for a source that returns three cells. -/
theorem lookalike_unreadable :
    let user := json% {"UserType": {"id": [1], "debug_name": "core::result::Result"}}
    let bare := json% {"UserType": {"id": [2]}}
    valueSize (relabelled user 5) .deterministic ⟨0, 0, [], [6]⟩ 6 = none ∧
    readable (relabelled user 5) .deterministic ⟨0, 0, [], [6]⟩ = false ∧
    valueSize (relabelled bare 8) .deterministic ⟨0, 0, [], [6]⟩ 6 = none ∧
    readable (relabelled bare 8) .deterministic ⟨0, 0, [], [6]⟩ = false ∧
    readable (relabelled bare 8) .deterministic ⟨0, 0, [], [7]⟩ = true := by decide +kernel

/-- One library function of `stop`, with its result. -/
private theorem step {full : Prop} {H : Sierra.RunContext} {i : Nat} {op : Impl}
    {args xs : List Nat} {V : Refine.Env Refine.Value} {vals outs vs : List Refine.Value}
    (src : sourceAt stop {} i = some (op, args, [⟨none, xs⟩]))
    (plain : op ≠ .inverse ∧ op ≠ .arrayAppend) (hd : deferredAt stop {} i = none)
    (ins : V.get args = some vals) (pre : (op.sem H).pre vals) (rel : (op.sem H).rel 0 vals outs)
    (size : outs.length = xs.length)
    (rest : Refine.Returns (recorded full stop {}) H (i + 1) ((V.drop args).setAll xs outs) vs) :
    Refine.Returns (recorded full stop {}) H i V vs :=
  .invoke (recorded_invoke src hd plain.1 plain.2) ins pre rel rfl size rest

/-- **A recorded run that panics**, with the word 'no' in memory. -/
theorem stop_runs : ∃ H vs, Refine.Returns (recorded True stop {}) H 0 [] vs ∧
    vs = [[1, 100, 101]] ∧ PanicWords H.heap vs.flatten [28271] := by
  refine ⟨⟨fun a => if a = 100 then some 28271 else none, 0⟩, _, ?_, rfl, ?_⟩
  · refine .call (rets := [[100, 101]]) (recorded_call rfl rfl) rfl ?_ rfl ?_
    · refine step rfl (by decide) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl ?_
      refine step rfl (by decide) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl ?_
      refine .call (rets := [[100, 101]]) (recorded_call rfl rfl) rfl ?_ rfl
        (.ret (recorded_ret rfl) rfl)
      refine step rfl (by decide) rfl rfl rfl ⟨rfl, rfl, 100, rfl⟩ rfl ?_
      refine .invoke (b := 0) (outs := [[100, 101]]) (recorded_append rfl rfl) rfl
        ⟨_, _, _, rfl⟩ ⟨⟨rfl, _, _, _, rfl, rfl⟩, fun _ a e v same => ?_⟩ rfl rfl ?_
      · cases same; decide +kernel
      refine step rfl (by decide) rfl rfl trivial ⟨rfl, rfl⟩ rfl ?_
      refine step rfl (by decide) rfl rfl trivial ⟨rfl, rfl⟩ rfl ?_
      refine step rfl (by decide) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl ?_
      exact .ret (recorded_ret rfl) rfl
    · refine step rfl (by decide) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl ?_
      refine step rfl (by decide) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl ?_
      exact .ret (recorded_ret rfl) rfl
  · exact ⟨by decide +kernel, [1], 100, 101, rfl, by decide +kernel, fun
      | 0, _, h => by cases h; rfl
      | _ + 1, _, h => by cases h⟩

/-- **A divisor with two limbs must be shown not to be zero.** The ranges of its limbs do not say it. -/
example :
    let limbs : List Fact := [.nonneg (.var 0), .nonneg (.sub (.num (2 ^ 128 - 1)) (.var 0)),
      .nonneg (.var 1), .nonneg (.sub (.num (2 ^ 128 - 1)) (.var 1))]
    argsOk (.nonneg (.sub (.add (.var 0) (.var 1)) (.num 1)) :: limbs) [.divisor256 0] [[.var 0, .var 1]] = true ∧
      argsOk limbs [.divisor256 0] [[.var 0, .var 1]] = false := by decide +kernel

end HairyCairoChecker.V1.SourceSierra.Controls
