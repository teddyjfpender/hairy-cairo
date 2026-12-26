import HairyCairoSpec.Improve.CarryControls

/-!
# A property of all runs of the old program that the new one does not have

The program is a small model, written by hand and not compiled. It tries to withdraw 100 and returns 1. If that fails it tries
to withdraw 150 and returns 7, and if that fails too it returns 2. Whoever cannot pay 100 cannot pay 150, so **no run of it
returns 7**, at any amount of gas and against any host (`old_never`). The new program is the same, but its second test
takes 90. The checker accepts it as an improvement (`improvement`), because the old program is out of gas there. With 95 it
returns 7 (`new_does`).

So "it never returns 7" is true for all runs of the old program and false for the new one. It does not see gas (`never_blind`).
What fails is the premise of `Cheaper.carry_blind`: the old program has a path to 7 if one ignores what the gas tests
say (`old_path`), and no run takes this path. A proof about all accepted runs of the CASM of an original has the same gap,
because each of them is a run of the original at some amount of gas. `Improve/Realized` in the checker states the missing
condition, that each path is realized, and proves it for a class of programs without gas tests.

This model is about Sierra values. That a compiled program behaves so is not proved here.
-/

namespace HairyCairoSpec.Improve.RealizedControls

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve.CarryControls (call Forced only_run)
open HairyCairoSpec.Simulation (Listing Row Lts)

private def decl : Nat → Option Decl
  | 0 => some (.known .withdraw)
  | 1 => some (.known (.const (.word 1)))
  | 2 => some (.known (.const (.word 2)))
  | 7 => some (.known (.const (.word 7)))
  | _ => none

/-- Both programs. They differ in the second charge only. -/
def code : Listing where
  funcs := #[(0, [0, 1])]
  rows := #[
    .op 0 0 [0, 1] [(1, [2, 3]), (3, [2, 3])],
    .op 1 1 [] [(2, [4])],
    .ret [2, 3, 4],
    .op 0 3 [2, 3] [(4, [5, 6]), (6, [5, 6])],
    .op 7 4 [] [(5, [4])],
    .ret [5, 6, 4],
    .op 2 6 [] [(5, [4])]]

/-- The first test takes 100 and the second one `n`. -/
def charge (n : Nat) : Tariff := ⟨fun i => if i = 0 then 100 else if i = 3 then n else 0, fun _ => []⟩

/-- There are no other operations. -/
private def others : Others where
  accept _ _ _ _ := False
  run _ _ := none
  sound := nofun
  apply _ _ := none
  earned _ _ := 0
  request _ _ := none
  reply _ _ _ := none

private theorem shaped : others.Shaped decl := by
  intro lib widths h
  match lib, h with
  | 0, h | 1, h | 2, h | 7, h => cases h
  | 3, h | 4, h | 5, h | 6, h | _ + 8, h => cases h

/-- The last result is what the program returns. -/
def decode : List Val → Ending
  | [_, _, .word n] => .returned [Felt.ofNat' n]
  | _ => .malformed

private abbrev meaning : Model Val := model others decl

/-- The old program. -/
def old : Level Listing {i // (fun _ : Input Val => True) i} :=
  level meaning decode (fun _ => True) ((charge 150).price fun _ => 0)

/-- The new program. -/
def new : Level Listing {i // (fun _ : Input Val => True) i} :=
  level meaning decode (fun _ => True) ((charge 90).price fun _ => 0)

private def node (at_ : Nat) (xs : List Nat) (tag : Tag) (rank : Nat := 0) : Node :=
  ⟨at_, at_, params xs, params xs, [], [], [], [], tag, [], [], rank, 0⟩

private def graph : Array Node := #[
  node 0 [0, 1] (.op [1, 3]),
  node 1 [2, 3] (.op [2]),
  node 2 [2, 3, 4] .ret,
  node 3 [2, 3] (.op [4, 6]),
  node 4 [5, 6] (.op [5]),
  node 5 [5, 6, 4] .ret,
  node 6 [5, 6] (.op [5])]

/-- The checker accepts the new program. -/
theorem checked :
    accepts Rules.library decl code code (charge 150) (charge 90) Laws.library #[] graph 8 [0] = true := by
  decide +kernel

/-- **The new program is an improvement of the old one.** -/
theorem improvement (σ : Starved) : Cheaper σ (fun i => Lossless σ i.1.host) old new code code :=
  (accepted checked shaped (fun _ => 0) decode).cheaper

private theorem forced : Forced meaning := by
  intro lib act h
  match lib with
  | 0 => cases h; trivial
  | 1 | 2 | 7 => cases h; exact fun _ _ _ r => r
  | 3 | 4 | 5 | 6 | _ + 8 => cases h

/-- What a call with `gas` shows if the second test takes `n`. -/
def expected (n gas : Nat) : Shown :=
  if 100 ≤ gas then ([], ⟨.returned [1], gas - 100⟩)
  else if n ≤ gas then ([.short], ⟨.returned [7], gas - n⟩)
  else ([.short, .short], ⟨.returned [2], gas⟩)

private theorem code_runs (n gas : Nat) (host : EndToEnd.Env Request Reply) :
    Simulation.runNext (next meaning decode host ((charge n).price fun _ => 0) code) 9
    ⟨0, .ofList [0, 1] [.token, .token], [], ⟨gas, []⟩⟩ = some (expected n gas) := by
  have first : (charge n).price (fun _ => 0) 0 = 100 := rfl
  have second : (charge n).price (fun _ => 0) 3 = n := rfl
  by_cases rich : 100 ≤ gas <;> by_cases enough : n ≤ gas <;>
  simp [Simulation.runNext, next, code, model, decl, Op.act, Act.eval, first, second, expected, rich, enough, decode,
    Op.run, Refine.Env.ofList, Refine.Env.setAll, Refine.Env.set, Refine.Env.get, Refine.Env.find?, Refine.Env.drop] <;>
  decide

/-- **The old program shows exactly this**, at any amount of gas and against any host. -/
theorem old_shows {gas : Nat} {host : EndToEnd.Env Request Reply} {x : Shown} :
    old.real.possible code (call gas host) x ↔ x = expected 150 gas := by
  refine ⟨fun h => (only_run forced rfl ((Level.finished _).mp h) (code_runs 150 gas host)).2 _ rfl, ?_⟩
  rintro rfl
  exact old.real.honest_possible (run_sound meaning decode _ ⟨_, rfl, rfl, rfl⟩ (code_runs 150 gas host))

/-- **And the new one this.** -/
theorem new_shows {gas : Nat} {host : EndToEnd.Env Request Reply} {x : Shown} :
    new.real.possible code (call gas host) x ↔ x = expected 90 gas := by
  refine ⟨fun h => (only_run forced rfl ((Level.finished _).mp h) (code_runs 90 gas host)).2 _ rfl, ?_⟩
  rintro rfl
  exact new.real.honest_possible (run_sound meaning decode _ ⟨_, rfl, rfl, rfl⟩ (code_runs 90 gas host))

/-- The call does not return 7. -/
def Never (x : Observation) : Prop := x.2.ending ≠ .returned [7]

theorem never_blind : GasBlind Never := fun _ _ same has => by
  simp only [content, Prod.mk.injEq] at same
  exact fun seven => has (same.2.trans seven)

/-- **True for every run of the old program**, at any amount of gas and against any host. -/
theorem old_never (gas : Nat) (host : EndToEnd.Env Request Reply) {x : Shown}
    (run : old.real.possible code (call gas host) x) : Never (observed x) := by
  cases old_shows.mp run
  simp only [Never, observed, expected]
  split
  · exact fun eq => absurd (Ending.returned.inj eq) (by decide)
  · split
    · omega
    · exact fun eq => absurd (Ending.returned.inj eq) (by decide)

/-- **False for the new program**, which returns 7 with 95. -/
theorem new_does (host : EndToEnd.Env Request Reply) :
    ∃ x, new.real.possible code (call 95 host) x ∧ ¬ Never (observed x) :=
  ⟨_, new_shows.mpr rfl, fun never => never rfl⟩

/-- **The path that no run of the old program takes.** The premise of `Cheaper.carry_blind` asks about it. -/
theorem old_path (host : EndToEnd.Env Request Reply) :
    ∃ x : Shown, old.free code (call 95 host) (x.1, some x.2) ∧ ¬ Never (observed x) :=
  Classical.byContradiction fun none => by
    obtain ⟨x, run, seven⟩ := new_does host
    exact seven ((improvement fun _ => false).carry_blind never_blind
      (fun x path => Classical.byContradiction fun no => none ⟨x, path, no⟩) run)

end HairyCairoSpec.Improve.RealizedControls
