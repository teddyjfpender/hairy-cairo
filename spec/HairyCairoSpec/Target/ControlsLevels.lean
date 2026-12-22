import HairyCairoSpec.EndToEnd.DirectControls
import HairyCairoSpec.Target.Controls
import HairyCairoSpec.Target.Levels
import HairyCairoSpec.Target.Platform

/-! # Controls for the connections between the three sets of definitions

Each bridge of `Levels` and `Platform` is used once on real instructions, and for each premise or
choice there is an example where the two sides differ without it.
-/

namespace HairyCairoSpec.Target.Controls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Source
open HairyCairoSpec.Simulation HairyCairoSpec.EndToEnd

variable {O : Type}

/-! ## Sierra -/

/-- **Both levels as machines of the library**, for the copy. -/
theorem copy_machines :
    Preserves (identityCode.machine.semantics.through fun i b => raw i (some b.2))
      ((plain.machine (writer id)).semantics.through fun i b => raw i b.2) () copy := by
  rw [sierra_level, casm_level]
  exact copy_preserved

/-- Ill-typed code fails as a machine too, and shows nothing. -/
theorem illTyped_machine :
    (once illTyped).machine.semantics.honest () () none ∧
      ∀ b, ¬ (once illTyped).machine.semantics.possible () () b := by
  have key := sierra_level (once illTyped) fun _ cells => cells
  obtain ⟨fails, nothing, _⟩ := no_outcome (sem := illTyped) (fun _ _ _ h _ => h) fun _ cells => cells
  rw [← key] at fails nothing
  exact ⟨fails, fun b run => nothing _ ⟨b, run, rfl⟩⟩

/-- The same program with the contexts that `accepts` admits left out. -/
def unseen : Machine Unit Felt Empty (List Felt) :=
  sierraMachine identityCode.legal identityCode.code
    (fun _ i => some (identityCode.entry i, identityCode.env i)) (fun _ _ _ => False)
    (fun _ _ _ => False) id (fun _ _ _ => []) fun _ vs r => r = vs.flatten

/-- **The contexts are part of the meaning.** Without them the level is not `sierra`: it shows
nothing. An instance of `sierraMachine` must therefore be connected by proof. -/
theorem unseen_differs :
    unseen.semantics.through (fun i b => raw i (some b.2)) ≠ sierra identityCode raw := by
  intro same
  have run := (identity_answers 0 _).mpr rfl
  rw [← same] at run
  obtain ⟨_, ⟨_, _, _, never, _⟩, _⟩ := run
  exact never

/-! ## CASM -/

/-- The adversary of the fixed-memory machine is as strong as that of `casm`: an unconstrained cell
shows every value. -/
theorem hole_fixed (π : Prover (List Instr)) (x y : Felt) :
    ((plain.fixed π).semantics.through fun i b => raw i b.2).possible hole x (some [y]) :=
  (fixed_possible (view := raw) _).mpr (hole_shows raw π x y)

/-- A prover that writes the result at one load address only. -/
def picky : Prover (List Instr) := fun p base =>
  if base = 5 * 2 ^ 60 then writer id p base else silent p base

private theorem same_plan {π ρ : Prover (List Instr)} {l : Layout} {x : Felt} {o : Option (List Felt)}
    (eq : π copy l.base = ρ copy l.base) (h : Completes plain raw π copy x l 0 o) :
    Completes plain raw ρ copy x l 0 o := by
  unfold Completes at h ⊢
  exact eq ▸ h

/-- Where the prover works. -/
private theorem works : (Layout.mk (5 * 2 ^ 60) (7 * 2 ^ 60 + 2) 0 0).Honest 2 1 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [room] <;> omega

/-- Where it writes nothing. -/
private theorem stops : (Layout.mk (5 * 2 ^ 60 + 1) (7 * 2 ^ 60 + 3) 0 0).Honest 2 1 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [room] <;> omega

/-- **Why the honest side is the staged prover.** The prover above gets stuck at most load addresses.
With memories fixed before the run the claim holds nevertheless, because a run that got stuck left
no memory. With the staged prover the claim is false. -/
theorem fixed_hides :
    Preserves (sierra identityCode raw) ((plain.fixed picky).semantics.through fun i b => raw i b.2)
      () copy ∧ ¬ Preserves (sierra identityCode raw) (casm plain raw picky) () copy := by
  constructor
  · refine ⟨identity_defined raw, show copy.all Instr.valid = true by decide,
      fun _ => fixed_never_fails, fun x o h => ?_, fun x o h => ?_⟩
    · exact (identity_answers x o).mpr (copy_reflects raw picky x o ((fixed_possible o).mp h))
    · rw [(identity_answers x o).mp h]
      refine (fixed_honest (view := raw) _).mpr ⟨_, 0, works, rfl, same_plan (π := writer id) ?_
        (writer_completes (ins := move) (g := id) rfl (by decide) rfl raw
          (fun m s _ arg three => (read_fp (k := 3) three).trans arg) works)⟩
      simp [picky]
  · intro h
    refine h.safe 0 ⟨_, stops, .inr ⟨0, rfl, fun o run => ?_⟩⟩
    refine (failure raw).mpr (missing_hint 0 stops) o (same_plan ?_ run)
    simp [picky]

/-! ## Placements, public cells and rules -/

/-- **The platform on real instructions**: over all placements and memories the copy shows its input
and nothing else, whichever prover stands on the honest side. -/
theorem copy_platform (w : EndToEnd.Prover (List Instr) Felt Request Reply Loading) (x : Felt)
    (tr : Trace Request Reply) (o : Option (List Felt)) :
    ((platform plain raw fun _ _ _ => True).component w).accepts copy x tr o ↔
      tr = [] ∧ o = some [x] := by
  refine (platform_accepts (π := writer id)).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · exact copy_reflects raw _ x o
  · rintro rfl
    exact (copy_preserved.possible_iff x _).mpr ((identity_answers x _).mpr rfl)

/-- **`direct` admits a return that `Target` does not**: to the word after the code. -/
theorem tail_return : (Placement.mk 20 40 33 25 60).Legal 5 1 1 ∧
    ¬ (layoutOf (Placement.mk 20 40 33 25 60)).Ok 5 := by
  refine ⟨by constructor <;> decide, fun h => ?_⟩
  have := h.caller.1
  simp only [layoutOf] at this
  omega

/-- **`Target` admits orders that `direct` does not.** Here an accepted run has its stack below the
code, and no legal placement has this layout. -/
theorem low_stack (x : Felt) : ∃ l : Layout, (∃ m n z, Accepts plain copy x l 0 m n z) ∧
    ∀ p args room, layoutOf p = l → ¬ p.Legal 2 args room := by
  have honest : (Layout.mk (2 ^ 62) (2 ^ 61) 0 0).Honest 2 1 0 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [room] <;> omega
  obtain ⟨n, σ, _, _, acc, _⟩ := writer_completes (ins := move) (g := id) (x := x) rfl (by decide)
    rfl raw (fun m s _ arg three => (read_fp (k := 3) three).trans arg) honest
  refine ⟨_, ⟨σ.mem, n, σ.reg, acc⟩, fun p args room eq legal => ?_⟩
  have := legal.above
  have base : p.base = 2 ^ 62 := congrArg Layout.base eq
  have fp : p.fp = 2 ^ 61 := congrArg Layout.fp eq
  omega

/-- **The range-check rules agree only if the pointer cell holds the segment base.** Here the cell
holds 0. The rule of `direct` then speaks about an empty segment at 0, and the rule of `Target`
about the segment at 5. -/
theorem wrong_pointer :
    let m : Memory := fun _ => some 0
    let s : Registers := ⟨0, 10, 10⟩
    RangeRule m (some (⟨.fp, -3⟩, 1)) s s ∧ ¬ Checked m s 5 (some 1) := by
  constructor
  · rintro cell q eq
    cases eq
    refine ⟨0, rfl, by decide, fun Q read => ?_⟩
    cases read
    exact ⟨Nat.le_refl _, by decide, fun a lo hi => absurd (Nat.lt_of_le_of_lt lo hi) (Nat.lt_irrefl _)⟩
  · intro h
    exact absurd (h 1 rfl 0 rfl).le (by decide)

/-- **One run under both definitions.** The run of `DirectControls.caller_frame`, a function called in
the frame of a caller, is an accepted run of `Target`. -/
theorem pair_target :
    ∃ m n z, EndToEnd.Accepts (direct EndToEnd.Controls.pairEntry) EndToEnd.Controls.pair (0, 5)
        ⟨20, 40, 33, 12, 60⟩ m n z ∧
      Accepts (abiOf EndToEnd.Controls.pairEntry) EndToEnd.Controls.pair ((0, 5), 60)
        ⟨20, 40, 12, 33⟩ 0 m n z := by
  obtain ⟨legal, m, n, z, acc, _⟩ := EndToEnd.Controls.caller_frame
  obtain ⟨k, _, _, rfl, lt, _⟩ := acc.returns (f := EndToEnd.Controls.pairBounds) (fuel := 3) legal
    (by decide) (by decide) (by decide)
  refine ⟨m, _, z, acc, ((direct_iff (by decide) legal (by decide) (o := 0) rfl ?_).mp
    ⟨acc, ?_⟩).2⟩
  · exact fun _ _ none => nomatch none
  · simp only [maxGrowth]; omega

end HairyCairoSpec.Target.Controls
