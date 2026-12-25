import HairyCairoSpec.Target.Controls
import HairyCairoSpec.Target.EndToEnd
import HairyCairoSpec.Target.Words

/-! # Controls for the end-to-end pass

The pass holds for two real instructions, and each restriction of `Target.EndToEnd` is needed or
loses something that is shown here.
-/

namespace HairyCairoSpec.Target.Controls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd

variable {Q R : Type} (A : Interface Felt Q R)

/-- **The whole claim on real instructions.** -/
theorem copy_endToEnd : EndToEnd A atMost (fun o => o.isSome)
    (tariff (sierra identityCode raw) fun _ _ => 2 ^ 48) (platform plain raw plain.honestly) () copy :=
  endToEnd copy_preserved (Paced.short plain copy)
    (fun x o run => by rw [(identity_answers x o).mp run]; rfl) A

/-- **The cost clause speaks about real steps.** A tariff of zero is refused. -/
theorem free_refused {fine : Option (List Felt) → Prop} :
    ¬ EndToEnd A atMost fine (tariff (sierra identityCode raw) fun _ _ => 0)
      (platform plain raw plain.honestly) () copy := by
  intro h
  obtain ⟨⟨l, e⟩, fits⟩ := honest_fits (Q := Q) (R := R) copy_preserved 0
  obtain ⟨m, tr, o, k, shown, follows⟩ := h.correct.provable (A.answer_ok 0) fits
  obtain ⟨_, _, ⟨_, rfl⟩, le⟩ :=
    h.correct.sound (Interface.conforms_of_follows (A.answer_ok 0) follows) fits shown
  obtain ⟨_, z, _, entry, acc, _⟩ := shows_accepts fits shown
  cases entry
  cases Nat.le_zero.mp le
  have run := acc.run
  have done := acc.done
  have caller := acc.ok.caller
  cases run
  simp only [Layout.start] at done caller
  omega

/-- **The restriction to honest placements is needed.** At this placement the saved return address
lies on the first code word. A verifier admits it, and no memory fits. So `Correct` over all
placements is false for a correct program, and soundness there has to be a claim of its own. -/
theorem overlap_unprovable {K : Type} {rel : Felt → Nat → Nat → Prop} {fine : Option (List Felt) → Prop}
    {s : Component K Felt Q R (Option (List Felt))} {src : Meter s Nat} {a : K} :
    ¬ Correct A rel fine src (platform plain raw anywhere) a copy := by
  intro h
  have fits : (platform (Q := Q) (R := R) plain raw anywhere).fits copy 0 ⟨⟨10, 11, 0, 0⟩, 0⟩ :=
    ⟨⟨rfl, ⟨by decide, by decide, by decide⟩, by decide⟩, trivial⟩
  obtain ⟨m, tr, o, k, shown, _⟩ := h.provable (A.answer_ok 0) fits
  obtain ⟨_, _, _, _, acc, _⟩ := shows_accepts fits shown
  have word := (acc.loaded 0 (by decide)).symm.trans acc.ret
  exact absurd (Option.some.inj word) (by decide)

/-- **A verifier accepts more than the honest placements.** Here the range checks start 20 cells after the frame.
The memory of the Cairo VM has no gaps either, so a claim about honest placements alone says nothing about it. -/
theorem packed_legal : (Layout.mk 10 20 3 0).Ok 2 ∧ ¬ (Layout.mk 10 20 3 0).Honest 2 1 40 := by
  refine ⟨⟨by decide, by decide, by decide⟩, fun h => ?_⟩
  have := h.stackChecks
  simp only [room] at this
  omega

/-- **`SoundOnly` does not promise a run.** A program that jumps to itself for ever satisfies it and
fails the full claim. -/
theorem idle_sound {fine : Option (List Felt) → Prop} :
    SoundOnly A atMost fine (tariff (sierra identityCode raw) fun _ _ => 0)
        (platform plain raw anywhere) (fun _ => True) () [spin] ∧
      ¬ Correct A atMost fine (tariff (sierra identityCode raw) fun _ _ => 0)
        (platform plain raw plain.honestly) () [spin] := by
  have none : ∀ {place : List Instr → Felt → Layout → Prop} {x l m} {tr : Trace Q R} {o k},
      (platform (Q := Q) (R := R) plain raw place).fits [spin] x l →
      ¬ EndToEnd.Shows (platform plain raw place) [spin] x l m tr o k := by
    intro place x l m tr o k fits shown
    obtain ⟨_, z, total, entry, acc, eq⟩ := shows_accepts fits shown
    exact spin_shows_nothing raw silent x o ⟨l.layout, m, total, l.entry, k, z, entry, acc, eq⟩
  constructor
  · refine ⟨⟨trivial, show [spin].all Instr.valid = true by decide, 0, trivial⟩, fun {x} _ => ?_, ?_⟩
    · exact ⟨[], some [x], trivial, rfl, (identity_answers x _).mpr rfl⟩
    · exact fun _ _ fits shown => (none fits shown).elim
  · intro h
    obtain ⟨l, fits⟩ := h.real.2.2.2 0
    obtain ⟨_, _, _, _, shown, _⟩ := h.provable (A.answer_ok 0) fits
    exact none fits shown

/-- **What `Blurred` hides.** Two programs that panic with different words preserve each other when
panic data is not compared, and do not when it is. -/
theorem message_hidden :
    let x : Outcome := ⟨.panicked [1], 0⟩
    let y : Outcome := ⟨.panicked [2], 0⟩
    Preserves ((literal Unit Outcome).map blur) ((literal Unit Outcome).map blur) x y ∧
      ¬ Preserves (literal Unit Outcome) (literal Unit Outcome) x y := by
  constructor
  · refine ⟨⟨⟨()⟩, trivial, fun _ => ⟨_, _, rfl, rfl⟩, fun _ => nofun⟩, trivial, fun _ => nofun, ?_, ?_⟩
    · rintro _ _ ⟨_, rfl, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro _ _ ⟨_, rfl, rfl⟩
      exact ⟨_, rfl, rfl⟩
  · intro h
    have same : (⟨.panicked [2], 0⟩ : Outcome) = ⟨.panicked [1], 0⟩ := h.reflect () _ rfl
    exact absurd same (by decide)

/-- It hides nothing else: a return is not a panic, and data and gas of other endings are compared. -/
theorem blur_keeps : blur ⟨.returned [], 0⟩ ≠ blur ⟨.panicked [], 0⟩ ∧
    blur ⟨.returned [1], 0⟩ ≠ blur ⟨.returned [2], 0⟩ ∧
    blur ⟨.panicked [], 0⟩ ≠ blur ⟨.panicked [], 1⟩ ∧ blur ⟨.exhausted, 0⟩ ≠ blur ⟨.panicked [], 0⟩ := by
  decide

/-- Reads the returned cell as a pointer to the one word of a panic. -/
def pointed : Look Felt Outcome := fun _ m cells =>
  ⟨.panicked ((cells.bind fun c => payload m (c.headD 0) (c.headD 0 + 1)).getD []), 0⟩

/-- **A wrong message refutes the claim of a reader that sees memory.** On the input that is its own
load address, `copy` returns a pointer to its first instruction. A source with any other data (another
word, no word or two words) is refuted, already by soundness alone. -/
theorem wrong_words_refused {fine : Outcome → Prop} {ws : List Felt}
    (wrong : ws ≠ [Felt.ofInt ((wordsOf copy)[0]'(by decide))]) :
    ¬ SoundOnly A atMost fine
      (tariff (sierra identityCode fun _ _ => (⟨.panicked ws, 0⟩ : Outcome)) fun _ _ => 2 ^ 48)
      (platformWith plain pointed anywhere) (fun _ => True) () copy := by
  intro h
  obtain ⟨l, honest⟩ := honest_placement
  have base : (Felt.ofNat' l.base).val = l.base := small (by have := honest.ok; have := this.region; omega)
  obtain ⟨n, σ, cells, run, acc, tight, read, eq⟩ :=
    writer_completes (ins := move) (g := id) (x := Felt.ofNat' l.base) rfl (by decide) rfl raw
      (fun m s _ arg three => (read_fp (k := 3) three).trans arg) honest
  cases eq
  have full := acc.fill fun q hq => by
    obtain ⟨Q, own, _⟩ := tight q hq
    simp [own]
  have stored : σ.mem.fill l.base = some (Felt.ofInt ((wordsOf copy)[0]'(by decide))) :=
    full.loaded 0 (by decide)
  have shows : result plain (Felt.ofNat' l.base) σ.mem.fill σ.reg = some [Felt.ofNat' l.base] :=
    stackRef_mono σ.mem.fill_le read
  obtain ⟨fits, accepted⟩ := (accepts_iff (Q := Q) (R := R) (view := raw) (place := anywhere)
    (s := ⟨l, 0⟩)).mpr ⟨⟨σ.mem.fill_total, rfl, full⟩, trivial⟩
  obtain ⟨_, _, ⟨⟨_, _, _, _, same⟩, _⟩, _⟩ := h.sound (tr := []) trivial trivial (l := ⟨l, 0⟩) fits
    (.ran rfl ⟨accepted.total, accepted.loaded, accepted.run, accepted.halted, accepted.rules⟩ rfl)
  simp only [shows, pointed, Option.bind_some, List.headD_cons] at same
  rw [payload_one (base ▸ stored)] at same
  simp only [Option.getD_some, Outcome.mk.injEq, Ending.panicked.injEq, and_true] at same
  exact wrong same.symm

end HairyCairoSpec.Target.Controls
