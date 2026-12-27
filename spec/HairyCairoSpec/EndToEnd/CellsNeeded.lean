import HairyCairoSpec.EndToEnd.CellsSound

/-!
# The premises of `Accepts.realizable` are needed

`given` and `room` cannot be left out. In both programs the check accepts the code and a prover has an accepted run, but
no machine with typed cells has this run.
-/

namespace HairyCairoSpec.EndToEnd.Cells.Needed

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented HairyCairoSpec.Refine

private def ignored : Offset := .ofInt (-1)

/-- `[fp - 3] = [[ap]]; ap++`. Nothing in the program writes `[ap]`. -/
def load : Instruction :=
  ⟨.ofInt (-3), .ofInt 0, .ofInt 0, .fp, .ap, .op0, .op1, .regular, .add1, .assertEq, .stone⟩

/-- `ap += imm`. -/
def advance : Instruction :=
  ⟨ignored, ignored, .ofInt 1, .fp, .fp, .imm, .op1, .regular, .add, .nop, .stone⟩

/-- The instruction with the pointer, and a `ret`. -/
def loadWords : List Int := [encode load, encode retInstruction]

/-- The certificate says that the program does not compute the pointer in `[ap]`. -/
def loadCells : Cert where
  nodes := #[⟨0, 0, ⟨some 0, [(.fp (-3), .held .number none), (.fp (-2), .held .frame none), (.fp (-1), .held .halt none),
      (.fp 0, .held (.region 0) none)]⟩, [some 1], 0⟩,
    ⟨1, 0, ⟨some 1, [(.fp (-3), .held .number none), (.fp 0, .held (.region 0) none)]⟩, [some 0], 0⟩]
  fns := #[⟨0, some 1, [[]]⟩]
  regions := #[.number]
  low := 0
  step := 2
  tail := none
  given := [(0, .fp 0)]

/-- `ap += 2 ^ 64`, and a `ret`. -/
def farWords : List Int := [encode advance, 2 ^ 64, encode retInstruction]

/-- Its certificate. -/
def farCells : Cert where
  nodes := #[⟨0, 0, ⟨some 0, []⟩, [some 1], 0⟩, ⟨2, 0, ⟨some (2 ^ 64), []⟩, [some 0], 0⟩]
  fns := #[⟨0, some (2 ^ 64), [[]]⟩]
  regions := #[]
  low := 0
  step := 2 ^ 64
  tail := none
  given := []

/-- The check accepts both programs. -/
theorem accepted : loadCells.ok loadWords = true ∧ loadCells.starts [.number] 0 0 = true ∧
    farCells.ok farWords = true ∧ farCells.starts [.number] 0 0 = true := by decide +kernel

/-- Both programs are functions with one word as argument and no result. -/
def entry : Entry Unit where
  index _ := 0
  args _ := [.word 0]
  width _ := 0
  pointer _ := none
  room _ := 0
  finish _ _ := ⟨.returned [], 0⟩
  used _ _ _ := 0

/-- The code at 1, the frame at 7. -/
def place : Placement := ⟨1, 7, 9, 20, 10⟩

/-- A memory with the public cells for `ws`, and 0 elsewhere. -/
def memory (ws : List Int) : Memory := fun a =>
  some (if a = 5 then 9 else if a = 6 then 20 else if a = 0 then 0 else (ws[a - 1]?.map Felt.ofInt).getD 0)

private theorem cells (ws : List Int) (len : ws.length ≤ 3) :
    ∀ c ∈ (direct entry).cells ⟨ws, [some 0]⟩ () place, memory ws c.1 = some c.2 := by
  intro c h
  simp only [direct, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | rfl | rfl
  · obtain ⟨k, lt, rfl⟩ := block_mem h
    have small : k < ws.length := by simpa using lt
    have at5 : ¬ 1 + k = 5 := by omega
    have at6 : ¬ 1 + k = 6 := by omega
    change memory ws (1 + k) = _
    simp [memory, at5, at6, small]
  · obtain ⟨k, lt, rfl⟩ := block_mem h
    simp only [Entry.cells, entry, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at lt
    obtain rfl : k = 0 := by omega
    simp [memory, place, entry, Entry.cells, Arg.cell, show ws.length ≤ 3 from len]
  · exact (by decide : some (9 : Felt) = some (Felt.ofNat' 9))
  · exact (by decide : some (20 : Felt) = some (Felt.ofNat' 20))

/-- The `ret` of the first frame. -/
private theorem back {mem : Memory} {pc ap : Nat} (code : mem pc = some (Felt.ofInt (encode retInstruction))) (h5 : mem 5 = some 9) (h6 : mem 6 = some 20) :
    Casm.Step mem ⟨pc, ap, 7⟩ ⟨20, ap, 9⟩ :=
  .mk (i := retInstruction) (o := ⟨9, 20, 20, some 20⟩) (dstA := 5) (op0A := 6) (op1A := 6) code (by decide +kernel) trivial
    (by decide : addr 7 (-2) = some 5) (by decide : addr 7 (-1) = some 6) h5 h6 (by decide : addr 7 (-1) = some 6) h6
    (by decide) trivial (by decide : some (20 : Felt).val = some 20) rfl (by decide : (9 : Felt).val = 9)

/-- **A prover can choose the address 0.** Then flat memory reads the cell 0, and a typed machine has no such address. The
code passes the check, the placement is legal, and there is room. So `given` is needed: the address must lie above
`low`. -/
theorem given_needed : ∃ mem t, place.Legal loadWords.length 1 0 ∧ Above place ∧
    loadCells.low < place.cursor ∧ place.cursor + 2 * loadCells.step < 2 ^ 63 ∧
    Accepts (direct entry) ⟨loadWords, [some 0]⟩ () place mem 2 t ∧
    ¬ Realizable (· == .stone) mem 2 (entry.start ⟨loadWords, [some 0]⟩ () place) t place.halt := by
  have w0 : memory loadWords 1 = some (Felt.ofInt (encode load)) := by decide +kernel
  have dec : decode (Felt.ofInt (encode load)).val = some load := by decide +kernel
  have step : Casm.Step (memory loadWords) ⟨1, 7, 7⟩ ⟨2, 8, 7⟩ :=
    .mk (i := load) (o := ⟨0, 0, 0, some 0⟩) (dstA := 4) (op0A := 7) (op1A := 0) w0 dec trivial (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) rfl (by decide) rfl rfl
  refine ⟨memory loadWords, ⟨20, 8, 9⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide,
    ⟨fun _ => rfl, cells _ (by decide), .step (by decide) step (.step (by decide) (back (by decide +kernel) rfl rfl) (.done _)),
      rfl, fun _ _ h => nomatch h⟩, ?_⟩
  rintro ⟨β, m, target, s, u, r⟩
  have run := r.run
  cases run with
  | step _ typed _ _ _ =>
    obtain ⟨w, i, d, a, b, p, code, dec', -, -, -, ha, hp, hb, -⟩ := typed_iff.mp typed
    have pc := congrArg Registers.pc r.start
    have ap := congrArg Registers.ap r.start
    simp only [State.flat] at pc ap
    have here := r.covers _ _ code
    rw [pc] at here
    cases w0.symm.trans here
    cases dec.symm.trans dec'
    -- The operand is the cell at `ap`, which holds 0.
    have a0 := r.covers ⟨1, s.ap⟩ a ha
    rw [show Pointer.flat β ⟨1, s.ap⟩ = 7 from ap] at a0
    have zero : a.flat β = 0 := (Option.some.inj ((by decide +kernel : memory loadWords 7 = some 0).symm.trans a0)).symm
    cases a with
    | number => cases hp
    | pointer q =>
      cases hp
      obtain ⟨xs, fin⟩ := r.real
      have q0 : m p = some b := by
        have zero : load.off2.val = 0 := by decide
        simpa [Store.at, Pointer.move, zero] using hb
      have small := (fin _ _ q0).2.1.2.2
      have pos := r.placed.positive p.segment
      have top := r.placed.small p.segment
      have zero := congrArg Fin.val zero
      simp only [Cell.flat, Pointer.flat] at zero
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at zero
      change β p.segment + p.offset = 0 at zero
      omega

/-- **A run can leave the 64-bit addresses.** The code passes the check with `step = 2 ^ 64`, and nothing is `given`. So
`room` is needed. -/
theorem room_needed : ∃ mem t, place.Legal farWords.length 1 0 ∧ Above place ∧ farCells.given = [] ∧
    Accepts (direct entry) ⟨farWords, [some 0]⟩ () place mem 2 t ∧
    ¬ Realizable (· == .stone) mem 2 (entry.start ⟨farWords, [some 0]⟩ () place) t place.halt := by
  have w0 : memory farWords 1 = some (Felt.ofInt (encode advance)) := by decide +kernel
  have dec : decode (Felt.ofInt (encode advance)).val = some advance := by decide +kernel
  have step : Casm.Step (memory farWords) ⟨1, 7, 7⟩ ⟨3, 7 + 2 ^ 64, 7⟩ :=
    .mk (i := advance) (o := ⟨20, 20, Felt.ofInt (2 ^ 64), some (Felt.ofInt (2 ^ 64))⟩) (dstA := 6) (op0A := 6) (op1A := 2) w0 dec trivial
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide) trivial (by decide)
      (by decide +kernel) rfl
  refine ⟨memory farWords, ⟨20, 7 + 2 ^ 64, 9⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, rfl,
    ⟨fun _ => rfl, cells _ (by decide), .step (by decide) step (.step (by decide) (back (by decide +kernel) rfl rfl) (.done _)),
      rfl, fun _ _ h => nomatch h⟩, ?_⟩
  rintro ⟨β, m, target, s, u, r⟩
  have run := r.run
  cases run with
  | @step _ _ t _ x _ typed flat _ _ =>
    have wide := (typed_width typed).2.1
    rw [r.start] at flat
    have ap : β 1 + t.ap = 7 + 2 ^ 64 := by
      cases flat with
      | mk fetch dec' _ _ _ _ _ at1 val res _ _ next _ =>
        cases w0.symm.trans fetch
        cases dec.symm.trans dec'
        cases Option.some.inj ((by decide : op1AddressOf .imm ⟨1, 7, 7⟩ 0 1 = some 2).symm.trans at1)
        have imm := Option.some.inj ((by decide +kernel : memory farWords 2 = some (Felt.ofInt (2 ^ 64))).symm.trans val)
        have res := res
        simp only [vmRes, computeRes, advance] at res
        rw [← imm] at res
        have sum : addr 7 (Felt.ofInt (2 ^ 64)).val = some (7 + 2 ^ 64) := by decide +kernel
        simp only [nextAp, advance, res] at next
        exact Option.some.inj (next.symm.trans sum)
    have here := congrArg Registers.ap r.start
    change β 1 + s.ap = 7 at here
    omega

end HairyCairoSpec.EndToEnd.Cells.Needed
