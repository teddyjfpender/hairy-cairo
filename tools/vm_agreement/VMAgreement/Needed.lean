import VMAgreement.Compute
import VMAgreement.Conditions
import VMAgreement.ExactRun

/-!
# Each clause of `Typed` is needed

`clause_needed` gives a witness for all sixteen clauses. In each one `Casm.Step` has the step, on a flat memory
that covers the cells. Exactly one clause fails, and cairo-vm-lean does not have the step. So no clause of
`step_exact` can be left out, and none follows from the others.
-/

namespace VMAgreement.Needed

open HairyCairoSpec
open HairyCairoSpec.Casm (encode)
open HairyCairoSpec.Casm.Segmented (Clause broken Typed)
open CairoVM (Address Value Store MachineState ExecutionProfile)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid)
open CairoVM.Runner (Reaches)
open VMAgreement.Conditions (γ flatAt covers_cells)
open VMAgreement.Differences (here code stack felt ptr assign callRel ret)

/-- `c` alone separates the two machines at some step, in profile `p`. -/
def Witness (p : ExecutionProfile) (c : Clause) : Prop :=
  ∃ (m : Store) (r t : CairoVM.Registers) (mem : Casm.Memory), Covers γ m.read mem ∧ RegistersValid r ∧
    Casm.Step mem (regs γ r) (regs γ t) ∧ broken (enabled p) (view m.read) (state r) (state t) = [c] ∧
    ¬ Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩

theorem witness {p : ExecutionProfile} {c : Clause} (xs : List (Address × Value)) (r t : CairoVM.Registers)
    (step : Casm.Step (flatAt γ xs) (regs γ r) (regs γ t))
    (stored : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2)
    (cover : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2)) (valid : RegistersValid r)
    (one : broken (enabled p) (view (cells xs)) (state r) (state t) = [c]) : Witness p c := by
  obtain ⟨m, eq⟩ := store_of xs stored
  refine ⟨m, r, t, flatAt γ xs, by rw [eq]; exact covers_cells cover, valid, step, by rw [eq]; exact one, ?_⟩
  intro there
  have typed : broken _ _ _ _ = [] := typed_of_step there
  rw [eq, one] at typed
  cases typed

/-- Evaluates a step of cairo-vm-lean, through the exact conditions. -/
theorem there {p : ExecutionProfile} {xs : List (Address × Value)} {r t : CairoVM.Registers} {m : Store}
    (eq : m.read = cells xs) {u : Casm.Registers} (step : ordinary (flatAt γ xs) (regs γ r) = some u)
    (cover : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2)) (valid : RegistersValid r)
    (same : u.pc = loc γ t.pc ∧ u.ap = loc γ t.apAddr)
    (typed : broken (enabled p) (view (cells xs)) (state r) (state t) = []) :
    Dispatch.Transition p ⟨r, m⟩ ⟨t, m⟩ := by
  refine (step_exact Conditions.fits (by rw [eq]; exact covers_cells cover) p valid).mpr
    ⟨by rw [eq]; exact typed, u.fp, ?_⟩
  rw [← same.1, ← same.2]
  exact step_of_ordinary step

/-- Evaluates a witness. -/
macro "finite" xs:term "," r:term "," t:term : tactic =>
  `(tactic| exact witness $xs $r $t (step_of_ordinary (by decide +kernel)) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel))

/-- A jump to `[fp - 1]` that ignores its other operands. -/
def jump : Casm.Instruction :=
  { assign with off0 := .ofInt (-1), dstRegister := .fp, opcode := .nop, pcUpdate := .jump }

/-- `jmp rel` by the next word, if `[ap]` is not zero. -/
def branch : Casm.Instruction :=
  { assign with op1Addr := .imm, off2 := .ofInt 1, opcode := .nop, res := .unconstrained, pcUpdate := .jnz }

/-- `[ap] = [fp - 1] + [fp - 2]` in the extension field. -/
def packed : Casm.Instruction := { assign with res := .add, off2 := .ofInt (-2), opcodeExtension := .qm31 }

/-! ## Ordinary instructions -/

/-- A pointer whose flat value is the word of an instruction. -/
theorem code_needed : Witness .base .code := by
  finite [(⟨0, 0⟩, ptr 2 (encode assign - 21)), stack 4 (felt 7), stack 5 (felt 7)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- An instruction that asserts nothing and moves nothing. No class has it. -/
theorem shape_needed : Witness .base .shape := by
  finite [code 0 (encode { assign with opcode := .nop }), stack 4 (felt 7), stack 5 (felt 7)], here,
    ⟨⟨0, 1⟩, 5, 5⟩

/-- `[ap] = [fp + 5]`, where only another segment has a cell at this flat address. -/
theorem assigned_needed : Witness .base .assigned := by
  finite [code 0 (encode { assign with off2 := .ofInt 5 }), stack 4 (felt 7), stack 5 (felt 7),
    (⟨2, 0⟩, felt 7)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- `[ap] = [[fp - 1]]`, where `[fp - 1]` is a number. -/
theorem pointer_needed : Witness .base .pointer := by
  finite [code 0 (encode { assign with op1Addr := .op0, off2 := .ofInt 0 }), stack 4 (felt 12),
    stack 1 (felt 7), stack 5 (felt 7)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- A sum of two pointers. -/
theorem sum_needed : Witness .base .sum := by
  finite [code 0 (encode { assign with res := .add, off2 := .ofInt (-2) }), stack 4 (ptr 0 3),
    stack 3 (ptr 0 4), stack 5 (felt 9)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- A pointer times a number. -/
theorem product_needed : Witness .base .product := by
  finite [code 0 (encode { assign with res := .mul, off2 := .ofInt (-2) }), stack 4 (ptr 0 3),
    stack 3 (felt 5), stack 5 (felt 20)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- A pointer and its flat number. -/
theorem equal_needed : Witness .base .equal := by
  finite [code 0 (encode assign), stack 4 (ptr 2 0), stack 5 (felt 21)], here, ⟨⟨0, 1⟩, 5, 5⟩

/-- A `call` whose two saved words are numbers. -/
theorem saved_needed : Witness .base .saved := by
  finite [code 0 (encode callRel), code 1 5, stack 5 (felt 16), stack 6 (felt 3)], here, ⟨⟨0, 5⟩, 7, 7⟩

/-- A jump to segment 2, with the same flat address as the end of segment 1. -/
theorem target_needed : Witness .base .target := by
  finite [code 0 (encode jump), stack 4 (ptr 2 0)], here, ⟨⟨1, 10⟩, 5, 5⟩

/-- A relative jump by a pointer. -/
theorem displacement_needed : Witness .base .displacement := by
  finite [code 0 (encode { jump with pcUpdate := .jumpRel }), stack 4 (ptr 0 3)], here, ⟨⟨0, 4⟩, 5, 5⟩

/-- `ap +=` a pointer. -/
theorem advance_needed : Witness .base .advance := by
  finite [code 0 (encode { jump with pcUpdate := .regular, apUpdate := .add }), stack 4 (ptr 0 3)], here,
    ⟨⟨0, 1⟩, 9, 5⟩

/-- `ap` leaves the 64-bit range. -/
theorem width_needed : Witness .base .width := by
  finite [code 0 (encode { assign with dstRegister := .fp, apUpdate := .add1 }), stack 4 (felt 7),
    stack 5 (felt 7)], ⟨⟨0, 0⟩, 2 ^ 64 - 1, 5⟩, ⟨⟨0, 1⟩, 2 ^ 64, 5⟩

/-- A `ret` to a frame in segment 2. The other machine keeps the offset 0 and reads it in segment 1. -/
theorem frame_needed : Witness .base .frame := by
  finite [code 0 (encode ret), stack 3 (ptr 2 0), stack 4 (ptr 0 7)], here, ⟨⟨0, 7⟩, 5, 10⟩

/-! ## Opcode extensions -/

/-- A packed addition in the base profile. -/
theorem extension_needed : Witness .base .extension := by
  refine witness [code 0 (encode packed), stack 3 (felt 2), stack 4 (felt 1), stack 5 (felt 3)] here
    ⟨⟨0, 1⟩, 5, 5⟩ (step_of_parts (i := packed) (d := 3) (x := 1) (y := 2) (by decide +kernel) ?_)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  exact ⟨⟨rfl, .inl rfl⟩, rfl, nofun, ⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩⟩, by decide +kernel, by decide +kernel, by
    show _ = Casm.Packed.Q.pack _
    decide +kernel⟩

/-- A packed addition of a pointer. -/
theorem packed_needed : Witness { qm31Operation := true } .packed := by
  refine witness [code 0 (encode packed), stack 3 (felt 2), stack 4 (ptr 2 0), stack 5 (felt 23)] here
    ⟨⟨0, 1⟩, 5, 5⟩ (step_of_parts (i := packed) (d := 23) (x := 21) (y := 2) (by decide +kernel) ?_)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  exact ⟨⟨rfl, .inl rfl⟩, rfl, nofun, ⟨⟨21, 0⟩, ⟨0, 0⟩⟩, ⟨⟨2, 0⟩, ⟨0, 0⟩⟩, by decide +kernel, by decide +kernel, by
    show _ = Casm.Packed.Q.pack _
    decide +kernel⟩

/-- One Blake2s block: the counter at `[fp]`, the chaining value at `[fp - 1]` and the message at `[fp - 2]`. -/
def block : Casm.Instruction :=
  { packed with res := .op1, dstRegister := .fp, opcode := .nop, opcodeExtension := .blake2s }

/-- The compression of zeros with counter 5. -/
def digest : Vector Casm.Blake.Word 8 := Casm.Blake.compress (.replicate 8 0) (.replicate 16 0) 5 false

/-- Sixteen zeros, then the output. -/
def words : List (Address × Value) :=
  ((List.range 16).map fun k => (⟨2, k⟩, felt 0)) ++
    digest.toList.zipIdx.map fun (w, k) => (⟨2, 16 + k⟩, felt (Felt.ofNat' w.toNat))

/-- A Blake2s block whose counter is a pointer. -/
theorem blake_needed : Witness { blake := true } .blake := by
  refine witness ([code 0 (encode block), stack 3 (ptr 2 0), stack 4 (ptr 2 0), stack 5 (ptr 0 4),
    stack 6 (ptr 2 16)] ++ words) ⟨⟨0, 0⟩, 6, 5⟩ ⟨⟨0, 1⟩, 6, 5⟩
    (step_of_parts (i := block) (d := 5) (x := 21) (y := 21) (by decide +kernel) ?_)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  refine ⟨⟨rfl, .inl rfl⟩, rfl, rfl, .inr rfl, 37, by decide +kernel, .replicate 8 0, .replicate 16 0, 5, ?_, ?_,
    by decide +kernel, ?_⟩
  · intro i
    exact ⟨0, by revert i; decide +kernel, by revert i; decide +kernel⟩
  · intro i
    exact ⟨0, by revert i; decide +kernel, by revert i; decide +kernel⟩
  · intro i
    exact ⟨Felt.ofNat' (digest.get i).toNat, by revert i; decide +kernel, by revert i; decide +kernel⟩

/-- **Every clause is needed.** Each of the sixteen is the only one that fails at some step of `Casm.Step` that
cairo-vm-lean does not have. -/
theorem clause_needed : ∀ c, ∃ p, Witness p c
  | .code => ⟨_, code_needed⟩
  | .shape => ⟨_, shape_needed⟩
  | .extension => ⟨_, extension_needed⟩
  | .assigned => ⟨_, assigned_needed⟩
  | .pointer => ⟨_, pointer_needed⟩
  | .sum => ⟨_, sum_needed⟩
  | .product => ⟨_, product_needed⟩
  | .equal => ⟨_, equal_needed⟩
  | .saved => ⟨_, saved_needed⟩
  | .target => ⟨_, target_needed⟩
  | .displacement => ⟨_, displacement_needed⟩
  | .advance => ⟨_, advance_needed⟩
  | .width => ⟨_, width_needed⟩
  | .frame => ⟨_, frame_needed⟩
  | .packed => ⟨_, packed_needed⟩
  | .blake => ⟨_, blake_needed⟩

/-! ## The other premises

`Conditions.overlap` is the witness for `Covers`. The premises of `Correct.named` in the main build have theirs in
`Example`. -/

/-- cairo-vm-lean steps to `t`, and `Casm.Step` does not even reach its `pc`, at the placement `β`. -/
def Astray (β : Bases) (xs : List (Address × Value)) (t : CairoVM.Registers) : Prop :=
  ∃ m : Store, Covers β m.read (flatAt β xs) ∧ Dispatch.Transition .base ⟨here, m⟩ ⟨t, m⟩ ∧
    ¬ ∃ x, Casm.Step (flatAt β xs) (regs β here) ⟨loc β t.pc, loc β t.apAddr, x⟩

theorem astray {β : Bases} {xs : List (Address × Value)} {t : CairoVM.Registers} {u v : Casm.Registers}
    (stored : ∀ p ∈ xs, p.1.Valid64 ∧ p.2.Valid64 ∧ xs.lookup p.1 = some p.2)
    (cover : ∀ p ∈ xs, flatAt β xs (loc β p.1) = some (val β p.2))
    (elsewhere : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2))
    (step : ordinary (flatAt γ xs) (regs γ here) = some u)
    (same : u.pc = loc γ t.pc ∧ u.ap = loc γ t.apAddr)
    (typed : broken (enabled .base) (view (cells xs)) (state here) (state t) = [])
    (flat : ordinary (flatAt β xs) (regs β here) = some v) (ne : loc β t.pc ≠ v.pc) : Astray β xs t := by
  obtain ⟨m, eq⟩ := store_of xs stored
  refine ⟨m, by rw [eq]; exact covers_cells cover, there eq step elsewhere (by decide) same typed, ?_⟩
  rintro ⟨x, other⟩
  exact ne (congrArg Casm.Registers.pc (other.det (step_of_ordinary flat)))

/-- **`Fits.positive`.** `jmp rel 5 if [ap] != 0`, where `[ap]` is the pointer to address 0. -/
theorem positive_needed : (∀ s, Conditions.zeroBase s + 2 ^ 64 ≤ PRIME) ∧ Astray Conditions.zeroBase
    [code 0 (encode branch), code 1 5, stack 4 (felt 0), stack 5 (ptr 2 0)]
    ⟨⟨0, 5⟩, 5, 5⟩ :=
  ⟨Conditions.zero_start.1, astray (u := ⟨6, 16, 16⟩) (v := ⟨3, 16, 16⟩) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- **`Fits.small`.** A jump to an address above the prime. -/
theorem small_needed : (∀ s, 0 < Conditions.wrapBase s) ∧ Astray Conditions.wrapBase
    [code 0 (encode jump), stack 4 (ptr 2 0)] ⟨⟨2, 0⟩, 5, 5⟩ :=
  ⟨Conditions.wrapped_address.1, astray (u := ⟨21, 16, 16⟩) (v := ⟨5, 16, 16⟩) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- **`RegistersValid`.** A `ret` with `fp = 2 ^ 64`. All cells exist, and only the register is too large. -/
theorem valid_needed : ∃ (m : Store) (r t : CairoVM.Registers) (mem : Casm.Memory), Covers γ m.read mem ∧
    Typed (enabled .base) (view m.read) (state r) (state t) ∧ Casm.Step mem (regs γ r) (regs γ t) ∧
      ¬ Dispatch.Transition .base ⟨r, m⟩ ⟨t, m⟩ := by
  let xs := [code 0 (encode ret), stack (2 ^ 64 - 2) (ptr 1 5), stack (2 ^ 64 - 1) (ptr 0 7)]
  obtain ⟨m, eq⟩ := store_of xs (by decide)
  refine ⟨m, ⟨⟨0, 0⟩, 5, 2 ^ 64⟩, ⟨⟨0, 7⟩, 5, 5⟩, flatAt γ xs,
    by rw [eq]; exact covers_cells (by decide +kernel), ?_, step_of_ordinary (by decide +kernel), ?_⟩
  · rw [eq]
    change broken _ _ _ _ = []
    decide +kernel
  · intro step
    exact absurd (valid_of_step step).2.2 (Nat.lt_irrefl _)

/-- **The return address of `run_exact`.** Here the first frame returns to address 7 and not to the target, with
its saved frame pointer in segment 2. cairo-vm-lean goes on and arrives after two steps. `Casm` takes two steps
too, and is elsewhere. -/
theorem back_needed : ∃ (m : Store) (u : CairoVM.Registers) (mem : Casm.Memory), Covers γ m.read mem ∧
    Reaches Dispatch.Transition .base ⟨2, 4⟩ 2 ⟨here, m⟩ ⟨u, m⟩ ∧
      ¬ ∃ x, Casm.Run mem 2 (regs γ here) ⟨loc γ u.pc, loc γ u.apAddr, x⟩ := by
  let xs := [code 0 (encode ret), code 7 (encode jump), stack 3 (ptr 2 4), stack 4 (ptr 0 7),
    (⟨2, 3⟩, ptr 0 2)]
  obtain ⟨m, eq⟩ := store_of xs (by decide)
  have cover : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2) := by decide +kernel
  have one : Dispatch.Transition .base ⟨here, m⟩ ⟨⟨⟨0, 7⟩, 5, 4⟩, m⟩ :=
    there eq (u := ⟨8, 16, 25⟩) (by decide +kernel) cover (by decide) (by decide) (by decide +kernel)
  have two : Dispatch.Transition .base ⟨⟨⟨0, 7⟩, 5, 4⟩, m⟩ ⟨⟨⟨2, 4⟩, 5, 4⟩, m⟩ :=
    there eq (u := ⟨25, 16, 15⟩) (by decide +kernel) cover (by decide) (by decide) (by decide +kernel)
  refine ⟨m, ⟨⟨2, 4⟩, 5, 4⟩, flatAt γ xs, by rw [eq]; exact covers_cells cover,
    .next (show (⟨0, 0⟩ : Address) ≠ ⟨2, 4⟩ by decide) one
      (.next (show (⟨0, 7⟩ : Address) ≠ ⟨2, 4⟩ by decide) two (.done rfl)), ?_⟩
  rintro ⟨x, run⟩
  have first : Casm.Step (flatAt γ xs) (regs γ here) ⟨8, 16, 25⟩ := step_of_ordinary (by decide +kernel)
  have second : Casm.Step (flatAt γ xs) ⟨8, 16, 25⟩ ⟨3, 16, 25⟩ := step_of_ordinary (by decide +kernel)
  exact absurd (congrArg Casm.Registers.pc (run.det (.step first (.step second (.refl _)))))
    (show loc γ ⟨2, 4⟩ ≠ 3 by decide)

/-- **The caller of the first frame.** A `ret` to the target, with the saved frame pointer in segment 2. All other
fields of `VMRun` hold. The flat run ends with another `fp`. -/
theorem caller_needed : ∃ (m : Store) (mem : Casm.Memory), Fits γ ∧ Covers γ m.read mem ∧ RegistersValid here ∧
    m.read ⟨1, here.fp - 1⟩ = some (.relocatable ⟨0, 7⟩) ∧
    Reaches Dispatch.Transition .base ⟨0, 7⟩ 1 ⟨here, m⟩ ⟨⟨⟨0, 7⟩, 5, 0⟩, m⟩ ∧
      ¬ Casm.Run mem 1 (regs γ here) (regs γ ⟨⟨0, 7⟩, 5, 0⟩) := by
  let xs := [code 0 (encode ret), stack 3 (ptr 2 0), stack 4 (ptr 0 7)]
  obtain ⟨m, eq⟩ := store_of xs (by decide)
  have cover : ∀ p ∈ xs, flatAt γ xs (loc γ p.1) = some (val γ p.2) := by decide +kernel
  refine ⟨m, flatAt γ xs, Conditions.fits, by rw [eq]; exact covers_cells cover, by decide,
    by rw [eq]; decide +kernel, .next (show (⟨0, 0⟩ : Address) ≠ ⟨0, 7⟩ by decide)
      (there eq (u := ⟨8, 16, 21⟩) (by decide +kernel) cover (by decide) (by decide) (by decide +kernel)) (.done rfl),
    fun run => ?_⟩
  have first : Casm.Step (flatAt γ xs) (regs γ here) ⟨8, 16, 21⟩ := step_of_ordinary (by decide +kernel)
  exact absurd (congrArg Casm.Registers.fp (run.det (.step first (.refl _)))) (by decide)

end VMAgreement.Needed
