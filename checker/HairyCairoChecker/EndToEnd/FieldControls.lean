import HairyCairoSpec.EndToEnd.Field
import HairyCairoSpec.Air.Controls
import HairyCairoChecker.SierraCasm.AutomaticRun

/-!
# Examples for the code check of `Air/Code`

`Layout.covers` applies to a run with a call and a loop. Its premise `Deep` is necessary. The check
refuses each shape that would let a run leave the listed instructions or `Casm.Step`.
-/

namespace HairyCairoChecker.EndToEnd.FieldControls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Air
open HairyCairoChecker HairyCairoChecker.V1

private def store (cells : List Felt) : Air.Memory := fun x => cells[x.val]?.getD 0

private def travel (mem : Casm.Memory) (halt : Nat) :
    (n : Nat) → (s : Registers) → Option {t // Casm.RunS mem (fun x => x.pc ≠ halt ∧ x.pc < 2 ^ 63) n s t}
  | 0, s => some ⟨s, .done s⟩
  | n + 1, s => if h : s.pc ≠ halt ∧ s.pc < 2 ^ 63 then do
      let ⟨u, st⟩ ← Automatic.hop mem s
      let ⟨t, run⟩ ← travel mem halt n u
      return ⟨t, .step h st run⟩
    else none

-- Code at 10, the entry frame at 40 with saved words 36 and 5, and `cells` above it.
private def image (ws : List Int) (cells : List Felt) : List Felt :=
  let head := List.replicate 10 0 ++ ws.map Felt.ofInt
  head ++ List.replicate (38 - head.length) 0 ++ [36, 5] ++ cells

private theorem placed (c : Layout) (ws : List Int) (size : ws.length < 20) (low : c.low ≤ 40) :
    Placed c ws.length 10 40 5 :=
  ⟨by omega, by decide, by decide, low, .inl (by decide), by decide⟩

private theorem loaded {ws : List Int} {cells : List Felt}
    (h : ((List.range ws.length).all fun k => decide ((store (image ws cells)).lower (10 + k) =
      (ws[k]?).map Felt.ofInt)) = true) : Loaded (store (image ws cells)).lower 10 ws := by
  intro k lt
  have := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr lt))
  rwa [List.getElem?_eq_getElem lt] at this

/-! ## A call and a loop -/

/-- `call rel 3; ret`, and a function that counts down from 2 in a loop. -/
def loop : List Int :=
  wordsOf [callInstr 3, retInstr, ⟨.assertEq ⟨.ap, 0⟩ (.imm 2), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -1⟩ (.imm (-1))), true⟩,
    ⟨.jnz (.imm (-2)) ⟨.ap, -1⟩, false⟩, retInstr]

/-- Its instructions. -/
def loopLayout : Layout := ⟨[0, 2, 3, 5, 7, 9], 2, []⟩

/-- **Positive.** The check accepts the program. The model of the AIR allows a run of eight steps to the
return address, through the call and twice around the loop. `Layout.covers` then gives the run of
`Casm.Step`. `EndToEnd.forward` refuses such code. -/
theorem loop_covered : loopLayout.check loop = true ∧
    ∃ m t, Air.RunS m (fun x => x.pc ≠ Felt.ofNat' 5) 8 (.of ⟨10, 40, 40⟩) t ∧
      t = .of ⟨5, 45, 36⟩ ∧
      Casm.RunS m.lower (Within loop.length 10 40 5) 8 ⟨10, 40, 40⟩ t.regs := by
  have ok : loopLayout.check loop = true := by decide +kernel
  have run : Air.RunS (store (image loop [40, 12, 2, 1, 0])) (fun x => x.pc ≠ Felt.ofNat' 5) 8
      (.of ⟨10, 40, 40⟩) (.of ⟨5, 45, 36⟩) := by
    have known : (travel (store (image loop [40, 12, 2, 1, 0])).lower 5 8 ⟨10, 40, 40⟩).map (·.1) =
        some ⟨5, 45, 36⟩ := by decide +kernel
    obtain ⟨⟨_, run⟩, -, rfl⟩ := Option.map_eq_some_iff.mp known
    refine Air.RunS.of_casm (fun _ _ h => h) (fun x h e => h.1 ?_) run
    have big : (2 : Nat) ^ 63 < PRIME := by rw [PRIME_eq]; decide
    have e := congrArg Fin.val e
    simp only [State.of, Felt.val_ofNat'] at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact ⟨ok, _, _, run, rfl, (loopLayout.covers (saved := 36) (o := 0) ok (placed _ _ (by decide) (by decide))
    (loaded (by decide +kernel)) ⟨by decide +kernel, by decide +kernel⟩ (by decide) (.nil rfl)
    (by decide) (by decide +kernel) run).1⟩

/-! ## A pointer that the prover chooses -/

/-- `[fp + 1] = [[fp] - 1]; ret`. Nothing constrains the pointer in `[fp]`. -/
def pointer : List Int :=
  wordsOf [⟨.assertEq ⟨.fp, 1⟩ (.doubleDeref ⟨.fp, 0⟩ (-1)), false⟩, retInstr]

private def use : Instruction := (Instr.repr ⟨.assertEq ⟨.fp, 1⟩ (.doubleDeref ⟨.fp, 0⟩ (-1)), false⟩).1

private def pointerMemory : Air.Memory := store (image pointer [0, 0])

/-- **`Deep` is necessary.** The check accepts the program only if the use of the pointer is listed.
Then every premise of `Layout.covers` holds except `Deep`: the prover stores zero in the pointer cell,
and the instruction reads the cell `PRIME - 1`. The model allows a whole run to the return address, and
`Casm.Step` has no run of that length at all. No placement rule and no check of the code excludes this. -/
theorem needs_deep : (Layout.mk [0, 1] 2 []).check pointer = false ∧
    (Layout.mk [0, 1] 2 [0]).check pointer = true ∧ Placed ⟨[0, 1], 2, [0]⟩ pointer.length 10 40 5 ∧
    Loaded pointerMemory.lower 10 pointer ∧ Saved pointerMemory.lower 40 36 5 ∧
    Air.RunS pointerMemory (fun x => x.pc ≠ Felt.ofNat' 5) 2 (.of ⟨10, 40, 40⟩) (.of ⟨5, 40, 36⟩) ∧
    ∀ P t, ¬ Casm.RunS pointerMemory.lower P 2 ⟨10, 40, 40⟩ t := by
  refine ⟨by decide +kernel, by decide +kernel, placed _ _ (by decide) (by decide),
    loaded (by decide +kernel), ⟨by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
  · refine .step (t := .of ⟨11, 40, 40⟩) (by decide +kernel) (.cpu (.of use) (by decide +kernel)
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)
      (.step (t := .of ⟨5, 40, 36⟩) (by decide +kernel) (.cpu (.of retInstr.repr.1)
        (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩)
        (.done _))
  · intro P t run
    cases run with
    | step _ st =>
      obtain ⟨-, i, dec, -, above⟩ := Step.of_lower st
      have : decode (pointerMemory (State.of ⟨10, 40, 40⟩).pc).val = some use := by decide +kernel
      cases this.symm.trans dec
      exact absurd above.op1 (by decide +kernel)

/-! ## Refusals -/

/-- `jmp rel 2 if [fp - 1] != 0; ret`. -/
private def branch : Instruction :=
  { Air.Controls.jump with
    res := .unconstrained, pcUpdate := .jnz, op1Addr := .imm }

private def after (word : Nat) : List Int := [word, 2, retInstr.words[0]?.getD 0]

/-- The check accepts an ordinary conditional jump. It refuses the same word with a comparison or with
`ap += res`, which the AIR leaves ambiguous, and a word with two jump flags. It also refuses a jump and
a call through memory, a jump out of the code, an operand below the allowance, and a list of starts
that misses a successor. -/
theorem refused :
    (Layout.mk [0, 2] 9 []).check (after (encode branch)) = true ∧
    (Layout.mk [0, 2] 9 []).check (after (encode { branch with opcode := .assertEq })) = false ∧
    (Layout.mk [0, 2] 9 []).check (after (encode { branch with apUpdate := .add })) = false ∧
    (Layout.mk [0, 2] 9 []).check (after Air.Controls.twoJumps.toNat) = false ∧
    (Layout.mk [0, 1] 9 [0]).check (wordsOf [⟨.jump (.deref ⟨.fp, 0⟩) true, false⟩, retInstr]) =
      false ∧
    (Layout.mk [0, 1] 9 [0]).check (wordsOf [⟨.call (.deref ⟨.fp, 0⟩) true, false⟩, retInstr]) =
      false ∧
    (Layout.mk [0, 2, 3] 9 []).check (wordsOf [⟨.jump (.imm 3) true, false⟩, retInstr]) = false ∧
    (Layout.mk loopLayout.starts 1 []).check loop = false ∧
    (Layout.mk [0, 2, 3, 5, 7] 2 []).check loop = false := by decide +kernel

end HairyCairoChecker.EndToEnd.FieldControls
