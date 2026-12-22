import HairyCairoSpec.EndToEnd.Controls
import HairyCairoSpec.EndToEnd.Direct

/-!
# Controls for composition and for the direct platform

Composition must carry costs and progress, and must refuse a pass that loses either. The
control-flow check must refuse code whose paths it does not know. A two-instruction function is
an instance of the claim on the `direct` platform, so its rules and placements are satisfiable.
-/

namespace HairyCairoSpec.EndToEnd.Controls

open HairyCairoSpec.Source HairyCairoSpec.Casm HairyCairoSpec.Refine

/-! ## Vertical composition -/

/-- A pass that keeps the program and prints a cost of `n` above a cost of `k`. -/
theorem reprint {n k : Nat} (le : k ≤ n) :
    Pass host (within fun _ _ => .atMost) (steps n) (steps k) echo echo := by
  refine ⟨⟨echo_defined, trivial, echo_defined.safe, fun _ _ h => h, ?_⟩, ?_⟩
  · intro x y h
    exact (Tree.takes_run _ _ h.1 h.2).symm
  · rintro x tr o _ - ⟨run, rfl⟩
    exact ⟨_, ⟨run, rfl⟩, fun _ => le⟩

/-- **Positive.** An exact receipt behind two passes is a receipt with the first printed cost. The
three stages use two different relations. -/
theorem composed : EndToEnd host (within fun _ _ => .atMost) Outcome.Settled (steps 3)
    (machine ret (answer 97)) echo () :=
  have passes : Pass host (within fun _ _ => .atMost) (steps 3) (steps 1) echo echo := by
    refine Pass.trans ?_ (reprint (by decide : 2 ≤ 3)) (reprint (by decide : 1 ≤ 2))
    exact fun _ _ _ _ => within_trans
  identity_receipt.compose
    (fun _ _ _ _ h g c => Nat.le_trans (Nat.le_of_eq (h c)) (g c)) passes

/-- **Costs do not come for free.** Behaviour is preserved and the last stage has a receipt, but
the upper program prints a smaller cost. The composite is refused, and so is the pass. -/
theorem behaviour_alone :
    Refines host (trees Felt Request Reply Outcome) (trees Felt Request Reply Outcome) echo echo ∧
    ¬ Holds .atMost 0 echo (machine ret (answer 97)) ∧
    ¬ Pass host (within fun _ _ => .atMost) (steps 0) (steps 1) echo echo := by
  refine ⟨(reprint (Nat.le_refl 0)).observe, dearer, fun pass => dearer ?_⟩
  exact Correct.compose (low := within fun _ _ => .atMost) (fun _ _ _ _ => within_trans) pass
    (identity_receipt.weaken (fun _ _ _ _ h => h) (fun _ _ _ h c => Nat.le_of_eq (h c))
      fun _ h => h).correct

/-- **Progress.** The lower program is stuck on one input. It shows nothing wrong there, and the
pass is still refused. -/
theorem stuck_pass : ¬ Pass host (within fun _ _ => .atMost) (steps 1) (steps 1) echo
    (fun x => if x = 0 then .stuck else echo x) := by
  intro pass
  exact pass.observe.safe ⟨(0, host.answer 0), host.answer_ok 0⟩ rfl

/-- **Behaviour.** The lower program returns another word on one input. -/
theorem wrong_pass : ¬ Pass host (within fun _ _ => .atMost) (steps 1) (steps 1) echo
    (fun x => if x = 5 then echo 6 else echo x) := by
  intro pass
  have run := pass.observe.reflect_trace (i := 5) (tr := []) (o := ⟨.returned [6], 0⟩) trivial rfl
  exact absurd run (by simp only [trees, echo, Tree.takes]; decide)

/-! ## The control-flow check -/

/-- Branch on the argument, then return from one of two places. -/
def fork : List Int := wordsOf [⟨.jnz (.imm 3) ⟨.fp, -3⟩, false⟩, retInstr,
  ⟨.assertEq ⟨.ap, 0⟩ (.doubleDeref ⟨.fp, -3⟩ 0), true⟩, retInstr]

/-- Its table. -/
def forkBounds : Bounds := ⟨5, [2, 4], 3, 1, [(-3, 0)]⟩

/-- **Positive.** -/
theorem fork_forward : forward forkBounds fork 3 0 0 = true := by decide

/-- Each wrong entry of the table is refused: a missing return, a word that is no return, too
little room for `ap`, too few cells below `fp`, an unlisted pointer, too few steps. -/
theorem fork_refused :
    forward { forkBounds with rets := [2] } fork 3 0 0 = false ∧
    forward { forkBounds with rets := [2, 3, 4] } fork 3 0 0 = false ∧
    forward { forkBounds with room := 0 } fork 3 0 0 = false ∧
    forward { forkBounds with low := 2 } fork 3 0 0 = false ∧
    forward { forkBounds with pointers := [] } fork 3 0 0 = false ∧
    forward forkBounds fork 2 0 0 = false := by decide

/-- Code outside the supported form is refused with any bound up to eight steps: an endless loop, a
call, a jump to an address in memory, and a jump out of the code. -/
theorem shapes_refused : ∀ n, n < 9 →
    forward ⟨2, [], 3, 4, []⟩ spin.words n 0 0 = false ∧
    forward ⟨3, [2], 3, 4, []⟩ (wordsOf [⟨.call (.imm 2) true, false⟩, retInstr]) n 0 0 = false ∧
    forward ⟨2, [1], 3, 4, []⟩ (wordsOf [⟨.jump (.deref ⟨.fp, -3⟩) false, false⟩, retInstr])
      n 0 0 = false ∧
    forward ⟨3, [2], 3, 4, []⟩ (wordsOf [⟨.jump (.imm 9) true, false⟩, retInstr]) n 0 0 = false := by
  decide

/-! ## A function on the direct platform -/

/-- `[ap] = [fp - 3]; ap++; ret`. -/
def copy : List Int :=
  wordsOf [⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -3⟩), true⟩, retInstr]

/-- Its table. -/
def copyBounds : Bounds := ⟨2, [1], 3, 1, []⟩

/-- One argument, one result, no builtin. -/
def copyEntry : Entry Felt where
  offset _ := 0
  args x := [x]
  width _ := 1
  pointer _ := none
  place _ _ := ⟨1, 6, 7⟩
  finish
    | [v] => ⟨.returned [v], 0⟩
    | _ => ⟨.malformed, 0⟩
  used _ := 0

private theorem copy_place : (Placement.mk 1 6 7).Sound 2 2 3 1 1 := by constructor <;> decide

private theorem copy_forward : forward copyBounds copy 2 0 0 = true := by decide

private theorem copy_sound (x : Felt) : (copyEntry.place copy x).Sound copyBounds.size copy.length
    copyBounds.low copyBounds.room (copyEntry.args x).length := copy_place

private theorem copy_result {x : Felt} {mem : Memory} {n : Nat} {t : Registers}
    (acc : Accepts (direct copyEntry) copy x (copyEntry.place copy x) mem n t) :
    n ≤ 2 ∧ (stackRef 1).eval mem t = some [x] := by
  obtain ⟨k, o, d, rfl, lt, listed, -, -, body, rfl⟩ :=
    acc.returns (b := copyBounds) (fuel := 2) (copy_sound x) copy_forward
  refine ⟨lt, ?_⟩
  have o1 : o = 1 := by simpa [copyBounds] using listed
  subst o1
  have argument : mem 3 = some x := acc.loaded (3, x) (by
    simp only [direct, List.mem_append]
    exact .inl (.inl (.inr (block_cell (base := 3) (xs := [x]) (k := 0) Nat.one_pos))))
  have code : Loaded mem 1 copy := acc.code
  cases body with
  | step inside st rest =>
    obtain ⟨⟨y, stored, read⟩, pc, ap, fp⟩ := Instr.sem_of_step
      (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -3⟩), true⟩) rfl
      (fun j hj => (code j (Nat.lt_of_lt_of_le hj (by decide))).trans
        (by cases j with | zero => rfl | succ j => exact absurd hj (by simp [Instr.words, Instr.repr, mkInstruction, ResOperand.desc]))) st
    have h : mem 3 = some y := read
    rw [argument, Option.some.injEq] at h
    subst h
    have stop : ∀ {m u}, RunS mem (copyBounds.Inside 1 6) m ⟨2, 7, 6⟩ u → u = ⟨2, 7, 6⟩ := by
      intro m u run
      cases run with
      | done => rfl
      | step h _ _ => exact (h.2 (by decide)).elim
    rename_i u
    have hu : u = ⟨2, 7, 6⟩ := by
      cases u
      simp only at pc ap fp
      subst pc ap fp
      rfl
    subst hu
    have e := congrArg Registers.ap (stop rest)
    simp only [copyEntry] at e
    have cell : mem 6 = some x := stored
    simp only [stackRef, RefExpr.eval, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, CellExpr.eval, CellRef.read,
      CellRef.addr, Registers.base, copyEntry, e]
    exact congrArg (fun c => c.bind fun a => some [a]) cell

/-- The memory of an honest prover, without the halting loop. -/
private def copyMemory (x : Felt) : Memory := fun a =>
  some ((copy.map Felt.ofInt ++ [x, 7, 7, x])[a - 1]?.getD 0)

private theorem copy_first (x : Felt) : Step (copyMemory x) ⟨1, 6, 6⟩ ⟨2, 7, 6⟩ :=
  .mk (w := Felt.ofInt (copy[0]'(by decide)))
    (i := (⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -3⟩), true⟩ : Instr).repr.1)
    (o := ⟨x, 7, x, some x⟩) (dstA := 6) (op0A := 5) (op1A := 3)
    rfl (by decide) trivial (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem copy_last (x : Felt) : Step (copyMemory x) ⟨2, 7, 6⟩ ⟨7, 7, 7⟩ :=
  .mk (w := Felt.ofInt ret) (i := retInstruction) (o := ⟨7, 7, 7, some 7⟩)
    (dstA := 4) (op0A := 5) (op1A := 5)
    rfl (by decide) trivial (by decide) (by decide) rfl rfl (by decide) rfl (by decide) trivial
    (by decide) (by decide) (by decide)

private theorem copy_inside : copyBounds.Inside 1 6 ⟨1, 6, 6⟩ := ⟨by decide, by decide⟩

private theorem copy_real (x : Felt) :
    ∃ mem n t, Accepts (direct copyEntry) copy x (copyEntry.place copy x) mem n t := by
  have load : Loaded (copyMemory x) 1 copy := by
    intro k hk
    have : k < 2 := hk
    match k, this with
    | 0, _ => rfl
    | 1, _ => rfl
  exact ⟨_, _, ⟨7, 7, 7⟩, direct_real (b := copyBounds) (fuel := 2) (n := 1) (u := ⟨2, 7, 6⟩)
    (mem := copyMemory x) (copy_sound x) rfl copy_forward (fun _ => rfl) load rfl ⟨rfl, rfl⟩ nofun
    (.step copy_inside (copy_first x) (.done _)) (copy_last x) rfl (fun _ _ h => by cases h)⟩

/-- The source: return the argument. -/
def same : Semantics Unit Felt (List Felt) where
  admissible _ := True
  possible _ x v := v = [x]
  honest _ x v := v = some [x]
  honest_possible h := Option.some.inj h

/-- **Positive.** The whole claim for a function on the direct platform, from the control-flow
check, one instruction and one memory. -/
theorem copy_receipt (A : Interface Felt Request Reply) :
    EndToEnd A (within allowance) Outcome.Settled
      (tariff (same.map copyEntry.finish) fun _ _ => fun | .steps => 2 | .rangeChecks => 0)
      (direct copyEntry) () copy :=
  direct_receipt (s := same) A (fun _ => fun | .steps => 2 | .rangeChecks => 0) (by decide)
    ⟨⟨0⟩, trivial, fun _ => ⟨_, rfl⟩, fun _ => nofun⟩
    (fun _ _ _ h g => Eq.trans h (Eq.symm g)) (fun _ _ h => by cases h; exact ⟨trivial, rfl⟩)
    (fun acc => ⟨(copy_result acc).1, _, (copy_result acc).2, rfl⟩) copy_real

/-- **Costs.** The same function with a printed bound of one step. -/
theorem copy_dearer (A : Interface Felt Request Reply) :
    ¬ EndToEnd A (within allowance) Outcome.Settled
      (tariff (same.map copyEntry.finish) fun _ _ => fun | .steps => 1 | .rangeChecks => 0)
      (direct copyEntry) () copy := by
  intro h
  obtain ⟨mem, n, t, acc⟩ := copy_real 0
  obtain ⟨_, ⟨-, rfl⟩, cost⟩ := h.resources (tr := []) trivial rfl (.ran rfl acc
    (by simp only [direct, show copyEntry.width 0 = 1 from rfl, (copy_result acc).2]; rfl))
  have le : n ≤ 1 := cost .steps
  have run := acc.run
  have last := acc.halted
  have one : n = 1 := by
    cases run with
    | done => exact absurd last (by decide)
    | step => omega
  subst one
  obtain ⟨k, o, d, eq, -, listed, -, -, body, -⟩ :=
    acc.returns (b := copyBounds) (fuel := 2) (copy_sound 0) copy_forward
  have : k = 0 := by omega
  subst this
  have o1 : o = 1 := by simpa [copyBounds] using listed
  subst o1
  cases body

/-- Without a halting loop, the partial `padded` memory would not be accepted. -/
theorem copy_unpadded (x : Felt) (n : Nat) (t : Registers) :
    ¬ Accepts (direct copyEntry) copy x (copyEntry.place copy x) (copyMemory x) n t := by
  intro acc
  have h := acc.loaded (7, padding[0]'(by decide)) (List.mem_append_right _
    (block_cell (base := 7) (xs := padding) (k := 0) (by decide)))
  exact absurd (Option.some.inj h : (0 : Felt) = padding[0]'(by decide)) (by decide)

end HairyCairoSpec.EndToEnd.Controls
