import HairyCairoSpec.EndToEnd.Controls
import HairyCairoSpec.EndToEnd.Direct

/-!
# Controls for composition and for the direct platform

Composition must carry costs and progress, and must refuse a pass that loses either. The
control-flow check must refuse code whose paths it does not know. A program with two functions is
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
    forward ⟨3, [2], 3, 4, []⟩ (wordsOf [⟨.jump (.imm 9) true, false⟩, retInstr]) n 0 0 =
      false := by
  decide

/-! ## Two functions on the direct platform -/

/-- `[ap] = r; ap++`. -/
def assign (r : ResOperand) : Instr := ⟨.assertEq ⟨.ap, 0⟩ r, true⟩

/-- The first function returns its argument, the second returns 7. -/
def pair : Artifact :=
  ⟨wordsOf [assign (.deref ⟨.fp, -3⟩), retInstr, assign (.imm 7), retInstr],
    [some 0, some 2]⟩

/-- The table for both. -/
def pairBounds : Bounds := ⟨5, [1, 4], 3, 1, []⟩

/-- A function and its argument. One result, no builtin. -/
def pairEntry : Entry (Nat × Felt) where
  index i := i.1
  args i := [.word i.2]
  width _ := 1
  pointer _ := none
  room _ := 1
  finish _
    | [v] => ⟨.returned [v], 0⟩
    | _ => ⟨.malformed, 0⟩
  used _ _ _ := 0

/-- The source. A program with two functions has no third one. -/
def pairSource : Nat × Felt → Outcome
  | (0, x) => ⟨.returned [x], 0⟩
  | (1, _) => ⟨.returned [7], 0⟩
  | _ => ⟨.refused [], 0⟩

/-- Its meaning. -/
def pairMeaning : Semantics Unit (Nat × Felt) Outcome where
  admissible _ := True
  possible _ i o := o = pairSource i
  honest _ i o := o = some (pairSource i)
  honest_possible h := Option.some.inj h

/-- The right-hand side of each function, its first word and the word of its `ret`. -/
private def body : Nat → ResOperand × Nat × Nat
  | 0 => (.deref ⟨.fp, -3⟩, 0, 1)
  | _ => (.imm 7, 2, 4)

private def value (i : Nat × Felt) : Felt := if i.1 = 0 then i.2 else 7

private theorem known {i : Nat × Felt} (h : i.1 < 2) : i.1 = 0 ∨ i.1 = 1 := by omega

private theorem pair_forward {i : Nat × Felt} (h : i.1 < 2) :
    forward pairBounds pair.words 2 (pair.offset (pairEntry.index i)) 0 = true := by
  change forward pairBounds pair.words 2 (pair.offset i.1) 0 = true
  rcases known h with h | h <;> rw [h] <;> decide

-- Both functions are one assignment and a `ret`.
private theorem pieces {base : Nat} {mem : Memory} (load : Loaded mem base pair.words) (k : Nat)
    (h : k < 2) : Loaded mem (base + pair.offset k) (assign (body k).1).words := by
  have a := Ownership.loaded_at
    (code := [assign (.deref ⟨.fp, -3⟩), retInstr, assign (.imm 7), retInstr])
    load
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact a 0 (by decide)
  · exact a 2 (by decide)

variable {i : Nat × Felt} {l : Placement} {mem : Memory} {n : Nat} {t : Registers}

private theorem assign_run {r : ResOperand} {base fp o p d k : Nat}
    (valid : (assign r).valid = true)
    (piece : Loaded mem (base + o) (assign r).words) (first : o ∉ pairBounds.rets)
    (next : o + (assign r).size ∈ pairBounds.rets) (last : p ∈ pairBounds.rets)
    (run : RunS mem (pairBounds.Inside base fp) k ⟨base + o, fp, fp⟩ ⟨base + p, fp + d, fp⟩) :
    k = 1 ∧ d = 1 ∧ ∃ x, mem fp = some x ∧ r.eval mem ⟨base + o, fp, fp⟩ = some x := by
  generalize hs : (⟨base + o, fp, fp⟩ : Registers) = s at run
  generalize ht : (⟨base + p, fp + d, fp⟩ : Registers) = t at run
  cases run with
  | done =>
    subst hs
    simp only [Registers.mk.injEq] at ht
    exact (first ((show p = o by omega) ▸ last)).elim
  | @step _ _ v _ _ st rest =>
    subst hs
    obtain ⟨⟨x, cell, val⟩, pc, ap, fp'⟩ := Instr.sem_of_step valid piece st
    have hu : v = ⟨base + (o + (assign r).size), fp + 1, fp⟩ := by
      cases v
      simp only [assign, incApBy, ite_true] at pc ap fp' ⊢
      rw [pc, ap, fp', Nat.add_assoc]
    subst hu
    cases rest with
    | step inside => exact (inside.2 ⟨by simpa using next, rfl⟩).elim
    | done =>
      simp only [Registers.mk.injEq] at ht
      refine ⟨rfl, by omega, x, ?_, val⟩
      rwa [CellRef.read_ap0] at cell

private theorem pair_result (h : i.1 < 2) (legal : l.Legal pair.words.length 1 1)
    (acc : Accepts (direct pairEntry) pair i l mem n t) :
    n = 2 ∧ (stackRef 1).eval mem t = some [value i] := by
  obtain ⟨k, o, d, rfl, lt, listed, -, -, run, rfl⟩ :=
    acc.returns (f := pairBounds) legal (by decide) (Nat.le_refl 1) (pair_forward h)
  have above := legal.above
  have arg : CellRef.read mem ⟨l.base + pair.offset i.1, l.fp, l.fp⟩ ⟨.fp, -3⟩ = some i.2 := by
    have := acc.args (s := ⟨l.base + pair.offset i.1, l.fp, l.fp⟩) rfl
      (by simp only [pairEntry, List.length_cons, List.length_nil]; omega)
    simp only [pairEntry, List.length_cons, List.length_nil, paramCells, RefExpr.eval,
      List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.mapM_cons, List.mapM_nil, CellExpr.eval, Entry.cells, Arg.cell] at this
    obtain ⟨x, hx, this⟩ := Option.bind_eq_some_iff.mp this
    cases this
    exact hx
  have load : Loaded mem l.base pair.words := acc.code
  obtain ⟨rfl, rfl, x, cell, val⟩ : _ ∧ _ ∧ _ := assign_run (r := (body i.1).1)
    (o := pair.offset i.1) (by rcases known h with h | h <;> rw [h] <;> decide) (pieces load _ h)
    (by rcases known h with h | h <;> rw [h] <;> decide)
    (by rcases known h with h | h <;> rw [h] <;> decide) listed run
  have eq : x = value i := by
    refine Option.some.inj (val.symm.trans ?_)
    rcases known h with h | h <;> simp only [h, body, value, ite_true]
    · exact h ▸ arg
    · rfl
  refine ⟨rfl, ?_⟩
  rw [← eq]
  simp only [stackRef, RefExpr.eval, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, CellExpr.eval, CellRef.read,
    CellRef.addr, Registers.base]
  rw [addr_eq (by omega), Option.bind_some, show (((l.fp + 1 : Nat) : Int) + (((0 : Nat) : Int) -
    ((1 : Nat) : Int))).toNat = l.fp by omega, cell]
  rfl

private theorem pair_real (h : i.1 < 2) (legal : l.Legal pair.words.length 1 1) :
    Accepts (direct pairEntry) pair i l (EndToEnd.image pair.words l [i.2] [value i] []) 2
      ⟨l.halt, l.fp + 1, l.saved⟩ := by
  have above := legal.above
  have load : Loaded (EndToEnd.image pair.words l [i.2] [value i] []) l.base pair.words :=
    image_code
  have run := Instr.step_of_sem (ins := assign (body i.1).1)
    (s := ⟨l.base + pair.offset i.1, l.fp, l.fp⟩)
    (mem := EndToEnd.image pair.words l [i.2] [value i] [])
    (t := ⟨l.base + (pair.offset i.1 + (assign (body i.1).1).size),
    l.fp + 1, l.fp⟩) (by rcases known h with h | h <;> rw [h] <;> decide) (pieces load _ h)
    (by rcases known h with h | h <;> rw [h] <;> decide) (fun _ => rfl) (by simp only; omega)
    ⟨⟨value i, (image_read (args := [i.2]) (locals := [value i]) (room := 1) (d := 0)
      legal 3 (Nat.lt_succ_self 3) rfl).trans rfl, by
      rcases known h with h | h <;> simp only [h, body, value, ite_true]
      · exact (image_read (c := ⟨.fp, -3⟩) (args := [i.2]) (locals := [i.2])
          (room := 1) (d := 0) legal 0 (Nat.zero_lt_succ _) rfl).trans rfl
      · rfl⟩, (Nat.add_assoc _ _ _).symm, rfl, rfl⟩
  refine image_accepts (e := pairEntry) (b := pair) (i := i) (f := pairBounds) (n := 1) (d := 1)
    legal (by decide) (.step ?_ run (.done _)) ?_ nofun
  · refine ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩, fun x => ?_⟩
    · change pair.offset i.1 < 5
      rcases known h with h | h <;> rw [h] <;> decide
    · have x : l.base + pair.offset i.1 - l.base ∈ pairBounds.rets := x.1
      rw [Nat.add_sub_cancel_left] at x
      revert x
      rcases known h with h | h <;> rw [h] <;> decide
  · rcases known h with h | h <;> rw [h] <;> decide

private theorem pair_known (h : (pair.entry i.1).isSome) : i.1 < 2 :=
  Nat.lt_of_not_le fun le => absurd h (by
    simp [Artifact.entry, List.getElem?_eq_none (show pair.entries.length ≤ i.1 from le)])

private theorem pair_calls (n : Nat) (enough : 2 ≤ n) : Calls pairEntry pairMeaning () pair
    fun _ => fun | .steps => n | .rangeChecks => 0 where
  legal := by decide
  room _ := (by decide : 1 + 1 < 2 ^ 62)
  defined := ⟨⟨(0, 0)⟩, trivial, fun _ => ⟨_, rfl⟩, fun _ => nofun⟩
  settled := by
    rintro ⟨_ | _ | _, _⟩ _ rfl <;> trivial
  missing := by
    rintro ⟨_ | _ | _, _⟩ h
    · exact absurd h (by decide : ¬ pair.entry 0 = none)
    · exact absurd h (by decide : ¬ pair.entry 1 = none)
    · exact ⟨rfl, rfl⟩
  sound := by
    intro i l mem n t h legal acc
    have h := pair_known h
    obtain ⟨rfl, cells⟩ := pair_result h legal acc
    refine ⟨enough, _, cells, ?_, rfl⟩
    obtain ⟨k, x⟩ := i
    rcases known (i := (k, x)) h with h | h <;> cases h <;> rfl
  real _ _ h legal := ⟨_, _, _, pair_real (pair_known h) legal⟩

/-- The source with a printed bound on steps. -/
abbrev pairPrice (n : Nat) : Meter (closed pairMeaning : Component Unit (Nat × Felt) Request Reply
    Outcome) (Usage Counter) :=
  tariff pairMeaning fun _ _ => fun | .steps => n | .rangeChecks => 0

/-- **Positive.** The whole claim for two functions at every legal placement, from the control-flow
check, one instruction each and one memory. -/
theorem pair_receipt (A : Interface (Nat × Felt) Request Reply) :
    EndToEnd A (within allowance) Outcome.Settled (pairPrice 2) (direct pairEntry) () pair :=
  (pair_calls 2 (Nat.le_refl 2)).receipt A fun _ _ _ h g => Eq.trans h (Eq.symm g)

/-- **Costs.** The same program with a printed bound of one step. -/
theorem pair_dearer (A : Interface (Nat × Felt) Request Reply) :
    ¬ EndToEnd A (within allowance) Outcome.Settled (pairPrice 1) (direct pairEntry) () pair := by
  intro h
  have legal : (Placement.mk 1 9 0 0 10).Legal pair.words.length 1 1 := by constructor <;> decide
  obtain ⟨_, ⟨-, rfl⟩, cost⟩ := h.resources (i := (0, 5)) (tr := []) trivial legal
    (.ran rfl (pair_real (i := (0, 5)) (by decide) legal)
      (by simp only [direct, show pairEntry.width (0, 5) = 1 from rfl,
        (pair_result (i := (0, 5)) (by decide) legal (pair_real (by decide) legal)).2]; rfl))
  exact absurd (cost .steps) (by decide : ¬ 2 ≤ 1)

/-- **Frames of a real caller.** A placement with a return address below the code and a saved
`fp` in the stack of the caller, as after a `call` in the entry code of the 2.22.0 runner. The claim
covers it, and its two saved words differ. -/
theorem caller_frame :
    let l : Placement := ⟨20, 40, 33, 12, 60⟩
    (direct pairEntry).fits pair (0, 5) l ∧ ∃ mem n t, Accepts (direct pairEntry) pair (0, 5) l
      mem n t ∧ mem (l.fp - 2) = some 33 ∧ mem (l.fp - 1) = some 12 ∧ t = ⟨12, 41, 33⟩ := by
  have legal : (Placement.mk 20 40 33 12 60).Legal pair.words.length 1 1 := by
    constructor <;> decide
  exact ⟨legal, _, _, _, pair_real (by decide) legal, by decide, by decide, rfl⟩

/-- **Inside a longer trace.** Any trace that enters a function and has left the code contains the
accepted call. -/
theorem caller_trace {u : Registers} (h : i.1 < 2) (legal : l.Legal pair.words.length 1 1)
    (total : ∀ a, (mem a).isSome)
    (cells : ∀ c ∈ (direct pairEntry).cells pair i l, mem c.1 = some c.2)
    (trace : Run mem n (pairEntry.start pair i l) u)
    (out : ¬ InRange l.base pair.words.length u.pc) :
    ∃ k t, k ≤ n ∧ Accepts (direct pairEntry) pair i l mem k t ∧ Run mem (n - k) t u :=
  have ⟨k, t, le, _, _, _, rest, acc⟩ := direct_part (e := pairEntry) (f := pairBounds) legal
    (by decide) (Nat.le_refl 1) (pair_forward h) total cells trace out
  ⟨k, t, le, acc nofun, rest⟩

/-- A return address inside the code is not legal: the call would seem finished too early. -/
theorem inner_return : ¬ (Placement.mk 20 40 33 22 60).Legal pair.words.length 1 1 := by
  intro h
  exact absurd h.outside (by decide)

/-- **Entry points.** Both offsets are right, in the wrong order. -/
theorem swapped_entries (A : Interface (Nat × Felt) Request Reply) (n : Nat) :
    ¬ Correct A (within allowance) Outcome.Settled (pairPrice n) (direct pairEntry) ()
      { pair with entries := [some 2, some 0] } := by
  intro h
  have legal : (Placement.mk 1 9 0 0 10).Legal pair.words.length 1 1 := by constructor <;> decide
  -- The second function of `pair`, entered through the first entry of the changed table.
  have acc := pair_real (i := (1, 5)) (by decide) legal
  have acc' : Accepts (direct pairEntry) { pair with entries := [some 2, some 0] } (0, 5) _ _ _ _ :=
    ⟨acc.total, acc.loaded, acc.run, acc.halted, acc.rules⟩
  obtain ⟨-, _, ⟨⟨-, out⟩, -⟩, -⟩ := h.sound (i := (0, 5)) (tr := []) trivial legal
    (.ran rfl acc' (by simp only [direct, show pairEntry.width (0, 5) = 1 from rfl,
      (pair_result (i := (1, 5)) (by decide) legal acc).2]; rfl))
  exact absurd (show _ = pairSource (0, 5) from out) (by decide)

/-- An artifact without the second entry point, or with a table that reports none for it. Entry 0 is
not used instead. -/
theorem dropped_entry (A : Interface (Nat × Felt) Request Reply) (n : Nat)
    (entries : List (Option Nat)) (dropped : entries = [some 0] ∨ entries = [some 0, none]) :
    ¬ Correct A (within allowance) Outcome.Settled (pairPrice n) (direct pairEntry) ()
      { pair with entries } := by
  intro h
  have := h.refusal (i := (1, 5)) (o := ⟨.refused [], 0⟩) (k := fun _ => 0)
    (by rcases dropped with rfl | rfl <;> rfl)
  exact absurd (show _ = pairSource (1, 5) from this.2) (by decide)

end HairyCairoSpec.EndToEnd.Controls
