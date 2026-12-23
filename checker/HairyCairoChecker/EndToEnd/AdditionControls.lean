import HairyCairoChecker.EndToEnd.Addition

/-!
# Refusals on real code

The words are those of the accepted `u8` artifact, or differ in one word. Every example runs a
concrete memory through `Casm.Step`, in the frame of a caller: the return address lies below the
code, and the saved `fp` is another word. The claim must fail when the range-check rule, a word, the
entry table, the reader or the price is wrong.
-/

namespace HairyCairoChecker.EndToEnd.Addition

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd HairyCairoSpec.Source.Addition
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source

/-- The caller returns to word 5 and has its frame at 36. Range checks start at 128. -/
def caller : Placement := ⟨10, 41, 36, 5, 128⟩

/-- The code of the `u8` receipt with the entry table of its certificate. -/
def compiled : Artifact := ⟨CompiledAdd.words 256 false, [some 0]⟩

/-- Every `u8` receipt is about this artifact. -/
theorem compiled_eq {bytes : ByteArray} {version : Upstream} {p : V1.Sierra} {c : V1.Casm}
    {cert : Cert} (v : AddTranslation.Verified version 8 bytes p c cert) :
    artifact c cert = compiled := by
  have h : CompiledAdd.ValidLayout p c cert v.r v.f 256 false = true := v.layout
  simp only [CompiledAdd.ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [artifact, compiled, h.1.1.2, v.function.2.2.1]

-- Follow the machine to the return address.
private def follow (mem : Memory) (halt : Nat) :
    (n : Nat) → (s : Registers) → Option {t // RunS mem (fun x => x.pc ≠ halt) n s t}
  | 0, s => some ⟨s, .done s⟩
  | n + 1, s => if h : s.pc ≠ halt then do
      let ⟨u, st⟩ ← Automatic.hop mem s
      let ⟨t, run⟩ ← follow mem halt n u
      return ⟨t, .step h st run⟩
    else none

private def store (cells : List Felt) : Memory := fun a => some (cells[a]?.getD 0)

private def back : Registers := ⟨5, 47, 36⟩

-- Checks one memory. Everything that `Accepts` asks for is recomputed except the rule.
private def shows (e : Entry (Input 8)) (b : Artifact) (i : Input 8) (cells : List Felt) (n : Nat)
    (o : Outcome) : Bool :=
  (((direct e).cells b i caller).all fun c => decide (store cells c.1 = some c.2)) &&
    match follow (store cells) 5 n (e.start b i caller) with
    | some ⟨t, _⟩ => decide (t = back ∧ ((direct e).read b i caller (store cells) n t).2.1 = o)
    | none => false

private theorem shows_accepts {e : Entry (Input 8)} {b : Artifact} {i : Input 8}
    {cells : List Felt} {n : Nat} {o : Outcome} (known : (b.entry (e.index i)).isSome)
    (h : shows e b i cells n o = true)
    (rule : RangeRule (store cells) (e.pointer i) (e.start b i caller) back) :
    ∃ k : Usage Counter, k .steps = n ∧ Shows (direct e) b i caller (store cells) [] o k := by
  simp only [shows, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨load, h⟩ := h
  split at h
  · rename_i t run _
    obtain ⟨rfl, out⟩ := of_decide_eq_true h
    have acc : Accepts (direct e) b i caller (store cells) n back :=
      ⟨fun _ => rfl, load, run, rfl, rule⟩
    refine ⟨_, ?_, .ran (by simp only [direct, known, ite_true]) acc
      ((Prod.ext ?_ (Prod.ext out rfl) :
        (direct e).read b i caller (store cells) n back = ([], o, _)))⟩
    all_goals
      simp only [direct, Entry.show]
      split <;> rfl
  · cases h

-- Code at 10, the frame of the call at 36, and one checked cell at 128.
private def layout (ws : List Int) (x y : Felt) (frame : List Felt) (checked : Felt) : List Felt :=
  let head := List.replicate 10 0 ++ ws.map Felt.ofInt ++ [0, 0] ++ [128, x, y, 36, 5] ++ frame
  head ++ List.replicate (128 - head.length) 0 ++ [checked]

private theorem segment {cells : List Felt} {o : Nat}
    (checked : (cells[128]?.getD 0).val < 2 ^ 128) (pointer : cells[36]?.getD 0 = 128)
    (returned : cells[44]?.getD 0 = 129) :
    RangeRule (store cells) (some (⟨.fp, -5⟩, 3)) ⟨o, 41, 41⟩ back := by
  have a : (128 : Felt).val = 128 := by decide
  have b : (129 : Felt).val = 129 := by decide
  intro cell q eq
  cases eq
  refine ⟨128, congrArg some pointer, by rw [a]; decide, ?_⟩
  intro Q hQ
  have : Q = 129 := Option.some.inj (hQ.symm.trans (congrArg some returned))
  subst this
  rw [a, b]
  refine ⟨by decide, by decide, fun k lo hi v hv => ?_⟩
  have : k = 128 := by omega
  subst this
  cases hv
  exact checked

private theorem legal {b : Artifact} (h : b.words.length = 24) {e : Entry (Input 8)} {i : Input 8}
    (args : (e.args i).length = 3) (room : e.room i = 6) : (direct e).fits b i caller := by
  constructor <;> simp only [h, args, room, caller] <;> decide

private theorem refuse {bytes : ByteArray} {A : Interface (Input 8) Request Reply}
    {e : Entry (Input 8)} {b : Artifact} {i : Input 8} {cells : List Felt} {n : Nat} {o : Outcome}
    (known : (b.entry (e.index i)).isSome) (fits : (direct e).fits b i caller)
    (h : shows e b i cells n o = true)
    (rule : RangeRule (store cells) (e.pointer i) (e.start b i caller) back)
    {print : Input 8 → Usage Counter} (bad : o ≠ answer 8 i ∨ print i .steps < n) :
    ¬ Correct A (within allowance) Outcome.Settled
      (tariff ((model 8).map observe) fun i _ => print i) (direct e) bytes b := by
  intro correct
  obtain ⟨k, steps, run⟩ := shows_accepts known h rule
  obtain ⟨-, _, ⟨src, rfl⟩, cost⟩ := correct.sound (tr := []) trivial fits run
  have right := (source_iff.mp src).2
  have le : k .steps ≤ print i .steps := cost .steps
  rcases bad with bad | bad
  · exact bad right
  · omega

variable {bytes : ByteArray}

/-- **The range-check rule is needed.** Without it the prover takes the overflow branch for
`255 + 0` and shows a wrong sum. So the claim depends on `air.range_check`. -/
theorem needs_rule (A : Interface (Input 8) Request Reply) :
    ¬ Correct A (within allowance) Outcome.Settled (printed 8)
      (direct { entry 8 with pointer := fun _ => none }) bytes compiled :=
  refuse (i := (⟨255, by decide⟩, ⟨0, by decide⟩)) (n := 9)
    (cells := layout compiled.words 255 0 [0, 255, -1, 129, -1, 1] (-1))
    (o := ⟨.returned [-1, 1], 0⟩) (by decide) (legal rfl rfl rfl)
    (by decide +kernel) (by intro _ _ h; cases h) (.inl (by decide +kernel))

/-- The ordinary branch stores the flag as an immediate. Here it is 1 instead of 0. -/
def wrongFlag : Artifact := { compiled with words := compiled.words.set 16 1 }

/-- One changed word that reports an overflow for `0 + 0`. -/
theorem wrong_word (A : Interface (Input 8) Request Reply) :
    ¬ Correct A (within allowance) Outcome.Settled (printed 8) (direct (entry 8)) bytes
      wrongFlag :=
  refuse (i := (⟨0, by decide⟩, ⟨0, by decide⟩)) (n := 8)
    (cells := layout wrongFlag.words 0 0 [1, Felt.ofInt (2 ^ 128 - 256), 0, 129, 0, 1]
      (Felt.ofInt (2 ^ 128 - 256))) (o := ⟨.returned [0, 1], 0⟩) (by decide) (legal rfl rfl rfl)
    (by decide +kernel) (segment (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (.inl (by decide +kernel))

/-- An entry table without the function, or one that reports no entry point for it. The host
refuses, and the source does not. -/
theorem dropped_entry (A : Interface (Input 8) Request Reply) (entries : List (Option Nat))
    (dropped : entries = [] ∨ entries = [none]) :
    ¬ Correct A (within allowance) Outcome.Settled (printed 8) (direct (entry 8)) bytes
      { compiled with entries } := by
  intro h
  have := h.refusal (i := (⟨0, by decide⟩, ⟨0, by decide⟩)) (o := ⟨.refused [], 0⟩)
    (k := fun _ => 0) (by rcases dropped with rfl | rfl <;> rfl)
  exact absurd (source_iff.mp this).2 (by decide +kernel)

/-- A reader that expects two cells sees the wrong shape. -/
theorem wrong_shape (A : Interface (Input 8) Request Reply) :
    ¬ Correct A (within allowance) Outcome.Settled (printed 8)
      (direct { entry 8 with width := fun _ => 2 }) bytes compiled :=
  refuse (i := (⟨0, by decide⟩, ⟨0, by decide⟩)) (n := 8)
    (cells := layout compiled.words 0 0 [1, Felt.ofInt (2 ^ 128 - 256), 0, 129, 0, 0]
      (Felt.ofInt (2 ^ 128 - 256))) (o := ⟨.malformed, 0⟩) (by decide) (legal rfl rfl rfl)
    (by decide +kernel) (segment (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (.inl (by decide +kernel))

/-- The printed bound is tight: eight instructions do not suffice for `255 + 1`. -/
theorem tight (A : Interface (Input 8) Request Reply) :
    ¬ Correct A (within allowance) Outcome.Settled
      (tariff ((model 8).map observe) fun _ _ => fun | .steps => 8 | .rangeChecks => 1)
      (direct (entry 8)) bytes compiled :=
  refuse (i := (⟨255, by decide⟩, ⟨1, by decide⟩)) (n := 9)
    (cells := layout compiled.words 255 1 [0, 256, 0, 129, 0, 1] 0)
    (o := answer 8 (⟨255, by decide⟩, ⟨1, by decide⟩)) (by decide) (legal rfl rfl rfl)
    (by decide +kernel) (segment (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (.inr (by decide))

/-! ## A call inside a longer run

The frame is `caller`, which has the shape of the frame of the 2.22.0 runner: the return address
lies below the code, and the range-check segment above the stack. -/

-- The caller at word 3: `call rel 7`, which writes the saved words, and a `ret` behind it. The
-- caller's own frame is zero, so the whole run ends at address 0.
private def whole : List Felt :=
  let cells := layout compiled.words 255 1 [0, 256, 0, 129, 0, 1] 0
  let code := wordsOf [⟨.call (.imm 7) true, false⟩, retInstr]
  cells.take 3 ++ code.map Felt.ofInt ++ cells.drop 6

private def pair : Input 8 := (⟨255, by decide⟩, ⟨1, by decide⟩)

private def travel (mem : Memory) : (n : Nat) → (s : Registers) → Option {t // Run mem n s t}
  | 0, s => some ⟨s, .refl s⟩
  | n + 1, s => do
    let ⟨u, st⟩ ← Automatic.hop mem s
    let ⟨t, run⟩ ← travel mem n u
    return ⟨t, .step st run⟩

private theorem travel_run {mem : Memory} {n : Nat} {s t : Registers}
    (h : (travel mem n s).map (·.1) = some t) : Run mem n s t := by
  obtain ⟨⟨_, run⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact run

private theorem whole_cells :
    ∀ c ∈ (direct (entry 8)).cells compiled pair caller, store whole c.1 = some c.2 := by
  have h : (((direct (entry 8)).cells compiled pair caller).all
    fun c => decide (store whole c.1 = some c.2)) = true := by decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- **Positive, on real code in a caller's run.** The whole trace has eleven steps: the caller's
`call`, nine steps of `255 + 1`, and the caller's `ret`. `direct_part` finds the accepted call in
it, and its range rule holds. -/
theorem caller_run : ∃ mem u, (∀ a, (mem a).isSome) ∧
    Run mem 1 ⟨3, 39, 36⟩ ((entry 8).start compiled pair caller) ∧
    Run mem 10 ((entry 8).start compiled pair caller) u ∧ u.pc = 0 ∧
    ∃ k t, k ≤ 10 ∧ Accepts (direct (entry 8)) compiled pair caller mem k t ∧ Run mem (10 - k) t u ∧
      (stackRef 3).eval mem t = some (129 :: data 8 pair) := by
  have trace : Run (store whole) 10 ((entry 8).start compiled pair caller) ⟨0, 47, 0⟩ :=
    travel_run (by decide +kernel)
  have call : Run (store whole) 1 ⟨3, 39, 36⟩ ((entry 8).start compiled pair caller) :=
    travel_run (by decide +kernel)
  obtain ⟨k, t, le, pc, -, first, rest, acc⟩ := direct_part (e := entry 8) (b := compiled)
    (i := pair)
    (f := bounds false) (legal (e := entry 8) rfl rfl rfl) (by decide) (by decide)
    (flow 8 (by decide)) (fun _ => rfl) whole_cells trace (by unfold InRange; decide)
  have known : (follow (store whole) 5 9 ((entry 8).start compiled pair caller)).map (·.1) =
      some back := by decide +kernel
  obtain ⟨⟨_, run⟩, -, rfl⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨rfl, rfl⟩ := first.arrival_unique pc run rfl
  exact ⟨_, _, fun _ => rfl, call, trace, rfl, 9, back, le, acc (segment (by decide +kernel)
    (by decide +kernel) (by decide +kernel)), rest, by decide +kernel⟩

private theorem toRun {mem : Memory} {inside : Registers → Prop} {n : Nat} {s t : Registers}
    (h : RunS mem inside n s t) : Run mem n s t := by
  induction h with
  | done => exact .refl _
  | step _ st _ ih => exact .step st ih

/-- **`part` is not vacuous**, for every accepted receipt, operand pair and legal placement. A memory
and a trace meet all of its premises, the range rule holds at the return, and the conclusion
follows. -/
theorem part_applies {bits : Nat} {bytes : ByteArray} {version : Upstream} {p : V1.Sierra}
    {c : V1.Casm} {cert : Cert} (v : AddTranslation.Verified version bits bytes p c cert)
    (extra : Extra p v.f v.r) (i : Input bits) {l : Placement}
    (legal : l.Legal c.bytecode.toList.length 3 6) :
    ∃ mem n u, (∀ a, (mem a).isSome) ∧
      (∀ x ∈ (direct (entry bits)).cells (artifact c cert) i l, mem x.1 = some x.2) ∧
      Run mem n ((entry bits).start (artifact c cert) i l) u ∧
      ¬ InRange l.base c.bytecode.toList.length u.pc ∧
      RangeRule mem (some (⟨.fp, -5⟩, 3)) ((entry bits).start (artifact c cert) i l) u ∧
      n ≤ 9 ∧ (stackRef 3).eval mem u = some ((Felt.ofNat' l.cursor + 1) :: data bits i) := by
  obtain ⟨mem, n, t, acc⟩ := (runs v extra i legal).1
  have out : ¬ InRange l.base c.bytecode.toList.length t.pc := by
    have := acc.halted; have := legal.outside
    simp only [direct, InRange] at *; omega
  obtain ⟨k, t', -, pc, -, first, -, good⟩ :=
    part v extra i legal acc.total acc.loaded (toRun acc.run) out
  obtain ⟨rfl, rfl⟩ := first.arrival_unique pc acc.run acc.halted
  exact ⟨mem, _, _, acc.total, acc.loaded, toRun acc.run, out, acc.rules, good acc.rules⟩

/-- **The rule speaks about the real return state only.** In the same memory it is false for
another final `ap`: two cells above `fp`, the slot of the returned pointer is the return address. A
theorem that asks for the rule at every `ap` would never apply here. -/
theorem other_ap : ¬ RangeRule (store whole) ((entry 8).pointer pair)
    ((entry 8).start compiled pair caller) ⟨5, 41 + 2, 36⟩ := by
  intro h
  obtain ⟨P, hP, -, bound⟩ := h _ _ rfl
  have low := (bound 5 (by decide +kernel)).1
  have : (128 : Felt) = P := Option.some.inj (Eq.trans (by decide +kernel) hP)
  subst this
  exact absurd low (by decide)

end HairyCairoChecker.EndToEnd.Addition
