import HairyCairoSpec.Target.Controls

/-! # Controls for the range-check rule

`assert [[fp - 4] + 0] = [fp - 3]` puts the argument into the range-check segment, and the program
returns the pointer. The verifier checks the segment only up to the returned pointer. So the
program must advance it, and an honest run fails exactly when the value is out of range.
-/

namespace HairyCairoSpec.Target.Controls

open HairyCairoSpec.Casm HairyCairoSpec.Refine

variable {O : Type}

/-- First cell of the segment. A small address, as after relocation in the reference runner. -/
def rc : Nat := 1000

/-- The arguments are the range-check pointer and a value. The pointer is returned. -/
def ranged : Abi (List Instr) Felt where
  legal p := p.all Instr.valid = true
  code := wordsOf
  entry _ _ e := e = 0
  args x := [Felt.ofNat' rc, x]
  width _ := 1
  base _ := rc
  slot _ := some 1

/-- Store the value in the segment. -/
def store : Instr := ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.fp, -4⟩ 0), false⟩
/-- Return the pointer advanced by `k` cells. -/
def advance (k : Int) : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -4⟩ (.imm k)), true⟩
/-- `k = 1` is right. `k = 0` forgets the used cell. -/
def guard (k : Int) : List Instr := [store, advance k, retInstr]

/-- One range-check cell, then the result. -/
def filler (k : Nat) : Prover (List Instr) := fun _ base m s =>
  if s.pc = base then
    (m (s.fp - 4)).bind fun p => (m (s.fp - 3)).map fun x => [(p.val, x)]
  else if s.pc = base + 1 then some [(s.ap, Felt.ofNat' (rc + k))]
  else some []

/-- The words of `guard k`, with their places. -/
theorem guard_loaded {k : Int} {m : Memory} {a : Nat} :
    Loaded m a (wordsOf (guard k)) ↔ Loaded m a store.words ∧ Loaded m (a + 1) (advance k).words ∧
      Loaded m (a + 3) retInstr.words := by
  rw [guard, loaded_cons, loaded_cons]
  have : wordsOf [retInstr] = retInstr.words := by simp [wordsOf]
  rw [this]
  exact Iff.rfl

theorem params_read {x : Felt} {m : Memory} {s : Registers}
    (h : (paramCells 2).eval m s = some [Felt.ofNat' rc, x]) :
    CellRef.read m s ⟨.fp, -4⟩ = some (Felt.ofNat' rc) ∧ CellRef.read m s ⟨.fp, -3⟩ = some x := by
  have shape : (paramCells 2).eval m s = (CellRef.read m s ⟨.fp, -4⟩).bind fun a =>
      (CellRef.read m s ⟨.fp, -3⟩).bind fun b => some [a, b] := by
    simp [paramCells, RefExpr.eval, CellExpr.eval, List.range_succ, Option.bind_assoc]
  rw [shape] at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq, and_true] at h
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
  exact ⟨ha, hb⟩

/-- **An accepted memory proves the range**, whoever wrote it. -/
theorem guard_sound (view : View Felt O) (π : Prover (List Instr)) {x : Felt} {o : O}
    (h : (casm ranged view π).possible (guard 1) x o) : x.val < 2 ^ 128 := by
  obtain ⟨l, m, _, e, n, z, rfl, acc, _⟩ := h
  have ok := acc.ok
  have frame := ok.frame
  have region := ok.region
  have caller : (l.fin < l.base ∨ l.base + 4 < l.fin) ∧ l.fin < 2 ^ 64 ∧ l.old < 2 ^ 64 := ok.caller
  obtain ⟨c1, c2, c3⟩ := guard_loaded.mp acc.loaded
  obtain ⟨pointer, value⟩ := params_read acc.params
  obtain ⟨_, t, ⟨⟨v, left, right⟩, tpc, tap, tfp⟩, rest⟩ := next (ins := store) acc.run
    (by simp only [Layout.start]; omega) acc.done (by decide) c1
  cases left.symm.trans value
  have pc1 : t.pc = l.base + 1 := tpc
  have fp1 : t.fp = l.fp := tfp
  have ap1 : t.ap = l.fp := tap
  obtain ⟨_, u, ⟨⟨w, top, sum⟩, upc, uap, ufp⟩, rest⟩ := next (ins := advance 1) rest (by omega)
    acc.done (by decide) (by rw [pc1]; exact c2)
  have pc2 : u.pc = l.base + 3 := by rw [upc, pc1]; rfl
  have fp2 : u.fp = l.fp := ufp.trans fp1
  have ap2 : u.ap = l.fp + 1 := by rw [uap, ap1]; rfl
  obtain ⟨_, y, ⟨r, f, back, _, ypc, yap, _⟩, rest⟩ := next (ins := retInstr) rest (by omega)
    acc.done rfl (by rw [pc2]; exact c3)
  rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, read_fp (by omega), fp2, acc.ret] at back
  cases back
  rw [small caller.2.1] at ypc
  cases over rest ypc
  have same : CellRef.read m t ⟨.fp, -4⟩ = some (Felt.ofNat' rc) := by
    simpa only [CellRef.read, CellRef.addr, Registers.base, fp1, Layout.start] using pointer
  have sum : some (Felt.ofNat' rc + Felt.ofInt 1) = some w := by
    simpa [advance, ResOperand.eval, DerefOrImm.eval, Operation.apply, same] using sum
  have stop : CellRef.read m z ⟨.ap, -((1 : Nat) : Int)⟩ = some (Felt.ofNat' rc + Felt.ofInt 1) := by
    have cell : m l.fp = some w := by
      have := (read_ap m t).symm.trans top
      rwa [ap1] at this
    exact (read_top (a := l.fp) (by omega)).trans (cell.trans sum.symm)
  have cell : m rc = some x := by
    have : (CellRef.read m (l.start 0) ⟨.fp, -4⟩).bind (fun p => (addr p.val 0).bind m) = some x :=
      right
    rw [pointer] at this
    exact this
  exact (acc.checked 1 rfl _ stop).valid rc (Nat.le_refl _) (by decide) x cell

theorem advance_facts : ∀ {k : Nat}, k ≤ 1 → (advance k).valid = true ∧
    some (Felt.ofNat' rc + Felt.ofInt k) = some (Felt.ofNat' (rc + k))
  | 0, _ => by decide
  | 1, _ => by decide

-- One proof, since the three steps share the same two writes and their frame facts.
/-- **The honest run, whatever the value.** It always returns. The verifier has to accept it if
the segment up to the returned pointer is in range. -/
theorem guard_run {k : Nat} (small : k ≤ 1) (x : Felt) {l : Layout} (h : l.Honest 4 2 rc) :
    ∃ σ : Config, Plays (filler k (guard k) l.base) l.fin 3 (ranged.begin (guard k) x l 0) σ ∧
      σ.reg.pc = l.fin ∧ σ.mem rc = some x ∧ (∀ a, rc < a → a < rc + room → σ.mem a = none) ∧
      CellRef.read σ.mem σ.reg ⟨.ap, -1⟩ = some (Felt.ofNat' (rc + k)) ∧
      ((k = 1 → x.val < 2 ^ 128) → Accepts ranged (guard k) x l 0 σ.mem 3 σ.reg) := by
  have honest : l.Honest (ranged.code (guard k)).length (ranged.args x).length rc := h
  have fits := h.fits
  have caller := h.ok.caller
  have frame := h.ok.frame
  have cs := h.codeStack
  have cc := h.codeChecks
  have sc := h.stackChecks
  have rooms : 1 < room := by decide
  let m₀ := initial (ranged.code (guard k)) (ranged.args x) l
  let m₁ : Memory := fun a => if a = rc then some x else m₀ a
  let m₂ : Memory := fun a => if a = l.fp then some (Felt.ofNat' (rc + k)) else m₁ a
  have load : Loaded m₀ l.base (ranged.code (guard k)) := initial_loaded l
  have free₀ : m₀ rc = none := initial_checks honest (Nat.le_refl _) (by omega)
  have top₀ : m₀ l.fp = none := initial_stack honest (Nat.le_refl _) (by omega)
  have ret : m₀ (l.fp - 1) = some (Felt.ofNat' l.fin) := initial_ret honest
  have saved : m₀ (l.fp - 2) = some (Felt.ofNat' l.old) := initial_saved honest
  have ptr : m₀ (l.fp - 4) = some (Felt.ofNat' rc) := by
    have := initial_arg honest (k := 0) (Nat.zero_lt_succ _)
    rwa [show l.fp - 2 - (ranged.args x).length + 0 = l.fp - 4 by
      show l.fp - 2 - 2 + 0 = _; omega] at this
  have arg : m₀ (l.fp - 3) = some x := by
    have := initial_arg honest (k := 1) (Nat.lt_succ_self _)
    rwa [show l.fp - 2 - (ranged.args x).length + 1 = l.fp - 3 by
      show l.fp - 2 - 2 + 1 = _; omega] at this
  have rcval : (Felt.ofNat' rc).val = rc := by decide
  have w₁ : writeAll m₀ [(rc, x)] = some m₁ := by simp [writeAll, put, free₀, m₁]
  have top₁ : m₁ l.fp = none := by
    have : l.fp ≠ rc := by omega
    simp [m₁, this, top₀]
  have w₂ : writeAll m₁ [(l.fp, Felt.ofNat' (rc + k))] = some m₂ := by
    simp [writeAll, put, top₁, m₂]
  have le₁ := writeAll_le w₁
  have le₂ := writeAll_le w₂
  have le : m₀.Le m₂ := fun a v e => le₂ a v (le₁ a v e)
  obtain ⟨c1, c2, c3⟩ := guard_loaded.mp load
  have seg₁ : m₁ rc = some x := by simp [m₁]
  have first : Tick (filler k (guard k) l.base) ⟨m₀, l.start 0⟩ ⟨m₁, ⟨l.base + 1, l.fp, l.fp⟩⟩ := by
    refine tick (a := ⟨.fp, -3⟩) (r := .doubleDeref ⟨.fp, -4⟩ 0) (inc := false) (x := x)
      (ws := [(rc, x)]) ?_ w₁ (by decide) c1 ?_ ?_ ⟨by simp only [Layout.start]; omega, by
        show (m₀ (l.fp - 1)).isSome
        rw [ret]; rfl⟩
    · simp [filler, Layout.start, ptr, arg, rcval]
    · exact (read_fp (k := 3) (by simp only [Layout.start]; omega)).trans (le₁ _ _ arg)
    · have p : CellRef.read m₁ (l.start 0) ⟨.fp, -4⟩ = some (Felt.ofNat' rc) :=
        (read_fp (k := 4) (by simp only [Layout.start]; omega)).trans (le₁ _ _ ptr)
      simp only [ResOperand.eval, p, Option.bind_some]
      exact seg₁
  have second : Tick (filler k (guard k) l.base) ⟨m₁, ⟨l.base + 1, l.fp, l.fp⟩⟩
      ⟨m₂, ⟨l.base + 3, l.fp + 1, l.fp⟩⟩ := by
    refine tick (a := ⟨.ap, 0⟩) (r := .binOp .add ⟨.fp, -4⟩ (.imm k)) (inc := true)
      (x := Felt.ofNat' (rc + k)) (ws := [(l.fp, Felt.ofNat' (rc + k))]) ?_ w₂ ?_
      (fun j hj => le₁ _ _ (c2 j hj)) ?_ ?_ ⟨by simp only; omega, by
        show (m₁ (l.fp - 1)).isSome
        rw [le₁ _ _ ret]; rfl⟩
    · simp [filler]
    · exact (advance_facts small).1
    · exact (read_ap _ _).trans (by simp [m₂])
    · have p : CellRef.read m₂ ⟨l.base + 1, l.fp, l.fp⟩ ⟨.fp, -4⟩ = some (Felt.ofNat' rc) :=
        (read_fp (k := 4) (by simp only; omega)).trans (le _ _ ptr)
      simp only [ResOperand.eval, p, Option.bind_some, DerefOrImm.eval, Option.map_some,
        Operation.apply]
      exact (advance_facts small).2
  have third : Tick (filler k (guard k) l.base) ⟨m₂, ⟨l.base + 3, l.fp + 1, l.fp⟩⟩
      ⟨m₂, ⟨l.fin, l.fp + 1, l.old⟩⟩ :=
    tick_ret (by simp [filler]) (fun j hj => le _ _ (c3 j hj)) (by simp only; omega)
      (le _ _ ret) (le _ _ saved) caller.2.1 caller.2.2
  have run : Plays (filler k (guard k) l.base) l.fin 3 (ranged.begin (guard k) x l 0)
      ⟨m₂, ⟨l.fin, l.fp + 1, l.old⟩⟩ :=
    .step (by simp only [Abi.begin, Layout.start]; omega) first
      (.step (by simp only; omega) second (.step (by simp only; omega) third (.refl _)))
  have stop : CellRef.read m₂ ⟨l.fin, l.fp + 1, l.old⟩ ⟨.ap, -1⟩ = some (Felt.ofNat' (rc + k)) :=
    (read_top (a := l.fp) rfl).trans (by simp [m₂])
  have seg : m₂ rc = some x := le₂ _ _ seg₁
  refine ⟨_, run, rfl, seg, fun a lo hi => ?_, stop, fun fine => ?_⟩
  · have ne : a ≠ l.fp := by omega
    have ne' : a ≠ rc := by omega
    simp only [m₂, m₁, ne, ne', ite_false]
    exact initial_checks honest (Nat.le_of_lt lo) hi
  · exact {
      ok := honest.ok
      loaded := fun j hj => le _ _ (load j hj)
      params := paramCells_mono le (initial_params honest 0)
      ret := le _ _ ret
      saved := le _ _ saved
      run := run.run
      done := rfl
      checked := by
        intro q hq Q read
        cases hq
        cases stop.symm.trans read
        have val : (Felt.ofNat' (rc + k)).val = rc + k := Target.Controls.small (by
          simp only [rc]; omega)
        rw [val]
        refine ⟨Nat.le_add_right _ _, by simp only [rc]; omega, fun a lo hi v hv => ?_⟩
        have one : k = 1 := by simp only [ranged] at lo; omega
        have at_ : a = rc := by simp only [ranged] at lo; omega
        subst at_
        cases hv.symm.trans seg
        exact fine one
      short := by simp only [maxGrowth]; omega }

/-- In range, the honest run completes and returns the pointer after the one used cell. -/
theorem guard_completes {x : Felt} (fine : x.val < 2 ^ 128) (view : View Felt O) {l : Layout}
    (h : l.Honest 4 2 rc) :
    Completes ranged view (filler 1) (guard 1) x l 0 (view x (some [Felt.ofNat' (rc + 1)])) := by
  obtain ⟨σ, run, _, seg, free, stop, accepted⟩ := guard_run (k := 1) (Nat.le_refl _) x h
  have val : (Felt.ofNat' (rc + 1)).val = rc + 1 := by decide
  refine ⟨3, σ, _, run, accepted fun _ => fine, ?_, ?_, rfl⟩
  · intro q hq
    cases hq
    refine ⟨_, stop, by rw [val]; exact Nat.le_succ _, fun _ => ?_, fun a lo hi => ?_⟩
    · rw [val]
      exact Option.isSome_iff_exists.mpr ⟨x, seg⟩
    · rw [val] at lo
      exact free a lo hi
  · show (stackRef 1).eval σ.mem σ.reg = _
    have shape : (stackRef 1).eval σ.mem σ.reg =
        (CellRef.read σ.mem σ.reg ⟨.ap, -1⟩).bind fun v => some [v] := by
      simp [stackRef, RefExpr.eval, CellExpr.eval, List.range_succ]
    rw [shape, stop]
    rfl

/-- **Out of range, the run returns and is refused.** This is a third kind of failure: the run is
neither stuck nor without end. -/
theorem guard_refused {x : Felt} (large : 2 ^ 128 ≤ x.val) {l : Layout} (h : l.Honest 4 2 rc) :
    Failure ranged (filler 1) (guard 1) x l 0 ∧
      Arrives (filler 1 (guard 1) l.base) l.fin (ranged.begin (guard 1) x l 0) := by
  obtain ⟨σ, run, there, seg, _, stop, _⟩ := guard_run (k := 1) (Nat.le_refl _) x h
  refine ⟨.refused run there fun ⟨acc, _⟩ => ?_, _, σ, run, there⟩
  have bad := (acc.checked 1 rfl _ stop).valid rc (Nat.le_refl _) (by decide) x seg
  omega

/-- There is a value of each kind. -/
theorem both_ranges : (Felt.ofNat' 5).val < 2 ^ 128 ∧ 2 ^ 128 ≤ (Felt.ofNat' (2 ^ 128)).val := by
  decide

/-- **Forgetting to advance the pointer.** The verifier accepts every value, so nothing is
proved about it. -/
theorem stale_unsound (view : View Felt O) (π : Prover (List Instr)) (x : Felt) :
    ∃ o, (casm ranged view π).possible (guard 0) x o := by
  obtain ⟨l, h⟩ : ∃ l : Layout, l.Honest 4 2 rc :=
    Layout.Honest.exists (by decide) (by decide) (by decide)
  obtain ⟨σ, _, _, _, _, stop, accepted⟩ := guard_run (k := 0) (Nat.zero_le _) x h
  refine ⟨_, l, σ.mem.fill, σ.mem.fill_total, 0, 3, σ.reg, rfl, (accepted nofun).fill ?_, rfl⟩
  intro q hq
  cases hq
  exact Option.isSome_iff_exists.mpr ⟨_, stop⟩

/-- The reference runner notices it: the returned pointer is not the end of the used cells. -/
theorem stale_refused (x : Felt) {l : Layout} (h : l.Honest 4 2 rc) :
    Failure ranged (filler 0) (guard 0) x l 0 := by
  obtain ⟨σ, run, there, seg, _, stop, _⟩ := guard_run (k := 0) (Nat.zero_le _) x h
  refine .refused run there fun ⟨_, tight, _⟩ => ?_
  obtain ⟨Q, own, _, _, unused⟩ := tight 1 rfl
  cases stop.symm.trans own
  have free := unused rc (by decide) (Nat.lt_add_of_pos_right (by decide))
  rw [seg] at free
  cases free

/-- A range-check segment that begins inside the code is never honest. -/
theorem no_overlap {l : Layout} {code args base : Nat} (lo : l.base ≤ base)
    (hi : base < l.base + code) : ¬ l.Honest code args base := by
  intro h
  have := h.codeChecks
  have : 0 < room := by decide
  omega

end HairyCairoSpec.Target.Controls
