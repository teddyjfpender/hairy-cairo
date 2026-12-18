import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Sierra.Libfuncs.Prices

/-! # Dynamic builtin prices

Apply each count from the verifier's vector to the actual price in the
requested slot of the supplied runtime table. The CASM accumulator is
proved equivalent to the integer sum modulo the prime for any number
of slots. No-wrap is only needed to prove withdrawal succeeds exactly
when affordable.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem price_plus (x : Felt) (n : Nat) :
    x + Felt.ofNat' n = Felt.ofNat' (n + x.val) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Nat.add_comm n,
    Nat.add_mod_mod]

theorem price_times (x : Felt) (n : Nat) :
    x * Felt.ofInt n = Felt.ofNat' (x.val * n) := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.ofInt_natCast, Felt.val_ofNat', Felt.val_ofNat',
    Nat.mul_mod_mod]

theorem price_add (x n : Nat) :
    Felt.ofNat' x + Felt.ofNat' n = Felt.ofNat' (n + x) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_comm n,
    ← Nat.add_mod]

/-- The next free temporary and the accumulated charge. The initial
charge is an immediate. After each addition it is a stack cell. -/
structure Charge where
  /-- Temporary index relative to entry ap. -/
  next : Nat
  /-- Reference to the current sum. -/
  value : DerefOrImm

namespace Charge

/-- Ask for the verifier's constant before reading the first price. -/
def start (offset k : Nat) : Charge := ⟨offset, .imm k⟩

/-- Read one slot, multiply if needed, accumulate the result. -/
def step (state : Charge) (table : CellRef) (term : Nat × Nat) : Checks × Charge :=
  let i := state.next
  let read := atPtr (tmp i) table term.1 true
  if term.2 = 1 then
    ([read, plus (tmp (i+1)) (tmp i) state.value], ⟨i+2, .deref (tmp (i+1))⟩)
  else
    ([read, times (tmp (i+1)) (tmp i) (.imm term.2), plus (tmp (i+2)) (tmp (i+1)) state.value],
      ⟨i+3, .deref (tmp (i+2))⟩)

/-- Build the price computation in precost order, retaining every intermediate result. -/
def accumulate (table : CellRef) (state : Charge) : List (Nat × Nat) → Checks × Charge
  | [] => ([], state)
  | term :: rest =>
    let first := state.step table term
    let last := accumulate table first.2 rest
    (first.1 ++ last.1, last.2)

/-- Interpretation of the accumulator in the original frame. -/
def Has (state : Charge) (mem : Memory) (s : Registers) (k : Nat) : Prop :=
  state.value.eval mem s = some (Felt.ofNat' k)

theorem start_has (mem : Memory) (s : Registers) (offset k : Nat) :
    (start offset k).Has mem s k := by
  simp [Has, start, DerefOrImm.eval, Felt.ofInt_natCast]

theorem read_price {mem : Memory} {s : Registers} {table cell : CellRef} {p : Felt} {slot : Nat}
    (hp : table.read mem s = some p) (h : (atPtr cell table slot true).Holds mem s) :
    cell.read mem s = some (Price.read mem p slot) := by
  obtain ⟨x, hx, _⟩ := id h
  rw [Price.read, read_atPtr h hp hx, Option.getD_some]
  exact hx

theorem step_sound {mem : Memory} {s : Registers} {table : CellRef} {p : Felt}
    {state : Charge} {k : Nat} {term : Nat × Nat} (hp : table.read mem s = some p)
    (h : state.Has mem s k) (checks : (state.step table term).1.Holds mem s) :
    (state.step table term).2.Has mem s (k + (Price.read mem p term.1).val * term.2) := by
  unfold step at checks ⊢
  split at checks
  · rename_i one
    have hx := read_price hp checks.1
    have sum := read_plus checks.2.1 hx h
    rw [price_plus] at sum
    simp only [one, ite_true, Nat.mul_one]
    exact sum
  · rename_i multi
    have hx := read_price hp checks.1
    have prod := read_times checks.2.1 hx rfl
    have sum := read_plus checks.2.2.1 prod h
    rw [price_times, price_add] at sum
    simp only [multi, ite_false]
    exact sum

theorem accumulate_sound {mem : Memory} {s : Registers} {table : CellRef} {p : Felt}
    {state : Charge} {k : Nat} {terms : List (Nat × Nat)} (hp : table.read mem s = some p)
    (h : state.Has mem s k) (checks : (accumulate table state terms).1.Holds mem s) :
    (accumulate table state terms).2.Has mem s (Price.total mem p k terms) := by
  induction terms generalizing state k with
  | nil => exact h
  | cons term rest ih =>
    simp only [accumulate, Checks.holds_append_iff] at checks
    exact ih (step_sound hp h checks.1) checks.2

/-- Subtract the dynamic total on both arms. On failure the additional
2^128 shift establishes a strictly negative difference. -/
def withdrawal (state : Charge) (prefixChecks : Checks) (rc : CellRef) (off : Nat)
    (gas : CellRef) : Choice :=
  let i := state.next
  let d := tmp (i+1)
  let adj := tmp (i+2)
  let minus := diff d gas state.value
  Choice.mk prefixChecks (tmp i) true
    ⟨[minus, atPtr d rc off], [rcNext rc off, [.deref d]]⟩
    ⟨[minus, plus adj d (.imm (2 ^ 128)), atPtr adj rc off], [rcNext rc off, [.deref gas]]⟩

theorem success {g : Felt} {total : Nat} (hg : g.val < 2 ^ 128) (hk : total < 2 ^ 128)
    (checked : (g - Felt.ofNat' total).val < 2 ^ 128) :
    total ≤ g.val ∧ (g - Felt.ofNat' total).val = g.val - total := by
  simp only [Felt.val_sub, Felt.val_ofNat', PRIME_eq] at checked ⊢
  omega

theorem failure {g : Felt} {total : Nat} (hg : g.val < 2 ^ 128) (hk : total < 2 ^ 128)
    (checked : (g - Felt.ofNat' total + Felt.ofInt (2 ^ 128)).val < 2 ^ 128) :
    g.val < total := by
  simp only [Felt.val_add, Felt.val_sub, Felt.val_ofNat', Felt.val_ofInt, PRIME_eq] at checked
  omega

end Charge

/-- Price computation and withdrawal with an explicit table argument. -/
def withdrawGasAllImpl (k : Nat) (counts : List Nat) (T : Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins with
  | [r, rg, rt] => do
    let (rc, off) ← r.asBuffer
    let g ← rg.asDeref
    let table ← rt.asDeref
    let acc := Charge.accumulate table (.start 0 k) (Price.terms counts)
    (acc.2.withdrawal acc.1 rc off g).build T (some (rc, off)) 1
  | _ => none

theorem withdrawGasAllImpl_sound {k : Nat} {counts : List Nat} {T : Int} {ins : List RefExpr}
    {c : Compiled} (h : withdrawGasAllImpl k counts T ins = some c) :
    c.ImplementsH (withdrawGasAll k counts) ins := by
  unfold withdrawGasAllImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, off⟩, hr, gas, hg, table, ht, h⟩ := h
  apply Choice.sound h
  intro mem s vs e checks _ _
  obtain ⟨p, _, hp, tail₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨g, _, hv, tail₂, rfl⟩ := inputCell hg tail₁
  obtain ⟨t, _, tp, tail₃, rfl⟩ := inputCell ht tail₂
  cases tail₃
  obtain ⟨_, _, _, he, gv, affordable⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have price := Charge.accumulate_sound (terms := Price.terms counts) tp
    (Charge.start_has mem s 0 k) checks
  let total := Price.total mem t k (Price.terms counts)
  constructor
  · intro _ facts
    have diffGas := read_diff facts.1 hv price
    have ok := Charge.success gv affordable (check_bound e hp facts.2.1 diffGas)
    refine ⟨[[p + Felt.ofInt off + 1], [g - Felt.ofNat' total]], ?_, p + Felt.ofInt off, g, t, rfl,
      _, _, _, rfl, rfl, Or.inl ⟨rfl, ok⟩⟩
    simp [Charge.withdrawal, evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, diffGas, total]
  · intro _ facts
    have diffGas := read_diff facts.1 hv price
    have adj := read_plus facts.2.1 diffGas rfl
    have fail := Charge.failure gv affordable (check_bound e hp facts.2.2.1 adj)
    refine ⟨[[p + Felt.ofInt off + 1], [g]], ?_, p + Felt.ofInt off, g, t, rfl,
      _, _, _, rfl, rfl, Or.inr ⟨rfl, fail, rfl⟩⟩
    simp [Charge.withdrawal, evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hv]

end HairyCairoSpec.Refine
