import HairyCairoSpec.Refine.ReturnCall
import HairyCairoSpec.Refine.Libfuncs.Prices
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! # Fetching and using the runtime price table

The preamble saves pc + 2. Upstream adds delta - 1, where delta locates
the runtime RET relative to the statement. The result is the address of
the price pointer immediately following that RET.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra ReturnCall

theorem saved_inputs {mem : Memory} {s v : Registers} {ins : List RefExpr}
    {vs : List Value} (input : evalRefs mem v (refs ins) = some (values s vs)) :
    savedFp.read mem v = some (Felt.ofNat' s.fp) ∧
    savedPc.read mem v = some (Felt.ofNat' (s.pc + 2)) ∧
    evalRefs mem v (ins.map (RefExpr.shift 2)) = some vs := by
  obtain ⟨f, _, hf, t₁, eq⟩ := inputCell (c := savedFp) (r := [.deref savedFp]) rfl input
  obtain ⟨p, _, hp, tail, val⟩ := inputCell (c := savedPc) (r := [.deref savedPc]) rfl t₁
  simp only [values, val, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨hf, hp, tail⟩

/-- Compute the address just past the runtime RET. -/
def pricePointer (delta : Nat) : Check :=
  plus (tmp 0) savedPc (.imm (delta - 1 : Int))

theorem read_pricePointer {mem : Memory} {s v : Registers} {delta : Nat}
    (hp : savedPc.read mem v = some (Felt.ofNat' (s.pc + 2)))
    (h : (pricePointer delta).Holds mem v) :
    (tmp 0).read mem v = some (Felt.ofNat' (s.pc + delta + 1)) := by
  have ptr := read_plus (x := tmp 0) (z := .imm (delta - 1 : Int)) (inc := true) h hp rfl
  rw [ptr]
  apply congrArg some
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofInt, Felt.val_ofNat', PRIME_eq]
  omega

/-- Load the runtime price pointer into a temporary for indexed reads. -/
def fetchPrices (delta : Nat) : Checks :=
  [pricePointer delta, atPtr (tmp 1) (tmp 0) 0 true]

theorem read_prices {mem : Memory} {s v : Registers} {delta : Nat}
    (bounded : s.pc + delta < 2 ^ 64)
    (hp : savedPc.read mem v = some (Felt.ofNat' (s.pc + 2)))
    (h : (fetchPrices delta).Holds mem v) :
    (tmp 1).read mem v = some (RunContext.priceTable ⟨mem, s.pc + delta⟩) := by
  have ptr := read_pricePointer hp h.1
  have value := Charge.read_price ptr h.2.1
  simpa only [Price.read, Nat.add_zero, Felt.val_ofNat', RunContext.priceTable,
    Nat.mod_eq_of_lt (show s.pc + delta + 1 < PRIME by rw [PRIME_eq]; omega)] using value

/-- The result is a deferred dereference of the pointer's address. -/
def getBuiltinCostsImpl (delta : Nat) (ins : List RefExpr) : Option Compiled := do
  guard ins.isEmpty
  let tail ← linear [pricePointer delta] [[.doubleDeref (tmp 0) 0]]
  ReturnCall.build delta none tail

theorem getBuiltinCostsImpl_sound {delta : Nat} {ins : List RefExpr} {c : Compiled}
    (h : getBuiltinCostsImpl delta ins = some c) :
    c.WithRet delta getBuiltinCosts ins := by
  unfold getBuiltinCostsImpl at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tail, built, wrap⟩ := Option.bind_eq_some_iff.mp h
  apply ReturnCall.sound wrap
  intro s bounded _
  apply linear_sound built
  intro mem v vs e checks
  obtain ⟨_, rfl, typed⟩ := e.typed
  subst typed
  have ptr := read_pricePointer (saved_inputs e.inputs).2.1 checks.1
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (e.total (s.pc + delta + 1))
  refine ⟨[[p]], ?_, rfl, rfl, ?_⟩
  · simp [evalRefs, RefExpr.eval, CellExpr.eval, ptr]
    simp only [Felt.val_ofNat', Nat.mod_eq_of_lt (show s.pc + delta + 1 < PRIME by rw [PRIME_eq]; omega),
      addr_eq (show 0 ≤ ((s.pc + delta + 1 : Nat) : Int) + 0 by omega)]
    simp only [Int.add_zero, Int.toNat_natCast, hp, Option.bind_some]
  · simp [RunContext.priceTable, hp]

/-- Priced withdrawal, with references shifted across the two cells
occupied by the saved frame. -/
def pricedWithdrawalImpl (delta k : Nat) (counts : List Nat) (T : Int)
    (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, rg] => do
    let base ← r.asBuffer
    let (rc, off) ← (r.shift 2).asBuffer
    let gas ← (rg.shift 2).asDeref
    let acc := Charge.accumulate (tmp 1) (.start 2 k) (Price.terms counts)
    let tail ← (acc.2.withdrawal (fetchPrices delta ++ acc.1) rc off gas).build
      (T - 2) (some (rc, off)) 1
    ReturnCall.build delta (some base) tail
  | _ => none

theorem pricedWithdrawalImpl_sound {delta k : Nat} {counts : List Nat} {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : pricedWithdrawalImpl delta k counts T ins = some c) :
    c.WithRet delta (pricedWithdrawal k counts) ins := by
  unfold pricedWithdrawalImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ⟨rc, off⟩, hr, gas, hg, _, built, wrap⟩ := h
  apply ReturnCall.sound wrap
  intro s bounded _
  apply Choice.sound built
  intro mem v vs e checks _ _
  obtain ⟨_, rfl, typed, affordable⟩ := e.typed
  obtain ⟨_, hp, inputs⟩ := saved_inputs e.inputs
  obtain ⟨p, _, ptr, tail₁, rfl⟩ := inputBuffer hr inputs
  obtain ⟨g, _, gv, tail₂, rfl⟩ := inputCell hg tail₁
  cases tail₂
  obtain ⟨_, _, he, bound⟩ := typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨fetch, terms⟩ := Checks.holds_append checks
  have table := read_prices bounded hp fetch
  have price := Charge.accumulate_sound (terms := Price.terms counts) table
    (Charge.start_has mem v 2 k) terms
  let total := RunContext.charge ⟨mem, s.pc + delta⟩ k counts
  constructor
  · intro _ facts
    have diffGas := read_diff facts.1 gv price
    have ok := Charge.success bound affordable (check_bound e ptr facts.2.1 diffGas)
    refine ⟨[[p + Felt.ofInt off + 1], [g - Felt.ofNat' total]], ?_,
      _, _, _, rfl, rfl, Or.inl ⟨rfl, ok⟩⟩
    simp [Charge.withdrawal, evalRefs, rcNext_eval ptr]
    simp [RefExpr.eval, CellExpr.eval, diffGas, total, RunContext.charge]
  · intro _ facts
    have diffGas := read_diff facts.1 gv price
    have adj := read_plus facts.2.1 diffGas rfl
    have fail := Charge.failure bound affordable (check_bound e ptr facts.2.2.1 adj)
    refine ⟨[[p + Felt.ofInt off + 1], [g]], ?_, _, _, _, rfl, rfl, Or.inr ⟨rfl, fail, rfl⟩⟩
    simp [Charge.withdrawal, evalRefs, rcNext_eval ptr]
    simp [RefExpr.eval, CellExpr.eval, gv]

/-- A refund or an unspent-gas query with a deferred addition. -/
def pricedRefundImpl (query : Bool) (delta k : Nat) (counts : List Nat)
    (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rg] => do
    let gas ← (rg.shift 2).asDeref
    let acc := Charge.accumulate (tmp 1) (.start 2 k) (Price.terms counts)
    let balance := [CellExpr.binOp .add gas acc.2.value]
    let tail ← linear (fetchPrices delta ++ acc.1)
      (if query then [[.deref gas], balance] else [balance])
    ReturnCall.build delta none tail
  | _ => none

theorem pricedRefundImpl_sound {query : Bool} {delta k : Nat} {counts : List Nat}
    {ins : List RefExpr} {c : Compiled} (h : pricedRefundImpl query delta k counts ins = some c) :
    c.WithRet delta (pricedRefund query k counts) ins := by
  unfold pricedRefundImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gas, hg, _, built, wrap⟩ := h
  apply ReturnCall.sound wrap
  intro s bounded _
  apply linear_sound built
  intro mem v vs e checks
  obtain ⟨_, rfl, _⟩ := e.typed
  obtain ⟨_, hp, inputs⟩ := saved_inputs e.inputs
  obtain ⟨g, _, gv, tail, rfl⟩ := inputCell hg inputs
  cases tail
  obtain ⟨fetch, terms⟩ := Checks.holds_append checks
  have table := read_prices bounded hp fetch
  have price := Charge.accumulate_sound (terms := Price.terms counts) table
    (Charge.start_has mem v 2 k) terms
  unfold Charge.Has at price
  refine ⟨_, ?_, rfl, g, rfl, rfl⟩
  cases query <;>
    simp [evalRefs, RefExpr.eval, CellExpr.eval, gv, price, RunContext.charge]

end HairyCairoSpec.Refine
