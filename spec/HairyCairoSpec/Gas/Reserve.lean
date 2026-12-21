import HairyCairoSpec.Gas.Ledger
import HairyCairoSpec.Sierra.Libfuncs.Signed
import HairyCairoSpec.Refine.Libfuncs.Felt252

/-! # Gas reserves: the ledger's second account

`gas_reserve_create(rc, gas, amount)` takes `amount` out of the counter into a `GasReserve` value
when the counter can afford it (`Sierra.gasReserveCreate`); `gas_reserve_utilize(gas, reserve)`
adds the reserve back to the counter (it lowers to a field addition, `felt252BinOp (· + ·)`).
The ledger keeps the live reserve as a second account (`Layout.res`, `resVal`): its bounds are on
the counter plus the reserve. The two `DeltaR` instances here are the conservation law between
create and utilize:

| relation | counter slots | reserve | counter + reserve after |
| --- | --- | --- | --- |
| `gasReserveCreate`, success | 1 → 1 | produced in result slot 2 | unchanged |
| `gasReserveCreate`, failure | 1 → 1 | none | unchanged |
| `felt252BinOp (· + ·)` (utilize) | 0 → 0 | consumed from argument slot 1 | at most unchanged |

The fee and the wallet difference are the solver's constant branch costs (`regular`). The
amount set aside is a runtime value, never a static wallet: it is carried by the reserve account
and returns to the counter at `gas_reserve_utilize`, so the wallet needs no knowledge of it. A
reserve that is dropped (or used any other way) leaves the account, which only lowers the total.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem RunContext gasReserveCreate felt252BinOp)
open HairyCairoSpec.Refine (Value)

/-- A successful `gas_reserve_create` moves the amount from the counter to the reserve. -/
theorem delta_reserve_ok {H : RunContext} {ok : List Value → Prop} {wi wt c : Int}
    (fit : wt + c ≤ wi) :
    DeltaR (fun _ => gasReserveCreate) H ok 0 1 1 none (some 2) wi wt c := by
  rintro vals outs g ⟨rc, x, y, rfl, h⟩ _ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨-, le, rfl⟩ | ⟨h, -, -⟩
  · refine ⟨Felt.ofNat' (x.val - y.val), by simp, ?_⟩
    have hv : (Felt.ofNat' (x.val - y.val)).val = x.val - y.val := by
      rw [Felt.val_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)
    simp only [cellAt, cellVal, List.getElem?_cons_succ, List.getElem?_cons_zero, hv]
    omega
  · cases h

/-- A failed `gas_reserve_create` leaves the counter and produces no reserve. -/
theorem delta_reserve_fail {H : RunContext} {ok : List Value → Prop} {wi wt c : Int}
    (fit : wt + c ≤ wi) :
    DeltaR (fun _ => gasReserveCreate) H ok 1 1 1 none none wi wt c := by
  apply Delta.toR
  rintro vals outs g ⟨rc, x, y, rfl, h⟩ _ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨h, -, -⟩ | ⟨-, -, rfl⟩
  · cases h
  · exact ⟨x, rfl, by omega⟩

/-- `gas_reserve_utilize` (a field addition) returns the reserve in argument slot 1 to the
counter: the result is at most the counter plus the reserve (the field sum never exceeds the
integer sum). -/
theorem delta_reserve_utilize {H : RunContext} {ok : List Value → Prop} {b : Nat} {wi wt c : Int}
    (fit : wt + c ≤ wi) :
    DeltaR (fun _ => felt252BinOp (· + ·)) H ok b 0 0 (some 1) none wi wt c := by
  rintro vals outs g ⟨-, x, y, rfl, rfl⟩ _ at_a _
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  refine ⟨x + y, rfl, ?_⟩
  have hv : (x + y).val ≤ x.val + y.val := by
    rw [Felt.val_add]; exact Nat.mod_le _ _
  simp only [cellAt, cellVal, List.getElem?_cons_succ, List.getElem?_cons_zero]
  omega

end HairyCairoSpec.Gas
