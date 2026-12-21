import HairyCairoSpec.Gas.Ledger
import HairyCairoSpec.Sierra.Libfuncs.Gas
import HairyCairoSpec.Sierra.Libfuncs.Mem
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.MathRedeposit
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! # How each gas-moving libfunc moves the counter

`Delta` instances for the relations that may take the gas counter from an argument slot to a
result slot (`Gas/Ledger.lean`):

| relation | slots | counter after |
| --- | --- | --- |
| `identity` (`store_temp`, `rename`) | 0 → 0 | unchanged |
| `duplicate` (`get_available_gas`) | 0 → 0 | unchanged |
| `storeLocal` | 1 → 0 | unchanged |
| `unspentGas k` | 0 → 0 | unchanged |
| `withdrawGas k`, success | 1 → 1 | `g - k`, with `k ≤ g` |
| `withdrawGas k`, failure | 1 → 1 | unchanged |
| `redepositGas k` | 0 → 0 | `g + k`, no wrap below `2^64` |
| `pricedWithdrawal k counts`, success | 1 → 1 | `g - charge`, with `charge ≤ g` |
| `pricedWithdrawal k counts`, failure | 1 → 1 | unchanged |
| `pricedRefund false k counts` | 0 → 0 | `g + charge`, no wrap below `2^64` |
| `pricedRefund true k counts` | 0 → 0 | unchanged |
| `withdrawGasAll k counts`, success | 1 → 1 | `g - charge`, the table argument pinned |
| `withdrawGasAll k counts`, failure | 1 → 1 | unchanged |

`charge` is `RunContext.charge k counts`: the constant `k` plus, for every builtin token, its
count times the price the runtime table holds (`Price.total`). For `withdraw_gas_all` the table
is the libfunc's third argument; its delta needs that argument to hold the runner's table
pointer, which the ledger supplies through a pinned variable (`ArgsPinned`).

The wallet conditions are exactly what `Gas.funded.edge` gives for the corresponding branch of
the solver's graph, priced as the composition prices it.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem RunContext identity duplicate storeLocal unspentGas withdrawGas
  redepositGas pricedWithdrawal pricedRefund withdrawGasAll getBuiltinCosts)
open HairyCairoSpec.Refine (Value)

/-- The relation copies argument slot `a` to result slot `o` on every branch. -/
def Copies (sem : ExecSem) (a o : Nat) : Prop :=
  ∀ H b vals outs (v : Value), (sem H).rel b vals outs → vals[a]? = some v → outs[o]? = some v

/-- A copy moves the counter by nothing; the fee must fit the wallet difference. -/
theorem Copies.delta {sem : ExecSem} {H : RunContext} {ok : List Value → Prop} {a o b : Nat}
    {wi wt c : Int} (h : Copies sem a o) (fit : c + wt ≤ wi) : Delta sem H ok b a o wi wt c := by
  intro vals outs g rel _ at_a _
  exact ⟨g, h H b vals outs [g] rel at_a, by omega⟩

/-- A delta under a weaker input condition holds under a stronger one. -/
theorem Delta.mono {sem : ExecSem} {H : RunContext} {ok ok' : List Value → Prop} {b a o : Nat}
    {wi wt c : Int} (h : Delta sem H ok b a o wi wt c) (imp : ∀ vals, ok' vals → ok vals) :
    Delta sem H ok' b a o wi wt c :=
  fun vals outs g rel hok at_a room => h vals outs g rel (imp vals hok) at_a room

/-- A pinned output under a weaker input condition holds under a stronger one. -/
theorem PinOut.mono {sem : ExecSem} {H : RunContext} {ok ok' : List Value → Prop} {b o : Nat}
    {table : Felt} (h : PinOut sem H ok b o table) (imp : ∀ vals, ok' vals → ok vals) :
    PinOut sem H ok' b o table :=
  fun vals outs rel hok => h vals outs rel (imp vals hok)

/-- A copy of a pinned argument is pinned. -/
theorem Copies.pin {sem : ExecSem} {H : RunContext} {a o b : Nat} {table : Felt}
    (h : Copies sem a o) : PinOut sem H (fun vals => vals[a]? = some [table]) b o table :=
  fun vals outs rel at_a => h H b vals outs [table] rel at_a

/-- `get_builtin_costs` produces the runner's table pointer. -/
theorem pin_getBuiltinCosts {H : RunContext} {ok : List Value → Prop} {b : Nat} :
    PinOut getBuiltinCosts H ok b 0 H.priceTable := by
  rintro vals outs ⟨-, -, rfl⟩ _
  rfl

/-- `dup` copies its argument to its second result as well. -/
theorem copies_duplicate_second : Copies (fun _ => duplicate) 0 1 := by
  rintro H b vals outs v ⟨-, u, rfl, rfl⟩ h
  simpa using h

theorem copies_identity : Copies (fun _ => identity) 0 0 := by
  rintro H b vals outs v ⟨-, u, rfl, rfl⟩ h
  simpa using h

theorem copies_duplicate : Copies (fun _ => duplicate) 0 0 := by
  rintro H b vals outs v ⟨-, u, rfl, rfl⟩ h
  simpa using h

theorem copies_storeLocal : Copies (fun _ => storeLocal) 1 0 := by
  rintro H b vals outs v ⟨-, u, a, rfl, rfl⟩ h
  simpa using h

theorem copies_unspent (k : Nat) : Copies (fun _ => unspentGas k) 0 0 := by
  rintro H b vals outs v ⟨-, g, rfl, rfl⟩ h
  simpa using h

/-- A successful withdrawal of the solved amount `k ≥ w(t) + c - w(i)`. -/
theorem delta_withdraw_ok {H : RunContext} {ok : List Value → Prop} {k : Nat} {wi wt c : Int}
    (fit : wt + c - k ≤ wi) : Delta (fun _ => withdrawGas k) H ok 0 1 1 wi wt c := by
  rintro vals outs g ⟨rc, g0, r, rfl, rfl, h⟩ _ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨-, le, hr⟩ | ⟨h, -, -⟩
  · refine ⟨r, by simp, ?_⟩
    omega
  · cases h

/-- A failed withdrawal leaves the counter unchanged. -/
theorem delta_withdraw_fail {H : RunContext} {ok : List Value → Prop} {k : Nat} {wi wt c : Int}
    (fit : c + wt ≤ wi) : Delta (fun _ => withdrawGas k) H ok 1 1 1 wi wt c := by
  rintro vals outs g ⟨rc, g0, r, rfl, rfl, h⟩ _ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨h, -, -⟩ | ⟨-, -, rfl⟩
  · cases h
  · exact ⟨_, rfl, by omega⟩

/-- A refund of `k = w(i) - w(t) - c`: under headroom `g + w(i) < 2^64` and a nonnegative
remainder, the refund does not wrap the field and the ledger balances exactly. -/
theorem delta_redeposit {H : RunContext} {ok : List Value → Prop} {k b : Nat} {wi wt c : Int}
    (fit : (k : Int) + wt + c ≤ wi) (rest : 0 ≤ wt + c) :
    Delta (fun _ => redepositGas k) H ok b 0 0 wi wt c := by
  rintro vals outs g ⟨-, g0, rfl, rfl⟩ _ at_a room
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  have admits : HairyCairoSpec.Math.Redeposit.Admits k g0.val := by
    unfold HairyCairoSpec.Math.Redeposit.Admits; omega
  have val := (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1
  refine ⟨g0 + Felt.ofNat' k, by simp, ?_⟩
  rw [val]
  unfold HairyCairoSpec.Math.Redeposit.credit
  omega

/-! ## Runtime-priced charges -/

/-- A successful priced withdrawal takes the constant and the priced builtin tokens. -/
theorem delta_priced_ok {H : RunContext} {ok : List Value → Prop} {k : Nat} {counts : List Nat}
    {wi wt c : Int} (fit : wt + c - H.charge k counts ≤ wi) :
    Delta (pricedWithdrawal k counts) H ok 0 1 1 wi wt c :=
  fun vals outs g rel hok at_a room =>
    delta_withdraw_ok (H := H) (ok := ok) (k := H.charge k counts) fit vals outs g rel hok at_a room

/-- A failed priced withdrawal leaves the counter unchanged. -/
theorem delta_priced_fail {H : RunContext} {ok : List Value → Prop} {k : Nat} {counts : List Nat}
    {wi wt c : Int} (fit : c + wt ≤ wi) : Delta (pricedWithdrawal k counts) H ok 1 1 1 wi wt c :=
  fun vals outs g rel hok at_a room =>
    delta_withdraw_fail (H := H) (ok := ok) (k := H.charge k counts) fit vals outs g rel hok at_a room

/-- A priced query (`get_unspent_gas` with builtin tokens) returns the counter unchanged. -/
theorem copies_query (k : Nat) (counts : List Nat) : Copies (pricedRefund true k counts) 0 0 := by
  rintro H b vals outs v ⟨-, g, rfl, rfl⟩ h
  simpa using h

/-- A priced refund of `charge = w(i) - w(t) - c`: under headroom it does not wrap and the
ledger balances. -/
theorem delta_refund {H : RunContext} {ok : List Value → Prop} {k b : Nat} {counts : List Nat}
    {wi wt c : Int} (fit : (H.charge k counts : Int) + wt + c ≤ wi) (rest : 0 ≤ wt + c) :
    Delta (pricedRefund false k counts) H ok b 0 0 wi wt c := by
  rintro vals outs g ⟨-, g0, rfl, h⟩ _ at_a room
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  subst h
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  have admits : HairyCairoSpec.Math.Redeposit.Admits (H.charge k counts) g0.val := by
    unfold HairyCairoSpec.Math.Redeposit.Admits; omega
  have val := (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1
  refine ⟨g0 + Felt.ofNat' (H.charge k counts), by simp, ?_⟩
  rw [val]
  unfold HairyCairoSpec.Math.Redeposit.credit
  omega

/-- The input condition of a `withdraw_gas_all` delta: the table argument is the runner's. -/
def TableArg (H : RunContext) (vals : List Value) : Prop := vals[2]? = some [H.priceTable]

/-- A successful `withdraw_gas_all` on the runner's table takes the priced charge. -/
theorem delta_all_ok {H : RunContext} {k : Nat} {counts : List Nat} {wi wt c : Int}
    (fit : wt + c - H.charge k counts ≤ wi) :
    Delta (withdrawGasAll k counts).atRun H (TableArg H) 0 1 1 wi wt c := by
  rintro vals outs g ⟨rc, g0, tb, rfl, rel⟩ hok at_a room
  simp only [TableArg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at hok
  subst hok
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at at_a
  exact delta_withdraw_ok (H := H) (ok := fun _ => True) (k := H.charge k counts) fit
    [[rc], [g0]] outs g rel trivial (by simpa using at_a) room

/-- A failed `withdraw_gas_all` leaves the counter unchanged, whatever the table. -/
theorem delta_all_fail {H : RunContext} {ok : List Value → Prop} {k : Nat} {counts : List Nat}
    {wi wt c : Int} (fit : c + wt ≤ wi) :
    Delta (withdrawGasAll k counts).atRun H ok 1 1 1 wi wt c := by
  rintro vals outs g ⟨rc, g0, tb, rfl, rel⟩ _ at_a room
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at at_a
  exact delta_withdraw_fail (H := H) (ok := fun _ => True)
    (k := HairyCairoSpec.Sierra.Price.total H.heap tb k (HairyCairoSpec.Sierra.Price.terms counts)) fit [[rc], [g0]] outs g rel trivial
    (by simpa using at_a) room

end HairyCairoSpec.Gas
