import HairyCairoSpec.Gas.Ledger
import HairyCairoSpec.Sierra.Libfuncs.Gas
import HairyCairoSpec.Sierra.Libfuncs.Mem
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.MathRedeposit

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

The wallet conditions are exactly what `Gas.funded.edge` gives for the corresponding branch of
the solver's graph.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra (ExecSem identity duplicate storeLocal unspentGas withdrawGas
  redepositGas)
open HairyCairoSpec.Refine (Value)

/-- The relation copies argument slot `a` to result slot `o` on every branch. -/
def Copies (sem : ExecSem) (a o : Nat) : Prop :=
  ∀ H b vals outs (v : Value), (sem H).rel b vals outs → vals[a]? = some v → outs[o]? = some v

/-- A copy moves the counter by nothing; the fee must fit the wallet difference. -/
theorem Copies.delta {sem : ExecSem} {a o b : Nat} {wi wt c : Int} (h : Copies sem a o)
    (fit : c + wt ≤ wi) : Delta sem b a o wi wt c := by
  intro H vals outs g rel at_a _
  exact ⟨g, h H b vals outs [g] rel at_a, by omega⟩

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
theorem delta_withdraw_ok {k : Nat} {wi wt c : Int} (fit : wt + c - k ≤ wi) :
    Delta (fun _ => withdrawGas k) 0 1 1 wi wt c := by
  rintro H vals outs g ⟨rc, g0, r, rfl, rfl, h⟩ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨-, le, hr⟩ | ⟨h, -, -⟩
  · refine ⟨r, by simp, ?_⟩
    omega
  · cases h

/-- A failed withdrawal leaves the counter unchanged. -/
theorem delta_withdraw_fail {k : Nat} {wi wt c : Int} (fit : c + wt ≤ wi) :
    Delta (fun _ => withdrawGas k) 1 1 1 wi wt c := by
  rintro H vals outs g ⟨rc, g0, r, rfl, rfl, h⟩ at_a _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  rcases h with ⟨h, -, -⟩ | ⟨-, -, rfl⟩
  · cases h
  · exact ⟨_, rfl, by omega⟩

/-- A refund of `k = w(i) - w(t) - c`: under headroom `g + w(i) < 2^64` and a nonnegative
remainder, the refund does not wrap the field and the ledger balances exactly. -/
theorem delta_redeposit {k b : Nat} {wi wt c : Int} (fit : (k : Int) + wt + c ≤ wi)
    (rest : 0 ≤ wt + c) : Delta (fun _ => redepositGas k) b 0 0 wi wt c := by
  rintro H vals outs g ⟨-, g0, rfl, rfl⟩ at_a room
  simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a
  subst at_a
  have admits : HairyCairoSpec.Math.Redeposit.Admits k g0.val := by
    unfold HairyCairoSpec.Math.Redeposit.Admits; omega
  have val := (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1
  refine ⟨g0 + Felt.ofNat' k, by simp, ?_⟩
  rw [val]
  unfold HairyCairoSpec.Math.Redeposit.credit
  omega

end HairyCairoSpec.Gas
