import HairyCairoSpec.Refine.Squash.Arena
import HairyCairoSpec.Refine.Boxed
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! # Trusted runtime contracts for dictionaries, prices and returned blocks (opt-in)

Like `Trust/Contracts.lean` and `Trust/Host.lean`, these are **hypotheses
only**: every definition is a `Prop`, nothing is postulated, and no theorem
assumes them silently. A discharge that depends on one is listed in the
`contract_discharges` receipt field and counted by the release gate only
under the explicit `--assume` policy, which defaults off
(`tools/trust-policy.json`, `docs/spec/02-trust-base.md` §2.4).

Each contract is about one invocation record and its actual inputs and
outputs. `HairyCairoChecker.V1.Host.guard_lift` applies them only to the
invocations a returning execution performed, so none of them quantifies
over arbitrary memory. `ReturnedBlock` is about the single value a run
returns.

* `ArenaFresh` (`runtime.segment_arena`). At an actual `felt252_dict_new`
  allocation, the segment arena's counters and info slot fit without
  wrapping and its allocated starts are distinct (`ArenaContract`).
* `DictAccess` (`runtime.dict_access`). The three-cell access at an actual
  `felt252_dict_entry_get` or `felt252_dict_entry_finalize` record is a
  step of a contiguous, consistent access history from zero
  (`Dictionary.Contract`). This is the fallback for the in-model route: the
  squash summary already proves such a history for the whole squashed
  segment (`Squash.core_summary`, `Squash.contract_at`); retiring this
  contract needs a whole-path dictionary ghost state linking each access to
  the segment that is later squashed.
* `SquashRuntime` (`runtime.dict_squash`). At an actual squash, the runner's
  pointers are canonical, the dictionary is the registered arena segment
  that ends at the squashed pointer (`Squash.Registered`), and the output
  is canonical. The range-check interval (`Checked`, scope `range_check`)
  and the gas counter bound (gas branch) are **not** stated.
* `BuiltinCosts` (`runtime.builtin_costs`). The runner's price pointer is
  present after the RET and every price slot holds a value below
  `priceCap = 2^32`. The bound is the same `price_cap` the gas branch's
  ledger checks every entry against, so the two compose: under this
  contract the checked priced entry condition implies the real one.
* `ReturnedBlock` (`host.returned_block`). The direct recipient of a box a
  word-exporting entry returns checks its sixteen words below `2^32`
  (`Refine.Boxed.Checked`). Every caller inside the program discharges
  this from its BLAKE consumer (`check_settles`); only a direct external
  entry needs it.

Squash gas, priced withdrawals and refunds, and the table contents beyond
the bound are excluded here.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary

/-! ## `runtime.segment_arena` -/

/-- **Segment arena.** Every allocation the `felt252_dict_new` record with
inputs `vs` performed satisfies the arena conditions. -/
def ArenaFresh (H : Heap) (vs : List Value) : Prop :=
  ∀ p a info count finalized start, vs = [[p]] → Address p a →
    Allocation H a info count finalized start → ArenaContract H info count finalized

/-! ## `runtime.dict_access` -/

/-- **Dictionary access, entry get.** The access opened by the record with
inputs `vs` is a step of a consistent history. -/
def DictAccessGet (H : Heap) (vs : List Value) : Prop :=
  ∀ p key a previous, vs = [[p], [key]] → Address p a → Open H a key previous →
    ∃ before after, Contract H a (a + 3) before after

/-- **Dictionary access, entry finalize.** The access closed by the record
with inputs `vs` is a step of a consistent history. -/
def DictAccessFinalize (H : Heap) (vs : List Value) : Prop :=
  ∀ p value b, vs = [[p], [value]] → Address p b → Close H b value →
    3 ≤ b ∧ ∃ before after, Contract H (b - 3) b before after

/-! ## `runtime.dict_squash` -/

/-- **Squash runtime.** At the squash record with inputs `vs` and outputs
`ws`: canonical range-check, arena, input and output pointers, and the
registered segment. Range-check validity and gas are not stated. -/
def SquashRuntime (H : Heap) (vs ws : List Value) : Prop :=
  ∀ rc gas arena last endRc endGas endArena out stop,
    vs = [[rc], [gas], [arena], [last]] → ws = [[endRc], [endGas], [endArena], [out, stop]] →
    rc.val < 2 ^ 64 ∧ arena.val < 2 ^ 64 ∧ out.val < 2 ^ 64 ∧
    ∃ start : Felt, start.val < 2 ^ 64 ∧ Refine.Squash.Registered H arena last start

/-- With the range-check interval and the counter bound, which this
contract leaves to their own scopes, the squash premises are complete. -/
theorem SquashRuntime.conditions {H : Heap} {rc gas arena last endRc endGas endArena out stop : Felt}
    (ok : SquashRuntime H [[rc], [gas], [arena], [last]] [[endRc], [endGas], [endArena], [out, stop]])
    (valid : Refine.Squash.Checked H rc.val endRc.val) (gasBound : gas.val < 2 ^ 128) :
    ∃ start, Refine.Squash.Conditions H rc gas arena last start endRc out := by
  obtain ⟨r, a, o, start, s, reg⟩ := ok rc gas arena last endRc endGas endArena out stop rfl rfl
  exact ⟨start, ⟨r, a, s, o, gasBound, reg, valid⟩⟩

/-! ## `runtime.builtin_costs` -/

/-- The price bound shared with the gas branch (`Gas.Compose.priceCap`). -/
def priceCap : Nat := 2 ^ 32

/-- **Builtin costs.** The runner stores the price pointer after its RET,
and every price slot of that table holds a value below `priceCap`. -/
def BuiltinCosts (R : RunContext) : Prop :=
  (∃ t, R.heap (R.limit + 1) = some t) ∧
    ∀ s ∈ Price.slots, ∃ v : Felt, R.heap (R.priceTable.val + s) = some v ∧ v.val < priceCap

/-- Under the contract every runtime price is the stored value and is
below the cap. -/
theorem BuiltinCosts.read {R : RunContext} (h : BuiltinCosts R) {s : Nat} (hs : s ∈ Price.slots) :
    R.heap (R.priceTable.val + s) = some (Price.read R.heap R.priceTable s) ∧
      (Price.read R.heap R.priceTable s).val < priceCap := by
  obtain ⟨v, hv, lt⟩ := h.2 s hs
  have eq : Price.read R.heap R.priceTable s = v := by simp only [Price.read, hv, Option.getD_some]
  rw [eq]
  exact ⟨hv, lt⟩

/-! ## `host.returned_block` -/

/-- **Returned block.** The external recipient of the box a run returns
checks its sixteen words below `2^32`. -/
def ReturnedBlock (H : RunContext) (ret : List Value) : Prop :=
  Refine.Boxed.Checked H ret

end HairyCairoSpec.Trust
