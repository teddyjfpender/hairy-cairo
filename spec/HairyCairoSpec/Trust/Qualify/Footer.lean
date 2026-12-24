import HairyCairoSpec.Trust.Host
import HairyCairoSpec.Trust.Runtime
import HairyCairoSpec.Gas.Tokens

/-! # The runner footer (`runtime.builtin_costs` with `ProgramTail`, issue #44)

The runner places a RET right after the loaded bytecode (`ProgramTail`,
`starknet_os.program_tail`) and the builtin price table pointer in the next
word (`RunContext.priceTable`). `BuiltinCostsPinned` states that every
priced slot is below `Price.cap = 2^32`, and `Footer` pairs it with
`ProgramTail` and the end address.

The contract declared under `runtime.builtin_costs` is `BuiltinCosts`
(`Trust/Runtime.lean`), which also states that the word after the RET is
present. It implies the bound (`pinned_of_costs`), and `costs_iff` gives
the exact difference.

The gas composition (`Gas.Compose.Composed.discharges`) holds for any
prices and takes the priced entry bound as a premise. The checker verifies
that bound with every price at `Price.cap`. `tokenSum_le_cap` proves that
under `BuiltinCosts` the run's own priced sum is no larger.

Nothing here is proved about the actual runner: these are the statements
the stage-3 runtime check evaluates (the pointer is the word after RET and
every price is below `2^32`; the table equals the pinned 2.22.0
`token_gas_cost` values).
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (retInstr)

/-- **Builtin costs, pinned.** Every priced slot of the table the runner's
pointer names holds a price below `Price.cap`. -/
def BuiltinCostsPinned (R : RunContext) : Prop :=
  ∀ s ∈ Price.slots, ∃ v : Felt, R.heap (R.priceTable.val + s) = some v ∧ v.val < Price.cap

/-- The declared `runtime.builtin_costs` contract is the price bound
together with the presence of the pointer word. -/
theorem costs_iff {R : RunContext} :
    BuiltinCosts R ↔ (∃ t, R.heap (R.limit + 1) = some t) ∧ BuiltinCostsPinned R := Iff.rfl

/-- The declared contract implies the bound. -/
theorem pinned_of_costs {R : RunContext} (h : BuiltinCosts R) : BuiltinCostsPinned R := h.2

/-- **The runner footer.** The end address is the first word after the
bytecode `ws` loaded at `base`, the RET is there, and the prices are pinned. -/
def Footer (R : RunContext) (base : Nat) (ws : List Int) : Prop :=
  R.limit = base + ws.length ∧ ProgramTail R.heap base ws ∧ BuiltinCostsPinned R

theorem retInstr_words_length : retInstr.words.length = 1 := by decide

/-- Under the footer every price the gas ledger reads is below `Price.cap`. -/
theorem price_lt {R : RunContext} (h : BuiltinCostsPinned R) {s : Nat} (hs : s ∈ Price.slots) :
    (Price.read R.heap R.priceTable s).val < Price.cap := by
  obtain ⟨v, hv, lt⟩ := h s hs
  simp only [Price.read, hv, Option.getD_some]
  exact lt

/-- **The checked bound covers the run.** A nonnegative token wallet priced from the runner's
table costs at most what it costs with every price at `Price.cap`, which is the sum the gas
composition checks at every function entry. -/
theorem tokenSum_le_cap {R : RunContext} (h : BuiltinCostsPinned R) {f : Nat → Int}
    (nonneg : ∀ j, j < Gas.tokenCount → 0 ≤ f j) :
    Gas.tokenSum R.prices f ≤ Gas.tokenSum (fun _ => Price.cap) f := by
  refine Gas.tokenSum_le_of_price (fun j hj => ?_) nonneg
  have mem : Price.slots.getD j 0 ∈ Price.slots := by
    revert hj; revert j; decide
  have := price_lt h mem
  show ((Price.read R.heap R.priceTable (Price.slots.getD j 0)).val : Int) ≤ _
  omega

/-- The table pointer is read from the word right after the runner's RET. -/
theorem footer_pointer {R : RunContext} {base : Nat} {ws : List Int} (h : Footer R base ws) :
    R.priceTable = (R.heap (base + ws.length + retInstr.words.length)).getD 0 := by
  rw [retInstr_words_length, ← h.1]
  rfl

/-- The RET of the footer is at the end address. -/
theorem footer_ret {R : RunContext} {base : Nat} {ws : List Int} (h : Footer R base ws) :
    Loaded R.heap R.limit retInstr.words := by
  rw [h.1]
  exact h.2.1

end HairyCairoSpec.Trust
