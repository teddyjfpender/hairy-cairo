import HairyCairoSpec.Trust.Host
import HairyCairoSpec.Trust.Runtime
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! # Mirror: the runner footer (`runtime.builtin_costs` with `ProgramTail`, issue #44)

The runner places a RET right after the loaded bytecode (`ProgramTail`,
`starknet_os.program_tail`) and the builtin price table pointer in the next
word (`RunContext.priceTable`). The gas branch (`codex/gas-composition`,
`checker/HairyCairoChecker/Gas/Compose.lean`, sha256
`ba81c9b14b5b5ce894589b1abce873ffa8ef60e7706b4c1161a8a5f7a6382762` at
`e8b1deaf`) assumes, as `runtime.builtin_costs`, that every price is below
`priceCap = 2^32`. `BuiltinCostsPinned` states exactly that over the
priced slots, and `Footer` pairs it with `ProgramTail` and the end address.

The contract this repository declares under that id is `BuiltinCosts`
(`Trust/Runtime.lean`, same `priceCap`), which also states that the word
after the RET is present. It implies the gas branch's statement
(`pinned_of_costs`), and `costs_iff` gives the exact difference.

Nothing here is proved about the actual runner: these are the statements
the stage-3 runtime check evaluates (the pointer is the word after RET and
every price is below `2^32`; the table equals the pinned 2.22.0
`token_gas_cost` values) and the gas branch consumes after merge.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine (retInstr)

/-- **Builtin costs, pinned.** Every priced slot of the table the runner's
pointer names holds a price below `priceCap`. -/
def BuiltinCostsPinned (R : RunContext) : Prop :=
  ∀ s ∈ Price.slots, ∃ v : Felt, R.heap (R.priceTable.val + s) = some v ∧ v.val < priceCap

/-- The declared `runtime.builtin_costs` contract is the gas branch's
statement together with the presence of the pointer word. -/
theorem costs_iff {R : RunContext} :
    BuiltinCosts R ↔ (∃ t, R.heap (R.limit + 1) = some t) ∧ BuiltinCostsPinned R := Iff.rfl

/-- The declared contract implies the gas branch's statement. -/
theorem pinned_of_costs {R : RunContext} (h : BuiltinCosts R) : BuiltinCostsPinned R := h.2

/-- **The runner footer.** The end address is the first word after the
bytecode `ws` loaded at `base`, the RET is there, and the prices are pinned. -/
def Footer (R : RunContext) (base : Nat) (ws : List Int) : Prop :=
  R.limit = base + ws.length ∧ ProgramTail R.heap base ws ∧ BuiltinCostsPinned R

theorem retInstr_words_length : retInstr.words.length = 1 := by decide

/-- Under the footer every price the gas ledger reads is below `priceCap`. -/
theorem price_lt {R : RunContext} (h : BuiltinCostsPinned R) {s : Nat} (hs : s ∈ Price.slots) :
    (Price.read R.heap R.priceTable s).val < priceCap := by
  obtain ⟨v, hv, lt⟩ := h s hs
  simp only [Price.read, hv, Option.getD_some]
  exact lt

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
