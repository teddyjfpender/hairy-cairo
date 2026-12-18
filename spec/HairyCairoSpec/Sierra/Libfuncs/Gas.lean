import HairyCairoSpec.Sierra.Libfunc

/-! # Gas libfuncs as cost relations

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/gas.rs`. The gas counter
(`GasBuiltin`) is one cell. What a gas libfunc charges is not in the Sierra program: upstream's
gas solver (`cairo-lang-sierra-gas`) computes it from cost tables and writes it into the code as
an immediate. The relations here therefore take the amount as a parameter `k`. The checker takes
`k` from upstream's gas metadata (`Meta`, checker `SierraCasm/Glue.lean`), which only the
verifier supplies (`hc-check --meta`, never the certificate), builds the code for that `k`, and
byte equality / reference equality pins the code to it.

**What is proved about gas.** For whatever `k` the code carries, the CASM counter moves exactly as
these relations say: `withdraw_gas` succeeds iff the counter is at least `k` and then subtracts
`k`, and fails leaving it unchanged; `redeposit_gas` adds `k`. **What is not proved:** that `k`
is the amount upstream's gas solver assigns to the statement, nor that a function's charges add
up to its cost (OBL-GLUE-GAS, OBL-LF-COST). Only the cost-table-free forms are covered (no
`BuiltinCosts` fetch, which upstream uses when a statement's cost involves builtin tokens).

* `withdraw_gas`: `(rc, gas) -> {fallthrough: (rc + 1, gas - k), target: (rc + 1, gas)}`,
  branch 0 iff `k ≤ gas`. Typing: `gas < 2^128`.
* `redeposit_gas`: `(gas) -> (gas + k)`.
-/

namespace HairyCairoSpec.Sierra

/-- `withdraw_gas` charging `k`. -/
def withdrawGas (k : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ rc g, ins = [[rc], [g]] ∧ g.val < 2 ^ 128
  rel br ins outs := ∃ rc g r, ins = [[rc], [g]] ∧ outs = [[rc + 1], [r]] ∧
    ((br = 0 ∧ k ≤ g.val ∧ r.val = g.val - k) ∨ (br = 1 ∧ g.val < k ∧ r = g))

/-- `redeposit_gas` refunding `k`. The implementation proves the scalar shape
from the dereference. Only the number of input variables is assumed. -/
def redepositGas (k : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ gas, ins = [gas]
  rel b ins outs := b = 0 ∧ ∃ g, ins = [[g]] ∧ outs = [[g + Felt.ofNat' k]]

theorem withdrawGas_det (k : Nat) : (withdrawGas k).Deterministic := by
  rintro ins b b' outs outs' - ⟨rc, g, r, rfl, rfl, h⟩ ⟨rc', g', r', h', rfl, h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hr : r = r' := by
    apply Fin.ext
    rcases h with ⟨rfl, _, hr⟩ | ⟨rfl, _, rfl⟩ <;>
      rcases h'' with ⟨rfl, _, hr'⟩ | ⟨rfl, _, rfl⟩ <;> omega
  subst hr
  rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases h'' with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

theorem redepositGas_det (k : Nat) : (redepositGas k).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, g, rfl, rfl⟩ ⟨rfl, g', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
