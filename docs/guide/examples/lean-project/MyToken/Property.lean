import HairyCairoSpec.Calls.Erc20

/-! A property of `transfer`, and its proof from the summary in `HairyCairoSpec.Calls.Erc20`. No compiled code occurs here, so
this file builds in a few seconds. -/

namespace MyToken

open HairyCairoSpec.Calls HairyCairoSpec.Calls.Erc20

/-- A `transfer` that returns emits one event: `Transfer`, from the caller to the account in the calldata, with the
amount in the calldata. -/
def Announced : Property := fun _ c => c.Returns →
  ∃ sender recipient lo hi, c.caller = some sender ∧ c.calldata = [recipient, lo, hi] ∧
    c.events = [([transferName, sender, recipient], [lo, hi])]

private theorem halves {lo hi : Nat} (small : lo < 2 ^ 128) : low (lo + 2 ^ 128 * hi) = lo ∧ high (lo + 2 ^ 128 * hi) = hi := by
  unfold low high; omega

/-- Every call that runs the summary has the property. -/
theorem transfer_announced {H : Hashes} {c : Call} (h : Follows transfer H c) : Announced H c := by
  obtain ⟨calldata, exchanges, ending⟩ := c
  rintro ⟨data, rfl⟩
  have h : Runs (.gas _) exchanges (.returned data) := h
  cases h with
  | enough h0 =>
    -- The calldata: an address and the two halves of the amount, and nothing after them.
    obtain ⟨recipient, _, rfl, -, h1⟩ := returned_param h0
    obtain ⟨lo, _, rfl, small, h2⟩ := returned_param h1
    obtain ⟨hi, _, rfl, -, h3⟩ := returned_param h2
    obtain ⟨rfl, h4⟩ := returned_require h3
    -- Who calls. Then two checks.
    obtain ⟨who, _, rfl, h5⟩ := returned_ask h4
    have h6 := (returned_require (returned_require h5).2).2
    -- The balance of the sender: two reads, each with a check, one more check, and two writes.
    obtain ⟨_, _, rfl, h7⟩ := returned_ask h6
    obtain ⟨_, _, rfl, h8⟩ := returned_ask (returned_require h7).2
    obtain ⟨_, _, rfl, h9⟩ := returned_ask (returned_require (returned_require h8).2).2
    obtain ⟨_, _, rfl, h10⟩ := returned_ask h9
    -- The balance of the recipient in the same way.
    obtain ⟨_, _, rfl, h11⟩ := returned_ask h10
    obtain ⟨_, _, rfl, h12⟩ := returned_ask (returned_require h11).2
    obtain ⟨_, _, rfl, h13⟩ := returned_ask (returned_require (returned_require h12).2).2
    obtain ⟨_, _, rfl, h14⟩ := returned_ask h13
    -- The event, and the end.
    obtain ⟨_, _, rfl, h15⟩ := returned_ask h14
    cases h15
    refine ⟨told who 0 0, recipient, lo, hi, rfl, rfl, ?_⟩
    simp [Call.events, halves small]

end MyToken
