import HairyCairoSpec.Calls.Behaviour

/-! # What the ERC20 of OpenZeppelin does

These are complete summaries of `transfer`, `approve` and `transfer_from` of the class in
`conformance/openzeppelin-erc20/` (OpenZeppelin `ERC20Upgradeable` 4.0.1 compiled with Cairo 2.22.0): the order of the
checks, each storage cell and event, and the words of each panic. The checker proves that every finished call of the compiled
class runs them (`Improve/OpenZeppelin/`). They describe this class and are not a standard for tokens.

The file uses only core Lean, like `Calls/Call.lean`.
-/

namespace HairyCairoSpec.Calls.Erc20

open Behaviour

/-! ## Names -/

/-- `selector!("ERC20_balances")`. -/
def balancesName : Word := 0x3a4e8ec16e258a799fe707996fd5d21d42b29adc1499a370edf7f809d8c458a
/-- `selector!("ERC20_allowances")`. -/
def allowancesName : Word := 0x3c87bf42ed4f01f11883bf54f43d91d2cbbd5fec26d1df9c74c57ae138800a4
/-- `selector!("Transfer")`. -/
def transferName : Word := 0x99cd8bde557814842a3121e8ddfd433a539b8c9f14bf31ebf108d12e6196e9
/-- `selector!("Approval")`. -/
def approvalName : Word := 0x134692b230b9e1ffa39098904722134159652b09c5bc41d88d6698779d228ff

/-- `'ERC20: transfer from 0'`. -/
def transferFromZero : Word := 0x45524332303a207472616e736665722066726f6d2030
/-- `'ERC20: transfer to 0'`. -/
def transferToZero : Word := 0x45524332303a207472616e7366657220746f2030
/-- `'ERC20: approve from 0'`. -/
def approveFromZero : Word := 0x45524332303a20617070726f76652066726f6d2030
/-- `'ERC20: approve to 0'`. -/
def approveToZero : Word := 0x45524332303a20617070726f766520746f2030
/-- `'ERC20: insufficient balance'`. -/
def poor : Word := 0x45524332303a20696e73756666696369656e742062616c616e6365
/-- `'ERC20: insufficient allowance'`. -/
def notAllowed : Word := 0x45524332303a20696e73756666696369656e7420616c6c6f77616e6365
/-- `'u256_add Overflow'`. -/
def addOverflow : Word := 0x753235365f616464204f766572666c6f77

-- The numbers above are these texts. The names of the variables and events are hashes, which
-- `tools/check_openzeppelin.py` computes.
#guard transferFromZero = text "ERC20: transfer from 0"
#guard transferToZero = text "ERC20: transfer to 0"
#guard approveFromZero = text "ERC20: approve from 0"
#guard approveToZero = text "ERC20: approve to 0"
#guard poor = text "ERC20: insufficient balance"
#guard notAllowed = text "ERC20: insufficient allowance"
#guard addOverflow = text "u256_add Overflow"

/-- The first of the two cells with the balance of `who`. -/
def balanceCell (H : Hashes) (who : Word) : Word := address (H.pedersen balancesName who)

/-- The first of the two cells with what `spender` may take from `owner`. -/
def allowanceCell (H : Hashes) (owner spender : Word) : Word :=
  address (H.pedersen (H.pedersen allowancesName owner) spender)

/-! ## The three entry points -/

/-- Move `amount`. The balance of the recipient is read after the new balance of the sender is written, so a transfer to
oneself changes nothing. -/
def move (H : Hashes) (sender recipient : Word) (amount : Nat) (next : Behaviour) : Behaviour :=
  require (sender ≠ 0) transferFromZero <|
  require (recipient ≠ 0) transferToZero <|
  readAmount (balanceCell H sender) fun mine =>
  require (amount ≤ mine) poor <|
  writeAmount (balanceCell H sender) (mine - amount) <|
  readAmount (balanceCell H recipient) fun theirs =>
  require (theirs + amount < 2 ^ 256) addOverflow <|
  writeAmount (balanceCell H recipient) (theirs + amount) <|
  emit [transferName, sender, recipient] [low amount, high amount] next

/-- Let `spender` take `amount` from `owner`. -/
def allow (H : Hashes) (owner spender : Word) (amount : Nat) (next : Behaviour) : Behaviour :=
  require (owner ≠ 0) approveFromZero <|
  require (spender ≠ 0) approveToZero <|
  writeAmount (allowanceCell H owner spender) amount <|
  emit [approvalName, owner, spender] [low amount, high amount] next

/-- Use up `amount` of an allowance. The largest `u256` stands for an allowance without a limit: it is not used up, and
nothing is written. -/
def spend (H : Hashes) (owner spender : Word) (amount : Nat) (next : Behaviour) : Behaviour :=
  readAmount (allowanceCell H owner spender) fun allowance =>
  if allowance = 2 ^ 256 - 1 then next
  else require (amount ≤ allowance) notAllowed <| allow H owner spender (allowance - amount) next

/-- Return `true`. -/
def yes : Behaviour := .stop (.returned [1])

/-- `transfer(recipient, amount)`. -/
def transfer (H : Hashes) (calldata : List Word) : Behaviour :=
  .gas <|
  addressParam 1 calldata fun recipient rest =>
  amountParam 2 rest fun amount rest =>
  lastParam rest <|
  caller fun sender =>
  move H sender recipient amount yes

/-- `approve(spender, amount)`. -/
def approve (H : Hashes) (calldata : List Word) : Behaviour :=
  .gas <|
  addressParam 1 calldata fun spender rest =>
  amountParam 2 rest fun amount rest =>
  lastParam rest <|
  caller fun owner =>
  allow H owner spender amount yes

/-- `transfer_from(sender, recipient, amount)`. -/
def transferFrom (H : Hashes) (calldata : List Word) : Behaviour :=
  .gas <|
  addressParam 1 calldata fun sender rest =>
  addressParam 2 rest fun recipient rest =>
  amountParam 3 rest fun amount rest =>
  lastParam rest <|
  caller fun spender =>
  spend H sender spender amount <|
  move H sender recipient amount yes

/-! ## As properties -/

/-- Every call runs this program. -/
def Follows (program : Hashes → List Word → Behaviour) : Property := fun H c =>
  Runs (program H c.calldata) c.exchanges c.ending

/-! ## Consequences

These use only the summaries. They are examples of how to go on from here, and they are true for the CASM through
`Optimized.Answers.mono`. -/

/-- One of the two cells of a balance. -/
def BalanceCell (H : Hashes) (a : Word) : Prop := ∃ who, a = balanceCell H who ∨ a = balanceCell H who + 1

/-- One of the two cells of an allowance. -/
def AllowanceCell (H : Hashes) (a : Word) : Prop :=
  ∃ owner spender, a = allowanceCell H owner spender ∨ a = allowanceCell H owner spender + 1

/-- **`transfer` writes nothing but balances**, also if it panics later. -/
theorem transfer_writes {H : Hashes} {c : Call} (h : Follows transfer H c) :
    ∀ e ∈ c.exchanges, ∀ a v, e.request = .write a v → BalanceCell H a := by
  refine fun e mem => Runs.asks (φ := fun r => ∀ a v, r = .write a v → BalanceCell H a) h ?_ e mem
  refine asks_param fun to _ => asks_param fun _ _ => asks_param fun _ _ => asks_require ⟨nofun, fun data => ?_⟩
  refine asks_require <| asks_require <| asks_readAmount nofun nofun fun _ => asks_require ⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩
  · intro a v eq; cases eq; exact ⟨_, .inl rfl⟩
  · intro a v eq; cases eq; exact ⟨_, .inr rfl⟩
  refine asks_readAmount nofun nofun fun _ => asks_require ⟨?_, fun _ => ⟨?_, fun _ => ⟨nofun, fun _ => trivial⟩⟩⟩
  · intro a v eq; cases eq; exact ⟨_, .inl rfl⟩
  · intro a v eq; cases eq; exact ⟨_, .inr rfl⟩

private theorem bound {lo hi : Nat} (small : lo < 2 ^ 128) (small' : hi < 2 ^ 128) : lo + 2 ^ 128 * hi ≤ 2 ^ 256 - 1 := by
  omega

/-- **`transfer_from` returns only if the allowance is enough.** It asks who calls and then reads the allowance that the sender
gave to that caller, and the amount is not larger. This also covers the allowance without a limit. -/
theorem transferFrom_allowed {H : Hashes} {c : Call} (h : Follows transferFrom H c) (ok : c.Returns) :
    ∃ sender recipient lo hi who lo' hi' rest, c.calldata = [sender, recipient, lo, hi] ∧
      c.exchanges = ⟨.info, .done who⟩ :: ⟨.read (allowanceCell H sender (told who 0 0)), .done lo'⟩ ::
        ⟨.read (allowanceCell H sender (told who 0 0) + 1), .done hi'⟩ :: rest ∧
      lo + 2 ^ 128 * hi ≤ told lo' 0 0 + 2 ^ 128 * told hi' 0 0 := by
  obtain ⟨calldata, exchanges, ending⟩ := c
  obtain ⟨data, rfl⟩ := ok
  have h : Runs (.gas _) exchanges (.returned data) := h
  cases h with
  | enough h0 =>
    dsimp only at h0
    obtain ⟨sender, _, rfl, -, h1⟩ := returned_param h0
    obtain ⟨recipient, _, rfl, -, h2⟩ := returned_param h1
    obtain ⟨lo, _, rfl, small, h3⟩ := returned_param h2
    obtain ⟨hi, _, rfl, small', h4⟩ := returned_param h3
    obtain ⟨rfl, h5⟩ := returned_require h4
    obtain ⟨who, _, rfl, h6⟩ := returned_ask h5
    obtain ⟨lo', _, rfl, h7⟩ := returned_ask h6
    obtain ⟨hi', rest, rfl, h8⟩ := returned_ask (returned_require h7).2
    have h9 := (returned_require h8).2
    refine ⟨sender, recipient, lo, hi, who, lo', hi', rest, rfl, rfl, ?_⟩
    dsimp only at h9
    split at h9
    · rename_i all
      rw [all]
      exact bound small small'
    · exact (returned_require h9).1

/-! ### Different cells

Nothing here says that two storage cells are different, because that depends on the hash function. For a hash that is
constant, `approve` does write a balance. So a property that needs it has `Apart` as a premise. It is about a list of accounts. For
all words at once nobody should assume it: there are far more pairs of accounts than addresses. -/

/-- For these accounts, no cell of a balance is a cell of an allowance. -/
def Apart (H : Hashes) (people : List Word) : Prop :=
  ∀ who ∈ people, ∀ owner ∈ people, ∀ spender ∈ people, ∀ i ∈ [0, 1], ∀ j ∈ [0, 1],
    balanceCell H who + i ≠ allowanceCell H owner spender + j

instance (H : Hashes) (people : List Word) : Decidable (Apart H people) := by unfold Apart; infer_instance

/-- **`approve` writes nothing but the allowance** that the caller gives to the account in the calldata. -/
theorem approve_writes {H : Hashes} {c : Call} (h : Follows approve H c) :
    ∀ e ∈ c.exchanges, ∀ a v, e.request = .write a v → ∃ owner spender rest, c.caller = some owner ∧
      c.calldata = spender :: rest ∧ (a = allowanceCell H owner spender ∨ a = allowanceCell H owner spender + 1) := by
  obtain ⟨calldata, exchanges, ending⟩ := c
  have h : Runs (.gas _) exchanges ending := h
  intro e mem a v is
  dsimp only at mem ⊢
  cases h with
  | short => cases mem
  | enough h =>
    rcases runs_param h with rfl | ⟨spender, _, rfl, -, h⟩; · cases mem
    rcases runs_param h with rfl | ⟨lo, _, rfl, -, h⟩; · cases mem
    rcases runs_param h with rfl | ⟨hi, _, rfl, -, h⟩; · cases mem
    rcases runs_require h with rfl | ⟨-, h⟩; · cases mem
    cases h with
    | failed => cases List.mem_singleton.mp mem; cases is
    | @done _ _ who rest _ more =>
      rcases List.mem_cons.mp mem with rfl | mem
      · cases is
      refine ⟨told who 0 0, spender, _, rfl, rfl, ?_⟩
      refine Runs.asks (φ := fun r => ∀ a v, r = .write a v →
        a = allowanceCell H (told who 0 0) spender ∨ a = allowanceCell H (told who 0 0) spender + 1) more ?_ e mem a v is
      refine asks_require <| asks_require <| asks_writeAmount ?_ ?_ ⟨nofun, fun _ => trivial⟩
      · intro a v eq; cases eq; exact .inl rfl
      · intro a v eq; cases eq; exact .inr rfl

/-- **`approve` never writes a balance** of these accounts, if their cells are `Apart` and the caller and the spender are
among them. -/
theorem approve_spares_balances {H : Hashes} {c : Call} {people : List Word} (h : Follows approve H c)
    (apart : Apart H people) (owner : ∀ who, c.caller = some who → who ∈ people)
    (spender : ∀ who rest, c.calldata = who :: rest → who ∈ people) :
    ∀ e ∈ c.exchanges, ∀ a v, e.request = .write a v → ∀ who ∈ people, a ≠ balanceCell H who ∧ a ≠ balanceCell H who + 1 := by
  intro e mem a v is who there
  obtain ⟨o, s, rest, called, data, cell⟩ := approve_writes h e mem a v is
  have far (i j : Nat) (hi : i ∈ [0, 1]) (hj : j ∈ [0, 1]) := apart who there o (owner o called) s (spender s rest data) i hi j hj
  have h00 := far 0 0 (by simp) (by simp)
  have h01 := far 0 1 (by simp) (by simp)
  have h10 := far 1 0 (by simp) (by simp)
  have h11 := far 1 1 (by simp) (by simp)
  rcases cell with rfl | rfl
  · exact ⟨h00.symm, h10.symm⟩
  · exact ⟨h01.symm, h11.symm⟩

/-- `Apart` can hold: here for three accounts and a simple function in place of the hash. -/
example : Apart ⟨fun a b => a % 1000 * 1000 + 2 * b⟩ [1, 2, 3] := by decide

/-- Without `Apart` the property is false. For a constant hash this call of `approve` writes the first cell of a balance. -/
example : ∃ H c, c.WellFormed ∧ Follows approve H c ∧
    ∃ e ∈ c.exchanges, ∃ v, e.request = .write (balanceCell H 1) v := by
  refine ⟨⟨fun _ _ => 7⟩, ⟨[2, 5, 0], [⟨.info, .done [[1, 9, 9]]⟩, ⟨.write 7 5, .done []⟩, ⟨.write 8 0, .done []⟩,
    ⟨.emit [approvalName, 1, 2] [5, 0], .done []⟩], .returned [1]⟩, by decide, Behaviour.admits_iff.mp (by decide),
    ⟨.write 7 5, .done []⟩, by decide, 5, by decide⟩

end HairyCairoSpec.Calls.Erc20
