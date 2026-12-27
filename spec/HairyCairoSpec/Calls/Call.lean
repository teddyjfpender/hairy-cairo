/-! # One call of a contract, as Starknet sees it

This is the format in which a person states a property of an entry point. It has the calldata, the requests to
Starknet in order with their answers, and the ending. There is no Sierra, no CASM, no memory and no gas in it.

The file imports nothing and uses only core Lean, so that another project can compile it with another Lean release
(`tools/test_calls.py` does that with 4.23.0-rc2). `docs/guide/properties.md` shows how to write a property, and
`Improve/Calls.lean` of the checker connects a `Call` with the runs of a compiled class.
-/

namespace HairyCairoSpec.Calls

/-- A `felt252`, as a number below the prime `2^251 + 17 * 2^192 + 1`. -/
abbrev Word := Nat

/-- The hash functions. A property holds for whatever they compute. -/
structure Hashes where
  /-- The Pedersen hash of two words. -/
  pedersen : Word → Word → Word

/-- What a contract asks of Starknet. All storage here is in address domain 0, the only one that exists. -/
inductive Request where
  /-- Who calls, which contract this is, and which selector was called (`get_execution_info`). -/
  | info
  /-- Read a storage cell. -/
  | read (address : Word)
  /-- Write a storage cell. -/
  | write (address value : Word)
  /-- Emit an event. -/
  | emit (keys data : List Word)
  /-- Any other system call: its selector, and each argument as its words. -/
  | other (selector : Word) (args : List (List Word))
deriving DecidableEq, Repr

/-- What Starknet answered. -/
inductive Answer where
  /-- Success, with each result as its words. `read` has one result of one word. `info` has one result with three words:
  the caller, the contract and the selector. A write and an event have none. -/
  | done (data : List (List Word))
  /-- Failure, with its reason. The contract sees it and may go on. -/
  | failed (reason : List Word)
deriving DecidableEq, Repr

/-- A request with its answer. -/
structure Exchange where
  /-- What the contract asked. -/
  request : Request
  /-- What it was told. -/
  answer : Answer
deriving DecidableEq, Repr

/-- How a call ends. After a panic or a stop Starknet undoes the writes and drops the events of the call. That is not
part of this format: it lists what the contract asked. -/
inductive Ending where
  /-- It returns these words. -/
  | returned (data : List Word)
  /-- It panics with these words. A contract that sees itself that its gas is too low panics too, with `outOfGasText`. -/
  | panicked (data : List Word)
  /-- Starknet stopped it for lack of gas. The proofs of Hairy-Cairo are about calls that end by themselves, so they
  say nothing about this ending. It is here for models of a whole transaction. -/
  | outOfGas
deriving DecidableEq, Repr

/-- One finished call. -/
structure Call where
  /-- The words that the caller gave. -/
  calldata : List Word
  /-- The requests, the first one first. -/
  exchanges : List Exchange
  /-- The ending. -/
  ending : Ending
deriving DecidableEq, Repr

/-- **What a person states and proves.** -/
abbrev Property := Hashes → Call → Prop

/-! ## Words for common things -/

/-- Word `i` of result `j`, or zero if there is none. -/
def told (data : List (List Word)) (j i : Nat) : Word := ((data[j]?.bind (·[i]?)).getD 0)

/-- A short string, such as `'Out of gas'` in Cairo. -/
def text (s : String) : Word := s.toList.foldl (fun n c => n * 256 + c.toNat) 0

/-- `'Out of gas'`. -/
def outOfGasText : Word := 0x4f7574206f6620676173
#guard outOfGasText = text "Out of gas"

/-- The address of a storage variable from its hash: the remainder by `2^251 - 256`. -/
def address (hash : Nat) : Nat := hash % (2 ^ 251 - 256)

/-- The low half of a `u256`. -/
def low (n : Nat) : Nat := n % 2 ^ 128

/-- The high half of a `u256`. -/
def high (n : Nat) : Nat := n / 2 ^ 128

/-- The storage cells that a call writes, with their values, the first one first. -/
def Call.writes (c : Call) : List (Word × Word) := c.exchanges.filterMap fun e => match e.request with
  | .write address value => some (address, value)
  | _ => none

/-- The events that a call emits, as keys and data. -/
def Call.events (c : Call) : List (List Word × List Word) := c.exchanges.filterMap fun e => match e.request with
  | .emit keys data => some (keys, data)
  | _ => none

/-- The call returns. -/
def Call.Returns (c : Call) : Prop := ∃ data, c.ending = .returned data

/-- Who called, if the contract asked and Starknet answered. -/
def Call.caller (c : Call) : Option Word := c.exchanges.findSome? fun e => match e.request, e.answer with
  | .info, .done data => some (told data 0 0)
  | _, _ => none

/-! ## What is true of the call of every accepted run

`Improve/Calls.lean` of the checker proves `Call.WellFormed` for the call of each run that its theorems cover, so a proof of a
property may use it. It says nothing about the values of the answers, apart from their size: not that the caller is a
contract address, and not that a read gives what was written. -/

/-- The number of field elements. -/
def prime : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- All words of a request. -/
def Request.words : Request → List Word
  | .info => []
  | .read address => [address]
  | .write address value => [address, value]
  | .emit keys data => keys ++ data
  | .other selector args => selector :: args.flatten

/-- All words of an answer. -/
def Answer.words : Answer → List Word
  | .done data => data.flatten
  | .failed reason => reason

/-- All words of an ending. -/
def Ending.words : Ending → List Word
  | .returned data | .panicked data => data
  | .outOfGas => []

/-- The number of words in each result of a successful answer to this request. Nothing is said about other system calls. -/
def Request.sizes : Request → Option (List Nat)
  | .info => some [3]
  | .read _ => some [1]
  | .write .. | .emit .. => some []
  | .other .. => none

/-- A successful answer has the results that belong to its request. A failure can have any reason. -/
def Exchange.Shaped (e : Exchange) : Prop := match e.answer, e.request.sizes with
  | .done data, some sizes => data.map List.length = sizes
  | _, _ => True

instance (e : Exchange) : Decidable e.Shaped := by unfold Exchange.Shaped; split <;> infer_instance

/-- All words are field elements, and each answer has the form that belongs to its request. -/
structure Call.WellFormed (c : Call) : Prop where
  /-- The calldata. -/
  calldata : ∀ w ∈ c.calldata, w < prime
  /-- The requests. -/
  requests : ∀ e ∈ c.exchanges, ∀ w ∈ e.request.words, w < prime
  /-- The answers. -/
  answers : ∀ e ∈ c.exchanges, ∀ w ∈ e.answer.words, w < prime
  /-- The ending. -/
  ending : ∀ w ∈ c.ending.words, w < prime
  /-- The form of the answers. -/
  shaped : ∀ e ∈ c.exchanges, e.Shaped

instance (c : Call) : Decidable c.WellFormed :=
  decidable_of_iff ((∀ w ∈ c.calldata, w < prime) ∧ (∀ e ∈ c.exchanges, ∀ w ∈ e.request.words, w < prime) ∧
      (∀ e ∈ c.exchanges, ∀ w ∈ e.answer.words, w < prime) ∧ (∀ w ∈ c.ending.words, w < prime) ∧
      ∀ e ∈ c.exchanges, e.Shaped)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

end HairyCairoSpec.Calls
