import HairyCairoSpec.Calls.Call

/-! # What an entry point does, as a small program

A `Behaviour` says what an entry point asks of Starknet, what it does with each answer, and how it ends. It is a tree without
loops. `Runs` lists the calls that follow it. A theorem `every call of this entry point runs this behaviour` is a summary of the
requests and the ending. It does not restrict the answers: a program also runs with a caller of `2^255`, or with a write that is
answered with three words. `Call.WellFormed` excludes these two, and the checker proves it next to the summary. What a call says about gas
or about the world outside is in neither.

The file uses only core Lean, like `Calls/Call.lean`.
-/

namespace HairyCairoSpec.Calls

/-- A small program that talks to Starknet. -/
inductive Behaviour where
  /-- Ask, and go on with the results. If Starknet answers with a failure, panic with its reason. -/
  | ask (request : Request) (next : List (List Word) → Behaviour)
  /-- Test the gas. The test may fail, and then the call panics with `'Out of gas'`. -/
  | gas (next : Behaviour)
  /-- The end. -/
  | stop (ending : Ending)

/-- These exchanges and this ending follow the program. Nothing here says what Starknet answers. -/
inductive Runs : Behaviour → List Exchange → Ending → Prop where
  /-- The end. -/
  | stop {ending} : Runs (.stop ending) [] ending
  /-- Starknet answers. -/
  | done {request next data rest ending} (more : Runs (next data) rest ending) :
      Runs (.ask request next) (⟨request, .done data⟩ :: rest) ending
  /-- Starknet refuses. -/
  | failed {request next reason} : Runs (.ask request next) [⟨request, .failed reason⟩] (.panicked reason)
  /-- There is enough gas. -/
  | enough {next rest ending} (more : Runs next rest ending) : Runs (.gas next) rest ending
  /-- There is not enough gas. -/
  | short {next} : Runs (.gas next) [] (.panicked [outOfGasText])

namespace Behaviour

/-! ## Notation for common steps -/

/-- Panic with one word. -/
def panic (word : Word) : Behaviour := .stop (.panicked [word])

/-- Go on if `ok`, or else panic with this word. -/
def require (ok : Prop) [Decidable ok] (word : Word) (next : Behaviour) : Behaviour := if ok then next else panic word

/-- Ask who calls. -/
def caller (next : Word → Behaviour) : Behaviour := .ask .info fun data => next (told data 0 0)

/-- Read a storage cell. -/
def read (address : Word) (next : Word → Behaviour) : Behaviour := .ask (.read address) fun data => next (told data 0 0)

/-- Write a storage cell. -/
def write (address value : Word) (next : Behaviour) : Behaviour := .ask (.write address value) fun _ => next

/-- Emit an event. -/
def emit (keys data : List Word) (next : Behaviour) : Behaviour := .ask (.emit keys data) fun _ => next

/-- `'StoreU128 - non u128'`: a storage cell does not hold a `u128`. -/
def notSmall : Word := 0x53746f726555313238202d206e6f6e2075313238

/-- Read a `u128`. -/
def readHalf (address : Word) (next : Nat → Behaviour) : Behaviour :=
  read address fun word => require (word < 2 ^ 128) notSmall (next word)

/-- Read a `u256` from two cells, the low half first. -/
def readAmount (address : Word) (next : Nat → Behaviour) : Behaviour :=
  readHalf address fun lo => readHalf (address + 1) fun hi => next (lo + 2 ^ 128 * hi)

/-- Write a `u256` to two cells, the low half first. -/
def writeAmount (address : Word) (n : Nat) (next : Behaviour) : Behaviour :=
  write address (low n) (write (address + 1) (high n) next)

/-! ## The calldata of a contract that the Cairo compiler wrote -/

/-- `'Failed to deserialize param #1'`, and so on. -/
def badParam (index : Nat) : Word := 0x4661696c656420746f20646573657269616c697a6520706172616d202330 + index

/-- `'Input too long for arguments'`. -/
def tooLong : Word := 0x496e70757420746f6f206c6f6e6720666f7220617267756d656e7473
#guard notSmall = text "StoreU128 - non u128"
#guard badParam 3 = text "Failed to deserialize param #3"
#guard tooLong = text "Input too long for arguments"

/-- Parameter `index` is a word below `limit`. -/
def param (index limit : Nat) (calldata : List Word) (next : Word → List Word → Behaviour) : Behaviour :=
  match calldata with
  | [] => panic (badParam index)
  | word :: rest => require (word < limit) (badParam index) (next word rest)

/-- Parameter `index` is a contract address. -/
def addressParam (index : Nat) (calldata : List Word) (next : Word → List Word → Behaviour) : Behaviour :=
  param index (2 ^ 251) calldata next

/-- Parameter `index` is a `u256`: its low half and its high half. -/
def amountParam (index : Nat) (calldata : List Word) (next : Nat → List Word → Behaviour) : Behaviour :=
  param index (2 ^ 128) calldata fun lo rest => param index (2 ^ 128) rest fun hi rest => next (lo + 2 ^ 128 * hi) rest

/-- There are no more parameters. -/
def lastParam (calldata : List Word) (next : Behaviour) : Behaviour := require (calldata = []) tooLong next

end Behaviour

/-! ## Consequences of a summary -/

/-- Every request that the program can make satisfies `φ`. -/
def Behaviour.Asks (φ : Request → Prop) : Behaviour → Prop
  | .ask request next => φ request ∧ ∀ data, (next data).Asks φ
  | .gas next => next.Asks φ
  | .stop _ => True

/-- What holds for every request of the program holds for every request of each of its calls. -/
theorem Runs.asks {φ : Request → Prop} {b : Behaviour} {exchanges : List Exchange} {ending : Ending}
    (h : Runs b exchanges ending) (all : b.Asks φ) : ∀ e ∈ exchanges, φ e.request := by
  induction h with
  | stop => intro e mem; cases mem
  | done _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact all.1
    · exact ih (all.2 _) e mem
  | failed =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact all.1
    · cases mem
  | enough _ ih => exact ih all
  | short => intro e mem; cases mem

/-! ### Steps for proofs of `Asks` -/

theorem asks_require {φ : Request → Prop} {ok : Prop} [Decidable ok] {word : Word} {next : Behaviour}
    (h : next.Asks φ) : (Behaviour.require ok word next).Asks φ := by
  unfold Behaviour.require; split
  · exact h
  · trivial

theorem asks_param {φ : Request → Prop} {index limit : Nat} {calldata : List Word}
    {next : Word → List Word → Behaviour} (h : ∀ w rest, (next w rest).Asks φ) :
    (Behaviour.param index limit calldata next).Asks φ := by
  cases calldata with
  | nil => trivial
  | cons => exact asks_require (h _ _)

theorem asks_readAmount {φ : Request → Prop} {a : Word} {next : Nat → Behaviour} (lo : φ (.read a))
    (hi : φ (.read (a + 1))) (h : ∀ n, (next n).Asks φ) : (Behaviour.readAmount a next).Asks φ :=
  ⟨lo, fun _ => asks_require ⟨hi, fun _ => asks_require (h _)⟩⟩

theorem asks_writeAmount {φ : Request → Prop} {a : Word} {n : Nat} {next : Behaviour} (lo : φ (.write a (low n)))
    (hi : φ (.write (a + 1) (high n))) (h : next.Asks φ) : (Behaviour.writeAmount a n next).Asks φ :=
  ⟨lo, fun _ => ⟨hi, fun _ => h⟩⟩

/-! ### Steps through a call that returns -/

theorem returned_ask {r : Request} {next : List (List Word) → Behaviour} {xs : List Exchange} {data : List Word}
    (h : Runs (.ask r next) xs (.returned data)) :
    ∃ answer rest, xs = ⟨r, .done answer⟩ :: rest ∧ Runs (next answer) rest (.returned data) := by
  cases h with
  | done more => exact ⟨_, _, rfl, more⟩

theorem returned_require {ok : Prop} [Decidable ok] {word : Word} {next : Behaviour} {xs : List Exchange}
    {data : List Word} (h : Runs (Behaviour.require ok word next) xs (.returned data)) :
    ok ∧ Runs next xs (.returned data) := by
  unfold Behaviour.require at h; split at h
  · exact ⟨‹ok›, h⟩
  · cases h

theorem returned_param {index limit : Nat} {calldata : List Word} {next : Word → List Word → Behaviour}
    {xs : List Exchange} {data : List Word} (h : Runs (Behaviour.param index limit calldata next) xs (.returned data)) :
    ∃ w rest, calldata = w :: rest ∧ w < limit ∧ Runs (next w rest) xs (.returned data) := by
  cases calldata with
  | nil => cases h
  | cons w rest => exact ⟨w, rest, rfl, returned_require h⟩

/-! ### Steps through any call, up to its first request -/

theorem runs_require {ok : Prop} [Decidable ok] {word : Word} {next : Behaviour} {xs : List Exchange} {ending : Ending}
    (h : Runs (Behaviour.require ok word next) xs ending) : xs = [] ∨ ok ∧ Runs next xs ending := by
  unfold Behaviour.require at h; split at h
  · exact .inr ⟨‹ok›, h⟩
  · cases h; exact .inl rfl

theorem runs_param {index limit : Nat} {calldata : List Word} {next : Word → List Word → Behaviour}
    {xs : List Exchange} {ending : Ending} (h : Runs (Behaviour.param index limit calldata next) xs ending) :
    xs = [] ∨ ∃ w rest, calldata = w :: rest ∧ w < limit ∧ Runs (next w rest) xs ending := by
  cases calldata with
  | nil => cases h; exact .inl rfl
  | cons w rest => exact (runs_require h).imp_right fun ⟨small, more⟩ => ⟨w, rest, rfl, small, more⟩

/-- Is this a call of the program? For tests on recorded calls. -/
def Behaviour.admits : Behaviour → List Exchange → Ending → Bool
  | .stop e, [], ending => decide (e = ending)
  | .stop _, _ :: _, _ | .ask _ _, [], _ => false
  | .ask request next, e :: rest, ending => decide (e.request = request) && match e.answer with
    | .done data => (next data).admits rest ending
    | .failed reason => rest.isEmpty && decide (ending = .panicked reason)
  | .gas next, exchanges, ending => next.admits exchanges ending ||
    (exchanges.isEmpty && decide (ending = .panicked [outOfGasText]))

theorem Behaviour.admits_iff {b : Behaviour} {exchanges : List Exchange} {ending : Ending} :
    b.admits exchanges ending = true ↔ Runs b exchanges ending := by
  constructor
  · intro h
    induction b generalizing exchanges ending with
    | stop e =>
      cases exchanges with
      | nil => cases of_decide_eq_true h; exact .stop
      | cons => cases h
    | gas next ih =>
      simp only [admits, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
      rcases h with h | ⟨rfl, rfl⟩
      · exact .enough (ih h)
      · exact .short
    | ask request next ih =>
      cases exchanges with
      | nil => cases h
      | cons e rest =>
        obtain ⟨asked, answer⟩ := e
        cases answer with
        | done data =>
          simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          exact .done (ih data h)
        | failed reason =>
          simp only [admits, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .failed
  · intro h
    induction h with
    | stop => simp [admits]
    | done _ ih => simp [admits, ih]
    | failed => simp [admits]
    | enough _ ih => simp [admits, ih]
    | short => simp [admits]

end HairyCairoSpec.Calls
