import HairyCairoSpec.Contract.ByteArguments
import HairyCairoSpec.Contract.ByteJournal
import HairyCairoSpec.Calls.Erc20

/-!
# The three ByteArray paths of the ERC20Upgradeable preset

This is a reference model for the 4.0.1 preset and its Ownable and ERC20
components in `conformance/contract-source/openzeppelin`. It uses the same
`Calls.Behaviour` language as the other ERC20 summaries. The storage, caller
and syscall prices are checked separately by the Starknet host.

These theorems concern the model. They do not establish that every execution
of a Sierra or CASM program follows it. The model describes calls that do not
fail an internal gas withdrawal. A failed syscall ends the call immediately.
-/

namespace HairyCairoSpec.Contract.Metadata

open HairyCairoSpec.Calls
open HairyCairoSpec.Calls.Behaviour (require panic badParam tooLong write emit readAmount writeAmount)
open HairyCairoSpec.Contract.Bytes (Lane Cell Memory Words field metadata)

/-- Hashes and storage names. The executable comparison obtains the names from
the source declarations and keeps the two hash functions explicit. -/
structure Layout where
  /-- The Hades permutation lane used by both byte arrays. -/
  pages : Lane
  /-- The Pedersen function for the balance map. -/
  maps : Hashes
  /-- `ERC20_name`. -/
  name : Felt
  /-- `ERC20_symbol`. -/
  symbol : Felt
  /-- `Ownable_pending_owner`. -/
  pendingOwner : Felt
  /-- `Ownable_owner`. -/
  owner : Felt
  /-- `ERC20_total_supply`. -/
  supply : Felt
  /-- Event selector of `OwnershipTransferred`. -/
  changed : Felt

/-- Writes of the two variable-length fields, with their respective length headers. -/
def contents (f : Layout) (p : Args) : List Cell :=
  metadata f.pages f.name f.symbol p.name p.symbol

/-- Turn a storage journal into a sequence of writes. -/
def writeAll : List Cell → Behaviour → Behaviour
  | [], next => next
  | (k, v) :: cells, next => write k.val v.val (writeAll cells next)

/-- Add to a two-cell amount as `ERC20Component.update` does in the mint branch. -/
def credit (base amount : Nat) (next : Behaviour) : Behaviour :=
  readAmount base fun old =>
    require (old + amount < 2 ^ 256) Erc20.addOverflow <|
    writeAmount base (old + amount) next

/-- The recipient check precedes any reads of supply or balance. -/
def mint (f : Layout) (p : Args) : Behaviour :=
  require (p.recipient ≠ 0) (text "ERC20: mint to 0") <|
  credit f.supply.val p.amount <|
  credit (Erc20.balanceCell f.maps p.recipient.val) p.amount <|
  emit [Erc20.transferName, 0, p.recipient.val] [p.lo.val, p.hi.val] (.stop (.returned []))

/-- `ownable.initializer`, then `erc20.initializer`, then `erc20.mint`. -/
def initialise (f : Layout) (p : Args) : Behaviour :=
  require (p.owner ≠ 0) (text "New owner is the zero address") <|
  write f.pendingOwner.val 0 <|
  Behaviour.read f.owner.val fun previous =>
    require (previous < 2 ^ 251) (text "Non ContractAddress") <|
    write f.owner.val p.owner.val <|
    emit [f.changed.val, previous, p.owner.val] [] <|
    writeAll (contents f p) (mint f p)

/-- The wrapper followed by the constructor. Arrays whose size conversion to
`usize` would overflow are outside this model and get no behaviour. -/
def constructor (f : Layout) (input : List Felt) : Option Behaviour :=
  match parse input with
  | .rejected why => some (panic why)
  | .accepted p =>
    if p.name.size < 2 ^ 32 ∧ p.symbol.size < 2 ^ 32 then some (initialise f p)
    else none

/-- Read a journal of cells in order. The host supplies the values from `m`. -/
def readAll : List Cell → Behaviour → Behaviour
  | [], next => next
  | (k, _) :: cells, next => Behaviour.read k.val fun _ => readAll cells next

/-- Both metadata getters have no parameters and use the same corelib storage reader. -/
def getter (f : Lane) (base : Felt) (m : Memory) (input : List Felt) : Behaviour :=
  if input = [] then
    let (t, result) := Bytes.read (Bytes.slot f base) base m
    readAll t (match result with
      | .ok value => .stop (.returned (value.encode.map Fin.val))
      | .error why => panic why.word.val)
  else panic tooLong

/-- The precise sequence of requests in a write loop. -/
def writeRequests (t : List Cell) : List Request := t.map fun (k, v) => .write k.val v.val

/-- Failure at any write prevents a successful call from continuing with the next
operation. Consequently a return includes **every** requested write. -/
theorem writeAll_returned {t : List Cell} {next : Behaviour} {xs : List Exchange} {data : List Word}
    (h : Runs (writeAll t next) xs (.returned data)) :
    ∃ rest, xs.map Exchange.request = writeRequests t ++ rest.map Exchange.request ∧
      Runs next rest (.returned data) := by
  induction t generalizing xs with
  | nil => exact ⟨xs, rfl, h⟩
  | cons x t ih =>
    obtain ⟨_, _, rfl, more⟩ := returned_ask h
    obtain ⟨rest, eq, run⟩ := ih more
    exact ⟨rest, by simp [writeRequests, eq] at *, run⟩

/-- Request list of a successful read loop. -/
def readRequests (t : List Cell) : List Request := t.map fun (k, _) => .read k.val

private theorem readAll_returned {t : List Cell} {next : Behaviour} {xs : List Exchange} {data : List Word}
    (h : Runs (readAll t next) xs (.returned data)) :
    ∃ rest, xs.map Exchange.request = readRequests t ++ rest.map Exchange.request ∧
      Runs next rest (.returned data) := by
  induction t generalizing xs with
  | nil => exact ⟨xs, rfl, h⟩
  | cons x t ih =>
    obtain ⟨_, _, rfl, more⟩ := returned_ask h
    obtain ⟨rest, eq, run⟩ := ih more
    exact ⟨rest, by simp [readRequests, eq] at *, run⟩

/-- A successful getter has the unique canonical wire value of the storage it
read. Its only requests are the reads of precisely those cells. -/
theorem getter_returned {f : Lane} {base : Felt} {m : Memory} {input : List Felt}
    {xs : List Exchange} {data : List Word} (h : Runs (getter f base m input) xs (.returned data)) :
    input = [] ∧ ∃ v : Words, v.Valid ∧ v.size < 2 ^ 32 ∧ Bytes.Holds m (field f base v) ∧
      data = v.encode.map Fin.val ∧ xs.map Exchange.request = readRequests (field f base v) := by
  unfold getter at h
  split at h
  · next empty =>
    cases result : Bytes.read (Bytes.slot f base) base m with
    | mk t r =>
      rw [result] at h
      obtain ⟨rest, requests, ending⟩ := readAll_returned h
      cases r with
      | error => cases ending
      | ok v =>
        obtain ⟨valid, fits, rfl, stored⟩ := Bytes.read_sound result
        cases ending
        exact ⟨empty, v, valid, fits, stored, rfl, by simpa [field] using requests⟩
  · cases h

/-- A credit reads the old amount first and writes both limbs in order. -/
def creditRequests (base total : Nat) : List Request :=
  [.read base, .read (base + 1), .write base (low total), .write (base + 1) (high total)]

private theorem credit_returned {base amount : Nat} {next : Behaviour} {xs : List Exchange}
    {data : List Word} (h : Runs (credit base amount next) xs (.returned data)) :
    ∃ old rest, old + amount < 2 ^ 256 ∧
      xs.map Exchange.request = creditRequests base (old + amount) ++ rest.map Exchange.request ∧
      Runs next rest (.returned data) := by
  obtain ⟨lo, _, rfl, first⟩ := returned_ask h
  obtain ⟨_, _, rfl, second⟩ := returned_ask (returned_require first).2
  obtain ⟨ok, more⟩ := returned_require (returned_require second).2
  obtain ⟨_, _, rfl, highHalf⟩ := returned_ask more
  obtain ⟨_, rest, rfl, final⟩ := returned_ask highHalf
  exact ⟨_, rest, ok, rfl, final⟩

/-- All requests of a successful constructor in order. The amounts are the old
supply and balance observed before their respective writes. -/
def requests (f : Layout) (p : Args) (previous supply balance : Nat) : List Request :=
  [.write f.pendingOwner.val 0, .read f.owner.val, .write f.owner.val p.owner.val,
    .emit [f.changed.val, previous, p.owner.val] []] ++
  writeRequests (contents f p) ++
  creditRequests f.supply.val (supply + p.amount) ++
  creditRequests (Erc20.balanceCell f.maps p.recipient.val) (balance + p.amount) ++
  [.emit [Erc20.transferName, 0, p.recipient.val] [p.lo.val, p.hi.val]]

private theorem initialise_returned {f : Layout} {p : Args} {xs : List Exchange} {data : List Word}
    (h : Runs (initialise f p) xs (.returned data)) :
    p.owner ≠ 0 ∧ p.recipient ≠ 0 ∧ data = [] ∧ ∃ previous supply balance,
      previous < 2 ^ 251 ∧ supply + p.amount < 2 ^ 256 ∧ balance + p.amount < 2 ^ 256 ∧
      xs.map Exchange.request = requests f p previous supply balance := by
  obtain ⟨owner, pending⟩ := returned_require h
  obtain ⟨_, _, rfl, readOwner⟩ := returned_ask pending
  obtain ⟨_, _, rfl, checkOwner⟩ := returned_ask readOwner
  obtain ⟨previous, writeOwner⟩ := returned_require checkOwner
  obtain ⟨_, _, rfl, event⟩ := returned_ask writeOwner
  obtain ⟨_, _, rfl, fields⟩ := returned_ask event
  obtain ⟨_, init, checkRecipient⟩ := writeAll_returned fields
  obtain ⟨recipient, increment⟩ := returned_require checkRecipient
  obtain ⟨supply, _, small, add, send⟩ := credit_returned increment
  obtain ⟨balance, _, fits, deposit, transfer⟩ := credit_returned send
  obtain ⟨_, _, rfl, done⟩ := returned_ask transfer
  cases done
  exact ⟨owner, recipient, rfl, _, supply, balance, previous, small, fits,
    by simp [requests, init, add, deposit]⟩

/-- A successful call cannot skip either field, an ownership event, a limb or
the mint event. Every decoded argument is fixed by the original calldata. -/
theorem constructor_returned {f : Layout} {input : List Felt} {b : Behaviour}
    {xs : List Exchange} {data : List Word} (selected : constructor f input = some b)
    (h : Runs b xs (.returned data)) :
    ∃ p : Args, p.Valid ∧ input = p.encode ∧ p.name.size < 2 ^ 32 ∧ p.symbol.size < 2 ^ 32 ∧
      p.owner ≠ 0 ∧ p.recipient ≠ 0 ∧ data = [] ∧ ∃ previous supply balance,
      previous < 2 ^ 251 ∧ supply + p.amount < 2 ^ 256 ∧ balance + p.amount < 2 ^ 256 ∧
      xs.map Exchange.request = requests f p previous supply balance := by
  unfold constructor at selected
  split at selected
  · cases selected
    cases h
  · next p parsed =>
    split at selected
    · next fits =>
      cases selected
      obtain ⟨ok, exactInput⟩ := parse_sound parsed
      exact ⟨p, ok, exactInput, fits.1, fits.2, initialise_returned h⟩
    · cases selected

/-! ## Existence in the model -/

/-- Successful reads of the given cells in a domain-zero journal. -/
def fetched (t : List Cell) : List Exchange :=
  t.map fun (k, v) => ⟨.read k.val, .done [[v.val]]⟩

private theorem reads_run (t : List Cell) (e : Ending) : Runs (readAll t (.stop e)) (fetched t) e := by
  induction t with
  | nil => exact .stop
  | cons x t ih => exact .done ih

/-- Every well-formed stored value yields an actual successful trace in this model. -/
theorem getter_funded {f : Lane} {base : Felt} {m : Memory} {v : Words}
    (ok : v.Valid) (small : v.size < 2 ^ 32) (stored : Bytes.Holds m (field f base v)) :
    Runs (getter f base m []) (fetched (field f base v)) (.returned (v.encode.map Fin.val)) := by
  unfold getter
  rw [ite_eq_left rfl, Bytes.read_complete ok small stored]
  exact reads_run _ _

/-- Replies of an empty contract on the fresh-deployment path. No account storage
read on this path is allowed to observe a prior colliding write. The real host replay
checks this separately. -/
def fresh (q : Request) : Exchange := ⟨q, .done (match q with | .read _ => [[0]] | _ => [])⟩

private theorem writes_run (t : List Cell) {next : Behaviour} {xs : List Exchange} {e : Ending}
    (h : Runs next xs e) : Runs (writeAll t next) ((writeRequests t).map fresh ++ xs) e := by
  induction t with
  | nil => exact h
  | cons x t ih => exact .done ih

private theorem credit_empty (base : Nat) {amount : Nat} (small : amount < 2 ^ 256)
    {next : Behaviour} {xs : List Exchange} {e : Ending} (h : Runs next xs e) :
    Runs (credit base amount next) ((creditRequests base amount).map fresh ++ xs) e := by
  refine .done ?_
  simp [require, told]
  refine .done ?_
  simp [require, told, small]
  exact .done (.done h)

/-- Every valid, storable constructor input with nonzero addresses has an explicit
successful sequence of exchanges in the model, including the two events and both
limbs of both balances. The read replies are zero on this sequence. -/
theorem constructor_fresh (f : Layout) {p : Args} (valid : p.Valid)
    (fitsName : p.name.size < 2 ^ 32) (fitsSymbol : p.symbol.size < 2 ^ 32)
    (owner : p.owner ≠ 0) (recipient : p.recipient ≠ 0) :
    constructor f p.encode = some (initialise f p) ∧
    Runs (initialise f p) ((requests f p 0 0 0).map fresh) (.returned []) := by
  constructor
  · simp [constructor, parse_encode valid, fitsName, fitsSymbol]
  · have small := (amount_parts valid).2.2
    unfold requests
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Nat.zero_add]
    unfold initialise require
    rw [ite_eq_left owner]
    refine .done (.done ?_)
    simp [told]
    refine .done (.done (writes_run _ ?_))
    unfold mint require
    rw [ite_eq_left recipient]
    exact credit_empty _ small (credit_empty _ small (.done .stop))

/-- A failure after any prefix of writes ends the call with precisely the host
reason and no attempt to write any later cell. -/
theorem write_failure (before after : List Cell) (k v : Felt) (reason : List Word) (next : Behaviour) :
    Runs (writeAll (before ++ (k, v) :: after) next)
      ((writeRequests before).map fresh ++ [⟨.write k.val v.val, .failed reason⟩])
      (.panicked reason) := by
  induction before with
  | nil => exact .failed
  | cons x t ih => exact .done ih

end HairyCairoSpec.Contract.Metadata
