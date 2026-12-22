import HairyCairoSpec.EndToEnd.Link

/-!
# The Starknet host of Cairo 2.22.0

Storage, events, messages, class table, calls, deployments, gas and rollback, as an instance of
`EndToEnd.Host`. It follows the testing host of the pinned runner,
`cairo-lang-runner-2.22.0/src/casm_run/mod.rs` (`execute_syscall` and `call_entry_point`), and is
compared with it by `tools/check_starknet_host.py`. It is not a model of a sequencer.

What the model does not cover ends the whole transaction with a `Stop` in the world. No caller can
catch that, so a gap never looks like an ordinary failure. See docs/spec/24-starknet-host.md.
-/

namespace HairyCairoSpec.Starknet

open HairyCairoSpec.EndToEnd

/-- ASCII text as a felt, big endian. The same reading as `Sierra.SystemCall.selector`. -/
@[irreducible] def text (s : String) : Felt :=
  Felt.ofNat' (s.toList.foldl (fun n c => n * 256 + c.toNat) 0)

/-- Contract addresses and class hashes. Compiled code relies on this range and does not check it. -/
abbrev Hash := Fin (2 ^ 251)

/-- The word that a program sees. -/
def Hash.felt (h : Hash) : Felt := Felt.ofNat' h.val

/-- The address that a word stands for. -/
def Hash.read (x : Felt) : Option Hash := if h : x.val < 2 ^ 251 then some ⟨x.val, h⟩ else none

/-- A list that fits. `cap` bounds every list in a frame, a request or a result. -/
abbrev Span (cap : Nat) := { l : List Felt // l.length ≤ cap }

/-! ## Invocations -/

/-- What all frames of a transaction share. -/
structure Tx (cap : Nat) where
  /-- Block number. -/
  block : Fin (2 ^ 64)
  /-- Block timestamp. -/
  time : Fin (2 ^ 64)
  /-- Sequencer address. -/
  sequencer : Hash
  /-- Transaction version. -/
  version : Felt
  /-- The account that sent the transaction. -/
  account : Hash
  /-- Fee limit of old transaction versions. -/
  maxFee : Fin (2 ^ 128)
  /-- Signature. -/
  signature : Span cap
  /-- Transaction hash. -/
  hash : Felt
  /-- Chain identifier. -/
  chain : Felt
  /-- Nonce. -/
  nonce : Felt
  /-- Resource, largest amount and largest price per unit. -/
  bounds : { l : List (Felt × Fin (2 ^ 64) × Fin (2 ^ 128)) // l.length ≤ cap }
  /-- Tip. -/
  tip : Fin (2 ^ 128)
  /-- Paymaster data. -/
  paymaster : Span cap
  /-- Data availability mode of the nonce. -/
  nonceMode : Fin (2 ^ 32)
  /-- Data availability mode of the fee. -/
  feeMode : Fin (2 ^ 32)
  /-- Account deployment data. -/
  deployment : Span cap
  /-- Proof facts. -/
  facts : Span cap

/-- How a frame was entered. -/
inductive Kind where
  /-- By a call to a contract. -/
  | external
  /-- By a library call: the caller's address and storage, another class. -/
  | library
  /-- By a deployment. -/
  | constructor
  deriving DecidableEq, Repr

/-- One frame. Its class is part of it, so code replaced during the frame does not affect it. -/
structure Frame (cap : Nat) where
  /-- The transaction. -/
  tx : Tx cap
  /-- How it was entered. -/
  kind : Kind
  /-- The class that runs. -/
  cls : Hash
  /-- The caller that the program sees. -/
  caller : Hash
  /-- The contract whose storage it uses. -/
  address : Hash
  /-- Entry point. -/
  selector : Felt
  /-- Arguments. -/
  calldata : Span cap
  /-- Gas before the entry charge of 10000. -/
  gas : Fin (2 ^ 64)

/-- The reply to `get_execution_info` by content, in the longest layout (version 3): block,
transaction with each of its lists, and call. -/
def Frame.info {cap : Nat} (i : Frame cap) : List (List Felt) :=
  let n (k : Nat) : Felt := Felt.ofNat' k
  [[n i.tx.block, n i.tx.time, i.tx.sequencer.felt],
   [i.tx.version, i.tx.account.felt, n i.tx.maxFee], i.tx.signature.val,
   [i.tx.hash, i.tx.chain, i.tx.nonce],
   i.tx.bounds.val.flatMap fun b => [b.1, n b.2.1, n b.2.2], [n i.tx.tip], i.tx.paymaster.val,
   [n i.tx.nonceMode, n i.tx.feeMode], i.tx.deployment.val, i.tx.facts.val,
   [i.caller.felt, i.address.felt, i.selector]]

/-! ## The world -/

/-- Something published by a contract. -/
inductive Notice where
  /-- An event. -/
  | event (keys data : List Felt)
  /-- A message to L1. -/
  | message (to : Felt) (payload : List Felt)
  deriving DecidableEq, Repr

/-- Why the host gave up the whole transaction. It is never an answer to the program. -/
inductive Stop where
  /-- A system call, or a shape of its arguments, that the model does not have. -/
  | unsupported (selector : Felt)
  /-- A contract whose class is not declared. No system call can lead to this. -/
  | undeclared (cls : Hash)
  /-- A request with more gas than its frame got, or a result with more gas than its budget. -/
  | inflated
  /-- A list longer than the limit. -/
  | oversized
  /-- A frame that did not end in a return, a panic or a refusal. The runner has no reply for it. -/
  | unanswerable
  deriving DecidableEq, Repr

/-- Everything that outlives a frame. -/
structure World where
  /-- Storage, newest first. -/
  cells : List ((Hash × Felt) × Felt) := []
  /-- The class of each deployed contract, newest first. -/
  classes : List (Hash × Hash) := []
  /-- Events and messages of all contracts in one order. -/
  notices : List (Hash × Notice) := []
  /-- Set once the transaction was given up. -/
  stop : Option Stop := none
  deriving DecidableEq, Repr

/-- A cell that was never written is 0. -/
def World.read (w : World) (a : Hash) (k : Felt) : Felt := (w.cells.lookup (a, k)).getD 0

/-- Write one cell. -/
def World.write (w : World) (a : Hash) (k v : Felt) : World :=
  { w with cells := ((a, k), v) :: w.cells }

/-- Set the class of a contract. -/
def World.assign (w : World) (a c : Hash) : World := { w with classes := (a, c) :: w.classes }

/-- Forget a contract. -/
def World.remove (w : World) (a : Hash) : World :=
  { w with classes := w.classes.filter (·.1 ≠ a) }

/-- Publish an event or a message. -/
def World.publish (w : World) (a : Hash) (n : Notice) : World :=
  { w with notices := w.notices ++ [(a, n)] }

/-- Give up the transaction. -/
def World.halt (w : World) (c : Stop) : World := { w with stop := some c }

/-! ## Requests -/

/-- The system calls of the model. -/
inductive Op where
  /-- `storage_read_syscall`. -/
  | read (domain key : Felt)
  /-- `storage_write_syscall`. -/
  | write (domain key value : Felt)
  /-- `emit_event_syscall`. -/
  | emit (keys data : List Felt)
  /-- `send_message_to_l1_syscall`. -/
  | message (to : Felt) (payload : List Felt)
  /-- `get_execution_info_syscall`, all versions. -/
  | info
  /-- `call_contract_syscall`. -/
  | call (to selector : Felt) (data : List Felt)
  /-- `library_call_syscall`. -/
  | library (cls selector : Felt) (data : List Felt)
  /-- `deploy_syscall`. -/
  | deploy (cls salt : Felt) (data : List Felt) (fromZero : Bool)
  /-- `replace_class_syscall`. -/
  | replace (cls : Felt)
  /-- `get_class_hash_at_syscall`. -/
  | classAt (address : Felt)
  /-- `get_block_hash_syscall`. -/
  | blockHash (number : Fin (2 ^ 64))
  deriving DecidableEq, Repr

/-- The only place where selectors are interpreted. Every other request is unsupported. That includes
`meta_tx_v0_syscall`: the runner writes a failure over its arguments, so the run breaks off and no
program ever sees a reply. -/
def decode (q : Request) : Option Op :=
  let is (s : String) : Bool := q.selector = text s
  if is "StorageRead" then match q.args with
    | [[d], [k]] => some (.read d k) | _ => none
  else if is "StorageWrite" then match q.args with
    | [[d], [k], [v]] => some (.write d k v) | _ => none
  else if is "EmitEvent" then match q.args with
    | [ks, ds] => some (.emit ks ds) | _ => none
  else if is "SendMessageToL1" then match q.args with
    | [[to], p] => some (.message to p) | _ => none
  else if is "GetExecutionInfo" then match q.args with
    | [] => some .info | _ => none
  else if is "CallContract" then match q.args with
    | [[a], [s], p] => some (.call a s p) | _ => none
  else if is "LibraryCall" then match q.args with
    | [[c], [s], p] => some (.library c s p) | _ => none
  else if is "Deploy" then match q.args with
    | [[c], [s], p, [z]] => some (.deploy c s p (z ≠ 0)) | _ => none
  else if is "ReplaceClass" then match q.args with
    | [[c]] => some (.replace c) | _ => none
  else if is "GetClassHashAt" then match q.args with
    | [[a]] => some (.classAt a) | _ => none
  else if is "GetBlockHash" then match q.args with
    | [[b]] => if h : b.val < 2 ^ 64 then some (.blockHash ⟨b.val, h⟩) else none
    | _ => none
  else none

/-! ## One request -/

/-- What does not change during a transaction. -/
structure Net where
  /-- The entry selectors of each declared class, and whether it has a constructor. -/
  declared : List (Hash × List Felt × Bool)
  /-- Known block hashes. -/
  blocks : List (Fin (2 ^ 64) × Felt)
  /-- The address of a new contract, from salt, class, calldata and deployer. It is a parameter: no
  theorem here needs that two deployments get different addresses. -/
  derive : Felt → Hash → List Felt → Option Hash → Hash

/-- The part of a call that the callee gets back before its entry charge. -/
def entryCost : Nat := 10000

/-- Prices of the runner. The compiler has charged 10000 more in front of each system call. -/
def Op.price : Op → Nat
  | .read .. | .write .. | .message .. | .replace _ | .classAt _ | .blockHash _ => 5000
  | .emit .. | .info => 1000
  | .call .. | .library .. => 61000
  | .deploy .. => 80000

/-- The result of one request: a reply, or a frame to run first. -/
inductive Move (cap : Nat) where
  /-- The host answers. -/
  | answer (r : Reply) (w : World)
  /-- The host starts a frame. -/
  | enter (j : Frame cap) (w : World)

/-- The entry point of constructors, `starknet_keccak("constructor")`. -/
@[irreducible] def constructorSelector : Felt :=
  Felt.ofNat' 0x28ffe4ff0f226a9107253e17a904099aa4f63a02a5621de0576e5aa71bc5194

variable {cap : Nat}

/-- An ordinary failure, which the program sees and can catch. -/
def fail (g : Nat) (w : World) (why : List String) : Move cap :=
  .answer ⟨g, .failed (why.map text)⟩ w

/-- Give up. The reply is a filler for a run that no longer counts. -/
def quit (g : Nat) (w : World) (why : Stop) : Move cap := .answer ⟨g, .failed []⟩ (w.halt why)

/-- A declared class and its entry points. -/
def Net.find (n : Net) (c : Felt) : Option (Hash × List Felt × Bool) :=
  (Hash.read c).bind fun c => (n.declared.lookup c).map (c, ·)

/-- Start a frame, with the gas left after the price and the entry charge handed back. -/
def enter (i : Frame cap) (w : World) (g : Nat) (kind : Kind) (cls caller address : Hash)
    (selector : Felt) (data : List Felt) : Move cap :=
  if h : data.length ≤ cap ∧ g + entryCost < 2 ^ 64 then
    .enter ⟨i.tx, kind, cls, caller, address, selector, ⟨data, h.1⟩, ⟨g + entryCost, h.2⟩⟩ w
  else quit g w .oversized

/-- A request that was paid for. `g` is the gas left after its price. -/
def act (n : Net) (i : Frame cap) (w : World) (g : Nat) (op : Op) : Move cap :=
  let ok (data : List (List Felt)) (v : World) : Move cap := .answer ⟨g, .done data⟩ v
  match op with
  | .read d k =>
    if d ≠ 0 then fail g w ["Unsupported address domain"] else ok [[w.read i.address k]] w
  | .write d k v =>
    if d ≠ 0 then fail g w ["Unsupported address domain"] else ok [] (w.write i.address k v)
  | .emit ks ds => ok [] (w.publish i.address (.event ks ds))
  | .message to p => ok [] (w.publish i.address (.message to p))
  | .info => ok i.info w
  | .blockHash b => match n.blocks.lookup b with
    | some h => ok [[h]] w
    | none => fail g w ["GET_BLOCK_HASH_NOT_SET"]
  | .classAt a => match (Hash.read a).bind fun a => w.classes.lookup a with
    | some c => ok [[c.felt]] w
    | none => ok [[0]] w
  | .replace c => match n.find c with
    | some (c, _) => ok [] (w.assign i.address c)
    | none => fail g w ["CLASS_HASH_NOT_FOUND"]
  | .call to selector data =>
    match (Hash.read to).bind fun a => (w.classes.lookup a).map (a, ·) with
    | none => fail g w ["CONTRACT_NOT_DEPLOYED", "ENTRYPOINT_FAILED"]
    | some (a, c) => match n.declared.lookup c with
      | none => quit g w (.undeclared c)
      | some x =>
        if x.1.contains selector then enter i w g .external c i.address a selector data
        else fail g w ["ENTRYPOINT_NOT_FOUND", "ENTRYPOINT_FAILED"]
  | .library c selector data => match n.find c with
    | none => fail g w ["CLASS_HASH_NOT_DECLARED"]
    | some (c, x) =>
      if x.1.contains selector then enter i w g .library c i.caller i.address selector data
      else fail g w ["ENTRYPOINT_NOT_FOUND", "ENTRYPOINT_FAILED"]
  | .deploy c salt data zero => match n.find c with
    | none => fail g w ["CLASS_HASH_NOT_FOUND"]
    | some (c, x) =>
      let a := n.derive salt c data (if zero then none else some i.address)
      if (w.classes.lookup a).isSome then fail g w ["CONTRACT_ALREADY_DEPLOYED"]
      else if x.2 then
        enter i (w.assign a c) g .constructor c i.address a constructorSelector data
      else if data = [] then ok [[a.felt], []] (w.assign a c)
      else fail g w ["INVALID_CALLDATA_LEN"]

/-- One request in one world. `Host.child` and `Host.serve` are both read off this function. -/
def step (n : Net) (i : Frame cap) (w : World) (q : Request) : Move cap :=
  if w.stop.isSome then .answer ⟨q.gas, .failed []⟩ w else
  match decode q with
  | none => quit q.gas w (.unsupported q.selector)
  | some op =>
    if i.gas.val < q.gas then quit q.gas w .inflated
    else if q.gas < op.price then fail q.gas w ["Syscall out of gas"]
    else act n i w (q.gas - op.price) op

/-! ## The end of a frame -/

/-- What is wrong with the result of a frame that had `budget` gas, if anything. One more word must
fit, because the host appends one to the data of a failure. -/
def fault (cap budget : Nat) (o : Outcome) : Option Stop :=
  if budget < o.gas then some .inflated else match o.ending with
  | .returned d | .panicked d | .refused d => if d.length < cap then none else some .oversized
  | _ => some .unanswerable

/-- The address of the contract that a request deploys, if it is a deployment of a declared class. -/
def made (n : Net) (i : Frame cap) (q : Request) : Option Hash := match decode q with
  | some (.deploy c salt data zero) =>
    (Hash.read c).map fun c => n.derive salt c data (if zero then none else some i.address)
  | _ => none

/-- What the caller is told. The appended word depends on how the frame was entered. After a fault
the transaction is over, and the reply is a filler. -/
def answer (cap : Nat) (q : Request) (o : Outcome) (made : Option Hash) : Reply :=
  if (fault cap q.gas o).isSome then ⟨q.gas, .failed []⟩ else
  let last := if made.isSome then "CONSTRUCTOR_FAILED" else "ENTRYPOINT_FAILED"
  ⟨o.gas, match o.ending with
    | .returned d => .done (match made with | none => [d] | some a => [[a.felt], d])
    | .panicked d | .refused d => .failed (d ++ [text last])
    | _ => .failed []⟩

/-- The world after a frame. Only a frame that returns keeps its changes. A constructor that fails
also loses the address that was registered for it. -/
def commit (i : Frame cap) (w v : World) (o : Outcome) : World :=
  if v.stop.isSome then v else match fault cap i.gas.val o with
  | some f => v.halt f
  | none => match o.ending with
    | .returned _ => v
    | _ => if i.kind = .constructor then w.remove i.address else w

/-- **The host**, an instance of the host of chapter 19. -/
def host (cap : Nat) (n : Net) : Host (Frame cap) Request Reply Outcome World where
  child i w q := match step n i w q with
    | .enter j v => some (j, v)
    | .answer .. => none
  serve i w q := match step n i w q with
    | .answer r v => (r, v)
    | .enter .. => (⟨q.gas, .failed []⟩, w)
  reply i q o := answer cap q o (made n i q)
  commit := commit

/-- What a reader of a transaction is told. A given-up transaction has no outcome, whatever the code
of its first frame did afterwards. -/
inductive Report where
  /-- The transaction was given up. -/
  | stopped (why : Stop)
  /-- The first frame ended in this way and left this world. -/
  | ended (o : Outcome) (w : World)
  deriving DecidableEq, Repr

/-- Read the end of the first frame. -/
def report (o : Outcome) (w : World) : Report := match w.stop with
  | some s => .stopped s
  | none => .ended o w

/-! ## What a program may assume -/

/-- Shape and range of successful data. Compiled code trusts these ranges and does not check them. -/
def shape (i : Frame cap) (_ : Trace Request Reply) (q : Request) (data : List (List Felt)) :
    Prop := match decode q with
  | some (.read ..) | some (.blockHash _) => ∃ v, data = [[v]]
  | some (.write ..) | some (.emit ..) | some (.message ..) | some (.replace _) => data = []
  | some .info => data = i.info
  | some (.classAt _) => ∃ c : Hash, data = [[c.felt]]
  | some (.call ..) | some (.library ..) => ∃ d, data = [d] ∧ d.length ≤ cap
  | some (.deploy ..) => ∃ (a : Hash) (d : List Felt), data = [[a.felt], d] ∧ d.length ≤ cap
  | none => False

/-- **The interface of a Starknet contract**: `hosted` of chapter 19 with this shape. -/
abbrev starknet (cap : Nat) : Interface (Frame cap) Request Reply := hosted shape cap

/-- The limit for claims about contracts. Longer lists end the transaction visibly. -/
def releaseCap : Nat := 2 ^ 32

end HairyCairoSpec.Starknet
