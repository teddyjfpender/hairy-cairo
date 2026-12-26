import CairoVM.Execution.Deduction
import MeteredHistory
import MeteredResult
import MeteredSierra
import CairoVM.Builtins.Modulo.Fill
import Lean.Data.Json
import HairyCairoSpec.Host.Spending

/-! Differential execution for original metered classes. Only this tool imports
the independent VM. Hints propose cells. Check the completed immutable trace,
including dispatch, syscall sites and builtin stop pointers, a second time before reporting.
This process supplies concrete observations, never a contract-class grant. -/

open CairoVM CairoVM.Contracts Lean
namespace ClassRun

abbrev Check := Except String
abbrev Cells := List (Nat × Nat)

private def ptr (s : Int) (i : Nat) : Value := .relocatable ⟨s,i⟩
private def val (n : Nat) : Value := .felt (Felt.ofNat n)
private def decimal (s : String) : Check Nat := do
  let some n := s.toNat? | throw "expected a decimal field word"
  unless n < feltModulus && toString n == s do throw "field word outside profile"
  return n

private def read (m : Store) (a : Address) : Check Value := do
  let some v := m.read a | throw s!"unassigned {repr a}"
  return v

private def scalar (m : Store) (a : Address) : Check Nat := do
  let .felt n ← read m a | throw "expected felt"
  return n.val

private def pointer (m : Store) (a : Address) : Check Address := do
  let .relocatable p ← read m a | throw "expected pointer"
  return p

open HairyCairoSpec.Host

private def view (m : Store) (seg : Int) : CallABI.View :=
  fun i => match m.read ⟨seg,i⟩ with
    | some (.felt n) => some n.val
    | _ => none

private def payload (m : Store) (tag : Nat) (lo hi : Address) :=
  CallABI.decode (view m lo.segment) 4096 tag (lo.segment,lo.offset) (hi.segment,hi.offset)

private def span (m : Store) (seg : Int) (i : Nat) : Check (List Nat) := do
  let lo ← pointer m ⟨seg,i⟩
  let hi ← pointer m ⟨seg,i+1⟩
  let some result := payload m 0 lo hi | throw "invalid span"
  return result.words

private def put (m : Store) (a : Address) (v : Value) : Check Store :=
  (m.write a v).mapError fun e => reprStr e

private def block (s : Int) (i : Nat) (vs : Array Value) : Array Trace.Binding :=
  vs.mapIdx fun j v => ⟨⟨s,i+j⟩,v⟩

private def load (m : Store) (bs : Array Trace.Binding) : Check Store :=
  bs.foldlM (fun a b => put a b.address b.value) m

private def stack (r : Registers) (j : Json) : Check Address := do
  let base ← j.getObjValAs? String "register"
  unless base == "FP" || base == "AP" do throw "bad register"
  let n : Int := Int.ofNat (if base == "FP" then r.fp else r.ap) + (← j.getObjValAs? Int "offset")
  unless 0 ≤ n && n < 65536 do throw "stack offset"
  return ⟨1,n.toNat⟩

private def immediate (j : Json) : Check Int := do
  let s ← j.getObjValAs? String "Immediate"
  let some n := s.toInt? | throw "expected integer"
  unless toString n == s && n.natAbs < feltModulus do throw "noncanonical constant"
  return n

private def operand (m : Store) (r : Registers) (j : Json) : Check Value := do
  if (j.getObjVal? "Immediate").isOk then
    return val ((← immediate j) % (feltModulus : Int)).toNat
  if let .ok op := j.getObjVal? "BinOp" then
    let a ← read m (← stack r (← op.getObjVal? "a"))
    let b ← op.getObjVal? "b"
    let v ← if (b.getObjVal? "Immediate").isOk then do
      pure (val ((← immediate b) % (feltModulus : Int)).toNat)
    else read m (← stack r (← b.getObjVal? "Deref"))
    match ← op.getObjValAs? String "op" with
    | "Add" => return ← (a.add v).mapError fun err => reprStr err
    | "Mul" => return ← (a.mul v).mapError fun err => reprStr err
    | _ => throw "unsupported hint operand"
  read m (← stack r (← j.getObjVal? "Deref"))

private def arg (m : Store) (r : Registers) (j : Json) : Check Nat := do
  let .felt n ← operand m r j | throw "expected field operand"
  return n.val

private def addressArg (m : Store) (r : Registers) (j : Json) : Check Address := do
  let .relocatable a ← operand m r j | throw "expected address operand"
  return a

private def ascii (s : String) : Nat := s.toList.foldl (fun n c => n*256 + c.toNat) 0

abbrev Context := Metered.Context

private def contextCells (ctx : Context) (seg : Int) : Array Trace.Binding :=
  block seg 2 #[val ctx.caller,val ctx.address,val ctx.selector]

/-- One edge to a distinct account. Only the driver constructs this function.
It calls the same checked interpreter with a fresh store, the caller's address,
the requested calldata and the actual residual budget. -/
structure Peer where
  address : Nat
  selector : Nat
  invoke : Nat → List Nat → Check (CallJournal.World × CallABI.Outcome × Nat × Json × Metered.Evidence)

structure Host where
  peer : Option Peer := none
  child : Option (CallJournal.World × CallJournal.Op × Metered.Evidence) := none
  context : Context
  mem : Store
  storage : Cells
  cursor : Nat := 0
  fresh : Int := 32
  effects : Array Json := #[]

/-- Failed six-cell request followed by remaining gas, tag and panic span.
No publication, write or child execution takes place at this site. -/
private def refused (s : Host) (request : Array Json) (left : Nat) (data : List Nat)
    (missing : Bool := false) : Check Host := do
  let reply := block 3 (s.cursor+6) #[val left,val 1,ptr s.fresh 0,ptr s.fresh data.length]
  let m ← load s.mem (reply ++ block s.fresh 0 (data.toArray.map val))
  let row := request ++ #[.str (toString left),.str "1",toJson (data.map toString)]
  let effect := Json.arr (if missing then row.push .null else row)
  return {s with mem := m, fresh := s.fresh+1, cursor := s.cursor+10, effects := s.effects.push effect}

private def service (s : Host) (r : Registers) (j : Json) : Check Host := do
  let p ← pointer s.mem (← stack r (← j.getObjVal? "base"))
  let offset ← decimal (← j.getObjValAs? String "add")
  unless p.segment == 3 && p.offset + offset == s.cursor do throw "unexpected system pointer"
  let atCell := fun n => scalar s.mem ⟨3, s.cursor + n⟩
  let tag ← atCell 0
  let gas ← atCell 1
  let mut next := s.storage
  let mut out := #[]
  let mut row := #[]
  let mut start := 0
  if tag == ascii "LibraryCall" then
    -- The pinned runner receives an empty class-hash registry. This path
    -- cannot witness a successful delegate call to a deployed library.
    let hash ← atCell 2
    let sel ← atCell 3
    let args ← span s.mem 3 (s.cursor+4)
    let reason := if gas < 61000 then "Syscall out of gas" else "CLASS_HASH_NOT_DECLARED"
    let left := if gas < 61000 then gas else gas-61000
    return ← refused s #[.str "LibraryCall",.str (toString gas),.str (toString hash),
      .str (toString sel),toJson (args.map toString)] left [ascii reason]
  if tag == ascii "CallContract" then
    let address ← atCell 2
    let selector ← atCell 3
    let args ← span s.mem 3 (s.cursor+4)
    if s.context.emptyDeployments then
      if s.peer.isSome then throw "peer in empty deployment map"
      let left := if gas < 61000 then gas else gas-61000
      let words := if gas < 61000 then [ascii "Syscall out of gas"]
        else [ascii "CONTRACT_NOT_DEPLOYED", ascii "ENTRYPOINT_FAILED"]
      return ← refused s #[.str "CallContract",.str (toString gas),.str (toString address),
        .str (toString selector),toJson (args.map toString)] left words true
    let some peer := s.peer | throw "unbound or recursive child"
    unless gas ≥ 61000 && s.child.isNone && address == peer.address &&
        address != s.context.address && selector == peer.selector do throw "call outside peer profile"
    -- The child is precharged 10,000 by its own wrapper. Charge it only once.
    let (world,outcome,left,report,evidence) ← peer.invoke (gas-51000) args
    let data := outcome.words ++ (if outcome.panic then [ascii "ENTRYPOINT_FAILED"] else [])
    let failed := CallABI.tag outcome.panic
    let reply := block 3 (s.cursor+6) #[val left,val failed,ptr s.fresh 0,ptr s.fresh data.length]
    let m ← load s.mem (reply ++ block s.fresh 0 (data.toArray.map val))
    let op := CallJournal.Op.invoke gas address selector args left failed data
    let effect := Json.arr #[.str "CallContract",.str (toString gas),.str (toString address),
      .str (toString selector),toJson (args.map toString),.str (toString left),.str (toString failed),
      toJson (data.map toString),report]
    return {s with mem := m, fresh := s.fresh+1, cursor := s.cursor+10,
                   child := some (world,op,evidence), effects := s.effects.push effect}
  if tag == ascii "GetExecutionInfo" then
    unless gas ≥ 1000 do throw "execution info gas"
    -- Only the call context is supported. A request for the block or
    -- transaction pointers must encounter an unassigned cell.
    let writes := block 3 (s.cursor+2) #[val (gas-1000),val 0,ptr s.fresh 0]
    let m ← load s.mem (writes ++ contextCells s.context s.fresh)
    let effect := (["GetExecutionInfo",toString gas,toString (gas-1000),"0"] : List String)
    return {s with mem := m, fresh := s.fresh+1, cursor := s.cursor+5,
                   effects := s.effects.push (toJson effect)}
  if tag == ascii "StorageRead" || tag == ascii "StorageWrite" then
    unless (← atCell 2) == 0 do throw "unsupported storage domain"
    let key ← atCell 3
    unless key < 2^251 do throw "invalid storage address"
    if gas < 5000 then
      let read := tag == ascii "StorageRead"
      let name := if read then "StorageRead" else "StorageWrite"
      let reply := s.cursor + (if read then 4 else 5)
      let error := ascii "Syscall out of gas"
      let cells := block 3 reply #[val gas,val 1,ptr s.fresh 0,ptr s.fresh 1]
      let m ← load s.mem (cells ++ block s.fresh 0 #[val error])
      let mut fields := #[toJson name,toJson (toString gas),toJson "0",toJson (toString key)]
      if !read then fields := fields.push (toJson (toString (← atCell 4)))
      let effect := Json.arr (fields ++ #[toJson (toString gas),toJson "1",toJson [toString error]])
      return {s with mem := m, cursor := reply+4, fresh := s.fresh+1,
                     effects := s.effects.push effect}
    if tag == ascii "StorageRead" then
      let n := (s.storage.lookup key).getD 0
      row := #[toJson "StorageRead",toJson (toString gas),toJson "0",toJson (toString key)]
      out := #[gas-5000,0,n]
      start := 4
    else
      let n ← atCell 4
      next := (key,n) :: next
      row := #[toJson "StorageWrite",toJson (toString gas),toJson "0",toJson (toString key),toJson (toString n)]
      out := #[gas-5000,0]
      start := 5
  else if tag == ascii "EmitEvent" then
    let ks ← span s.mem 3 (s.cursor+2)
    let data ← span s.mem 3 (s.cursor+4)
    row := #[toJson "EmitEvent",toJson (toString gas),toJson (ks.map toString),toJson (data.map toString)]
    if gas < 1000 then return ← refused s row gas [ascii "Syscall out of gas"]
    start := 6
    out := #[gas-1000,0]
  else throw s!"unsupported syscall {tag}"
  let m ← load s.mem (block 3 (s.cursor+start) (out.map val))
  let effect := Json.arr (row ++ out.map (fun x => toJson (toString x)))
  return { s with
    mem := m, storage := next, cursor := s.cursor+start+out.size, effects := s.effects.push effect }

private def hint (s : Host) (r : Registers) (j : Json) : Check Host := do
  let kind ← j.getObjValAs? String "kind"
  if kind == "SystemCall" then return ← service s r j
  let loc := fun k => do stack r (← j.getObjVal? k)
  let get := fun k => do arg s.mem r (← j.getObjVal? k)
  if kind == "AllocSegment" then
    return {s with mem := ← put s.mem (← loc "dst") (ptr s.fresh 0), fresh := s.fresh + 1}
  let addr := fun k => do addressArg s.mem r (← j.getObjVal? k)
  if kind == "TestLessThanOrEqualAddress" then
    let a ← addr "lhs"
    let b ← addr "rhs"
    unless a.segment == b.segment do throw "unrelated addresses"
    return {s with mem := ← put s.mem (← loc "dst") (val (if a.offset ≤ b.offset then 1 else 0))}
  if kind == "SquareRoot" then
    return {s with mem := ← put s.mem (← loc "dst") (val (← get "value").sqrt)}
  if kind == "WideMul128" then
    let p := (← get "lhs") * (← get "rhs")
    let m ← put s.mem (← loc "high") (val (p / 2^128))
    return {s with mem := ← put m (← loc "low") (val (p % 2^128))}
  if kind == "EvalCircuit" then
    let na ← get "n_add_mods"
    let nm ← get "n_mul_mods"
    let a ← addr "add_mod_builtin"
    let b ← addr "mul_mod_builtin"
    unless a.segment == 13 && b.segment == 14 && na+nm ≤ 4096 && nm > 0 do
      throw "unsupported circuit dimensions"
    let mut m ← put s.mem ⟨b.segment,b.offset+6⟩ (val nm)
    if na > 0 then
      for i in [:5] do
        m ← put m ⟨a.segment,a.offset+i⟩ (← read m ⟨b.segment,b.offset+i⟩)
      m ← put m ⟨a.segment,a.offset+6⟩ (val na)
    let add := if na > 0 then some (Builtin.Modulo.FillRequest.mk a na) else none
    let mem ← (Builtin.Modulo.fillMemory m add (some ⟨b,nm⟩)).mapError fun err =>
      s!"circuit proposal refused {repr err}"
    return {s with mem := mem}
  if kind == "LinearSplit" then
    let v ← get "value"
    let divisor ← get "scalar"
    unless divisor > 0 do throw "zero scalar"
    let x := min (← get "max_x") (v / divisor)
    let m ← put s.mem (← loc "x") (val x)
    return {s with mem := ← put m (← loc "y") (val (v - divisor*x))}
  let a ← get "lhs"
  let b ← get "rhs"
  if kind == "DivMod" then
    unless b > 0 do throw "zero divisor"
    let m ← put s.mem (← loc "quotient") (val (a/b))
    return {s with mem := ← put m (← loc "remainder") (val (a%b))}
  unless kind == "TestLessThan" || kind == "TestLessThanOrEqual" do throw s!"unsupported hint {kind}"
  let yes := a < b || (kind == "TestLessThanOrEqual" && a == b)
  return {s with mem := ← put s.mem (← loc "dst") (val (if yes then 1 else 0))}

/-- Decode the immutable syscall segment again without using the hint handler.
The caller fixes the stop pointer. A partial final record is an error. -/
def journal (m : Store) (ctx : Context) (stop : Nat) : Check (List CallJournal.Op) := do
  let mut cursor := 0
  let mut ops := []
  for _ in [:stop] do
    if cursor == stop then break
    let base := cursor
    let get := fun i => scalar m ⟨3,base+i⟩
    let kind ← get 0
    let gas ← get 1
    if kind == ascii "LibraryCall" then
      let hash ← get 2
      let sel ← get 3
      let args ← span m 3 (cursor+4)
      let left := if gas < 61000 then gas else gas-61000
      let reason := if gas < 61000 then "Syscall out of gas" else "CLASS_HASH_NOT_DECLARED"
      unless (← get 6) == left && (← get 7) == 1 &&
        (← span m 3 (cursor+8)) == [ascii reason] do throw "invalid library refusal"
      ops := CallJournal.Op.libraryMiss gas hash sel args :: ops
      cursor := cursor+10
    else if kind == ascii "CallContract" then
      let target ← get 2
      let selector ← get 3
      let args ← span m 3 (cursor+4)
      let left ← get 6
      let tag ← get 7
      let words ← span m 3 (cursor+8)
      if ctx.emptyDeployments then
        unless left == Metered.missingLeft gas && tag == 1 && words == Metered.missingWords gas do
          throw "invalid missing contract response"
        ops := CallJournal.Op.contractMiss gas target selector args :: ops
      else
        unless target != ctx.address && gas ≥ 61000 && left ≤ gas-51000 && tag ≤ 1 do
          throw "invalid child response"
        ops := CallJournal.Op.invoke gas target selector args left tag words :: ops
      cursor := cursor+10
    else if kind == ascii "GetExecutionInfo" then
      unless gas ≥ 1000 && (← get 2) == gas-1000 && (← get 3) == 0 do throw "info response"
      let p ← pointer m ⟨3,cursor+4⟩
      unless p.offset == 0 && p.segment ≥ 32 &&
        (← scalar m ⟨p.segment,2⟩) == ctx.caller && (← scalar m ⟨p.segment,3⟩) == ctx.address &&
        (← scalar m ⟨p.segment,4⟩) == ctx.selector do throw "caller context"
      ops := CallJournal.Op.info gas ctx.caller ctx.address ctx.selector :: ops
      cursor := cursor + 5
    else if kind == ascii "EmitEvent" then
      let keys ← span m 3 (cursor+2)
      let data ← span m 3 (cursor+4)
      if gas < 1000 then
        unless (← get 6) == gas && (← get 7) == 1 &&
            (← span m 3 (cursor+8)) == [ascii "Syscall out of gas"] do throw "failed event response"
        ops := CallJournal.Op.eventFailure gas keys data :: ops
        cursor := cursor + 10
      else
        unless (← get 6) == gas-1000 && (← get 7) == 0 do throw "event response"
        ops := CallJournal.Op.emit gas keys data :: ops
        cursor := cursor + 8
    else
      let key ← get 3
      unless (← get 2) == 0 && key < 2^251 do throw "storage request"
      if gas < 5000 then
        let read := kind == ascii "StorageRead"
        unless read || kind == ascii "StorageWrite" do throw "unknown storage request"
        let attempt ← if read then pure none else some <$> get 4
        let reply := if read then 4 else 5
        unless (← get reply) == gas && (← get (reply+1)) == 1 &&
            (← span m 3 (cursor+reply+2)) == [ascii "Syscall out of gas"] do
          throw "invalid storage syscall failure"
        ops := CallJournal.Op.storageFailure gas key attempt :: ops
        cursor := cursor + reply + 4
      else if kind == ascii "StorageRead" then
        unless (← get 4) == gas-5000 && (← get 5) == 0 do throw "read response"
        ops := CallJournal.Op.read gas key (← get 6) :: ops
        cursor := cursor + 7
      else
        unless kind == ascii "StorageWrite" && (← get 5) == gas-5000 && (← get 6) == 0 do
          throw "write response"
        ops := CallJournal.Op.write gas key (← get 4) :: ops
        cursor := cursor + 7
    if cursor > stop then throw "truncated syscall"
  unless cursor == stop do throw "wrong syscall length"
  return ops.reverse

/-- The observable host transition of one frame. -/
structure Frame where
  context : Context
  before : CallJournal.World
  after : CallJournal.World
  ops : List CallJournal.Op
  stop : Nat
  remaining : Nat

def world (w : CallJournal.World) : Metered.World := ⟨w.cells,w.events⟩
def outcome (o : CallABI.Outcome) : Metered.Outcome := ⟨o.panic,o.words⟩
def op : CallJournal.Op → Metered.Op
  | .read g k v => .read g k v
  | .write g k v => .write g k v
  | .info g c a s => .info g c a s
  | .emit g ks ds => .emit g ks ds
  | .libraryMiss g h s args => .libraryMiss g h s args
  | .storageFailure g k v => .storageFailure g k v
  | .eventFailure g ks ds => .eventFailure g ks ds
  | .contractMiss g a s args => .contractMiss g a s args
  | .invoke g a s args left tag data => .invoke g a s args left tag data

/-- Translation preserves the full ordered journal. In particular this
does not follow merely from equal post-state storage. -/
theorem replay (s : CallJournal.World) (xs : List CallJournal.Op) :
    Metered.replay (world s) (xs.map op) = (CallJournal.replay s xs).map world := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | info | invoke | libraryMiss | storageFailure | eventFailure | contractMiss => exact ih s
    | read g k v =>
      simp only [List.map_cons,op,Metered.replay,CallJournal.replay]
      change (if CallJournal.get s k = v then _ else _) = _
      split <;> simp_all
    | write g k v => exact ih {s with cells := (k,v)::s.cells}
    | emit g ks ds => exact ih {s with events := s.events ++ [(ks,ds)]}

theorem settlement (s : CallJournal.World) (xs : List CallJournal.Op) (o : CallABI.Outcome) :
    Metered.close (world s) (xs.map op) (outcome o) =
      (CallJournal.close s xs o).map world := by
  unfold Metered.close CallJournal.close
  rw [replay]
  cases h : CallJournal.replay s xs with
  | none => rfl
  | some t => cases ho : o.panic <;> simp [Metered.settle,outcome,ho]

def receipt (a : Frame) (o : CallABI.Outcome) (steps : Nat) (used : List Nat) : Metered.Receipt :=
  ⟨outcome o,a.remaining,a.ops.map op,world a.after,steps,used⟩

/-- Every witness passing the metered upstream frame check has an actual
VM store and the same local storage and event transition. An invoke row
is separately closed by the upstream pair checker. -/
theorem accepted {q : Metered.Request} {e : Metered.Entry} {w : Metered.Witness}
    {a : Frame} {o : CallABI.Outcome} {n : Nat} {used : List Nat}
    (pre : q.before = world a.before)
    (ok : Metered.frame q e (receipt a o n used) w = true) :
    CallJournal.close a.before a.ops o = some a.after ∧
    ∃ m, Metered.Certified q e (receipt a o n used) w m := by
  obtain ⟨m,c⟩ := Metered.frame_sound ok
  have h := c.applied
  rw [pre] at h
  change Metered.close (world a.before) (a.ops.map op) (outcome o) = some (world a.after) at h
  rw [settlement] at h
  obtain ⟨t,closed,eq⟩ := Option.map_eq_some_iff.mp h
  have inj : Function.Injective world := by
    rintro ⟨_,_⟩ ⟨_,_⟩ same
    simpa [world] using same
  exact ⟨(inj eq) ▸ closed,m,c⟩

/-- A second decision, independent of successful compilation or trace checking.
The caller supplies the layout and the transfer amount for this trace. -/
def spend (l : Spending.Layout) (a : Frame) (amount : Nat) (o : CallABI.Outcome) : Bool :=
  Spending.check l a.before a.after a.context.caller amount o

/-- Any accepted witness that passes the spending monitor for a denied call
contains the panic tag in its checked store and rolls back every effect. -/
theorem denied {q : Metered.Request} {e : Metered.Entry} {w : Metered.Witness}
    {a : Frame} {o : CallABI.Outcome} {l : Spending.Layout} {amount n : Nat} {used : List Nat}
    (pre : q.before = world a.before) (caller : q.ctx.caller = a.context.caller)
    (ok : Metered.frame q e (receipt a o n used) w = true)
    (law : spend l a amount o = true) (argument : q.args.toList.map Fin.val = [amount])
    (bad : q.ctx.caller ≠ CallJournal.get a.before l.spender ∨ CallJournal.get a.before l.grant < amount) :
    a.after = a.before ∧ o.panic = true ∧ q.args.toList.map Fin.val = [amount] ∧
    ∃ m, Metered.Certified q e (receipt a o n used) w m ∧
      m.read ⟨1,w.fixture.final.ap-3⟩ = some (val 1) := by
  obtain ⟨_,m,c⟩ := accepted pre ok
  rw [caller] at bad
  obtain ⟨panic,rolled⟩ := Spending.denied law bad
  have tag := c.tag
  change _ = some (val o.panic.toNat) at tag
  rw [panic] at tag
  exact ⟨rolled,panic,argument,m,c,tag⟩

private def monitor (q : Json) (args : Array Nat) (a : Frame) (o : CallABI.Outcome) :
    Check (List (String × Json)) := do
  if (q.getObjVal? "spending").isOk then
    let slots ← (← q.getObjValAs? (List String) "spending").mapM decimal
    let [p,r,g,s,e] := slots | throw "expected spending layout"
    let [n] := args.toList | throw "expected transfer amount"
    unless decide [p,r,g,s].Nodup do throw "aliasing storage keys"
    let .info _ caller addr sel :: _ := a.ops | throw "missing call context"
    unless caller == a.context.caller && addr == a.context.address && sel == a.context.selector do
      throw "wrong call context"
    return [("spending_ok",toJson (spend ⟨p,r,g,s,e⟩ a n o))]
  return []

private def entry (q : Json) : Check Metered.Entry := do
  let kind ← match ← q.getObjValAs? String "kind" with
    | "EXTERNAL" => pure Metered.Kind.external
    | "CONSTRUCTOR" => pure Metered.Kind.constructor
    | "L1_HANDLER" => pure Metered.Kind.l1Handler
    | _ => throw "unsupported entry kind"
  let ports ← (← q.getObjValAs? (List String) "builtins").mapM Metered.parsePort
  return ⟨kind,← decimal (← q.getObjValAs? String "selector"),← q.getObjValAs? Nat "offset",ports⟩

structure Program where
  table : List (Metered.Entry × MeteredABI.Signature)
  cls : Metered.Class
  hints : Array (Nat × Json)

private def program (j : Json) : Check Program := do
  let code ← (← j.getObjValAs? (Array String) "words").mapM decimal
  unless code.size > 0 && code.size ≤ 65536 do throw "invalid image size"
  let hints ← j.getObjValAs? (Array (Nat × Json)) "hints"
  let table ← (← j.getObjValAs? (List Json) "dispatch").mapM fun row => do
    pure (← entry row, ← row.getObjValAs? MeteredABI.Signature "signature")
  unless MeteredABI.validate table do throw "duplicate selector or unsupported wrapper signature"
  let entries := table.map Prod.fst
  let mut sites := #[]
  for (pc,h) in hints do
    unless pc < code.size do throw "hint outside image"
    if (← h.getObjValAs? String "kind") == "SystemCall" then
      let base ← h.getObjVal? "base"
      let reg ← base.getObjValAs? String "register"
      unless reg == "FP" || reg == "AP" do throw "bad syscall register"
      let delta ← decimal (← h.getObjValAs? String "add")
      sites := sites.push (⟨pc,reg == "FP",← base.getObjValAs? Int "offset",delta⟩ : Metered.Site)
  return ⟨table,⟨code.map Felt.ofNat,entries,sites.toList⟩,hints⟩

/-- Read every entry from the typed dispatch. Neither caller data nor a
candidate execution enters the price proof. Damage each arm separately. -/
def initialGas (j : Json) : Check Json := do
  let p ← program j
  let rows ← j.getObjValAs? (List Json) "dispatch"
  let quotes ← rows.mapM fun row => do
    pure (← entry row, ← row.getObjValAs? MeteredSierra.Quote "quote")
  unless MeteredSierra.approves p.cls quotes do throw "unsupported withdrawal, exit or Sierra charge"
  if MeteredSierra.approves p.cls quotes.tail then throw "accepted missing withdrawal row"
  -- Preserve the comparison but change the shared panic word.
  let badWord := Felt.ofNat MeteredExit.errorWord
  let corrupted := {p.cls with code := p.cls.code.map fun w =>
    if w == badWord then 0 else w}
  let mut results := #[]
  for e in p.cls.entries, row in rows do
    let some g := MeteredGuard.recognize p.cls e
      | throw s!"unsupported initial gas instructions at {e.offset}"
    let cost ← row.getObjValAs? MeteredSierra.Quote "quote"
    let stmt ← row.getObjValAs? Nat "withdrawal"
    unless MeteredSierra.matchesGate cost g do throw s!"Sierra charge mismatch at {stmt}"
    if MeteredSierra.matchesGate {cost with base := cost.base+1} g then
      throw s!"changed Sierra charge passed at {stmt}"
    unless MeteredGuard.recognize corrupted e == some g do throw "change reached the comparison"
    if MeteredExit.validates corrupted e g then throw "changed gas panic data passed"
    for i in [g.pc+1,g.pc+2,g.pc+(if g.fromTable then 8 else 7)] do
      unless i < p.cls.code.size do throw "gas instruction outside class"
      let altered := {p.cls with code := p.cls.code.set! i (Felt.ofNat 0)}
      if (MeteredGuard.recognize altered e).isSome then
        throw s!"changed gas instruction at {i} passed"
    results := results.push (Json.mkObj [("offset",toJson e.offset),
      ("selector",toJson (toString e.selector)),("cost",toJson g.cost),
      ("statement",toJson stmt),("constant",toJson cost.base),("tokens",toJson cost.counts),
      ("branch_pc",toJson g.pc),("flag_slot",toJson g.slot),("uses_prices",toJson g.fromTable)])
  return .arr results

/-- Read the actual op1 address, including aliased cost pointers. -/
private def costLoads (m : Store) (rs : List Registers) : List Nat :=
  rs.filterMap fun r => do
    let i ← (Execution.Base.fetch m r).toOption
    let a ← (Execution.Base.op0Address r i).toOption
    let b ← (Execution.Base.op1Address r i a (m.read a)).toOption
    guard (b.segment == 6)
    return b.offset

/-- Corrupt an actually dereferenced slot. Replay CPU edges against the
mutant store without relying on an input hash or the table equality test. -/
private def priceControls (statement : Trace.Statement) (w : Metered.Witness)
    (m : Store) (loads : List Nat) : Check Unit := do
  unless loads.any (· != 0) do throw "did not load a non-Pedersen price"
  let bad ← put m ⟨6,7⟩ (val 0)
  if Metered.within .cairoTesting222 6 bad then throw "accepted unallocated eighth price"
  for i in loads.eraseDups do
    unless (← scalar m ⟨6,i⟩) > 0 do throw "loaded price was zero"
    let modified := m.bindings.map fun (a,v) =>
      (a, if a == ⟨6,i⟩ then val 0 else v)
    let changed ← (Store.empty.writeMany modified).mapError fun err => reprStr err
    if Trace.checkSteps statement changed statement.initial w.fixture.successors.toList then
      throw s!"CPU still accepted zero price at slot {i}"

/-- Propose output cells only for the builtin row that this instruction
reads. The immutable proof independently validates all completed rows. -/
private def supply (m : Store) (e : Metered.Entry) (r : Registers) : Check Store := do
  let .ok i := Execution.Base.fetch m r | return m
  let .ok a := Execution.Base.op0Address r i | return m
  let .ok b := Execution.Base.op1Address r i a (m.read a) | return m
  if (m.read b).isSome then return m
  let some port := e.ports.find? (fun p => b.segment == p.seg) | return m
  unless [.pedersen,.bitwise,.ecOp,.poseidon].contains port do return m
  let spec := port.binding 65536 0
  let row := b.offset / spec.contract.width
  let mut next := m
  for col in List.finRange spec.contract.width do
    next ← (spec.applyDeduction next row col).mapError fun err => reprStr err
  return next

/-- Export the same immutable store and registers used by the checked frame.
Felt words are decimal strings. Pointers have two integral coordinates. -/
private def snapshot (trace : Trace.Fixture) (before after : CallJournal.World) : Json :=
  let addr := fun (a : Address) => toJson (a.segment,a.offset)
  let reg := fun (r : Registers) => Json.arr #[addr r.pc, toJson r.ap, toJson r.fp]
  let binding := fun (b : Trace.Binding) =>
    Json.arr #[addr b.address, match b.value with
      | .felt x => toJson (toString x.val)
      | .relocatable a => addr a]
  let state := fun (w : CallJournal.World) =>
    Json.mkObj [("cells",toJson (w.cells.map fun (k,v) => (toString k,toString v))),
                ("events",toJson (w.events.map fun (ks,vs) => (ks.map toString,vs.map toString)))]
  Json.mkObj [("registers",.arr (#[reg trace.initial] ++ trace.successors.map reg)),
              ("memory",.arr (trace.memory.map binding)),
              ("public_input",.arr (trace.publicInput.map binding)),
              ("public_output",.arr (trace.publicOutput.map binding)),
              ("before",state before),("after",state after)]

private def call (p : Program) (prior : CallJournal.World) (q : Json)
    (peer : Option Peer := none) (emptyDeployments : Bool := false) :
    Check (CallJournal.World × CallABI.Outcome × Nat × Json × Option CallJournal.World ×
      Metered.Evidence) := do
  let budget ← q.getObjValAs? Nat "gas"
  let e ← entry q
  let args ← (← q.getObjValAs? (Array String) "calldata").mapM decimal
  let caller ← q.getObjValAs? Nat "caller"
  let address ← q.getObjValAs? Nat "address"
  let limit ← match q.getObjVal? "step_limit" with
    | .ok value => value.getNat?
    | .error _ => pure 4096
  unless limit > 0 && limit ≤ 65536 do throw "unsupported trace step limit"
  if (q.getObjVal? "empty_deployments").isOk then throw "select deployments once for the whole plan"
  let context : Context := ⟨caller,address,e.selector,emptyDeployments⟩
  let request : Metered.Request := ⟨.cairoTesting222,p.cls,e.kind,context,
    args.map Felt.ofNat,budget,world prior,limit⟩
  match Metered.admitCall request with
  | .unsupported => throw "unsupported class dispatch, arguments or gas"
  | .belowPrecharge => throw "budget below wrapper precharge, no CASM call"
  | .enter selected _ => unless decide (selected = e) do throw "entry metadata differs from image"
  let image := Metered.image p.cls
  let input := Metered.inputs request e
  let m ← load Store.empty (block 0 0 (image.map Value.felt) ++ input)
  let initial := Metered.initial e
  let mut s : Host := {mem := m, storage := prior.cells, context := context, peer := peer}
  let mut r := initial
  let mut rows := #[]
  for _ in [:request.stepLimit] do
    if r.pc.segment != 0 then break
    for (pc,h) in p.hints do
      if pc == r.pc.offset then s ← hint s r h
    let proposed ← supply s.mem e r
    let n ← (Execution.Deduction.step .base ⟨r,proposed⟩).mapError fun e => s!"pc {r.pc.offset}: {repr e}"
    r := n.regs
    s := {s with mem := n.memory}
    rows := rows.push r
  if r.pc.segment == 0 && rows.size == request.stepLimit then
    throw s!"trace step limit {request.stepLimit} reached before return"
  unless r.pc == ⟨5,0⟩ && r.fp == 0 && r.ap ≥ 2*e.ports.length + 11 && r.ap < 65536 do
    throw "return frame"
  let first := r.ap - 5 - e.ports.length
  let base := r.ap - 6
  let used ← e.ports.zipIdx.mapM fun (port,i) => do
    let stop ← pointer s.mem ⟨1,first+i⟩
    unless stop.segment == port.seg do throw s!"invalid {port.name.val} stop"
    return stop.offset
  let rc ← pointer s.mem ⟨1,first+e.ports.idxOf .rc⟩
  let left ← scalar s.mem ⟨1,base+1⟩
  let tag ← scalar s.mem ⟨1,base+3⟩
  unless tag ≤ 1 && left ≤ budget && rc.segment == 2 && rc.offset < 65536 &&
    (← pointer s.mem ⟨1,base+2⟩) == ⟨3,s.cursor⟩ do throw "return cells"
  let start ← pointer s.mem ⟨1,base+4⟩
  let stop ← pointer s.mem ⟨1,base+5⟩
  let some outcome := payload s.mem tag start stop | throw "bad result payload"
  let data := outcome.words.map toString
  let cells := s.mem.bindings.toArray.map fun (a,v) => (⟨a,v⟩ : Trace.Binding)
  let raw : Trace.Fixture := ⟨⟨"starknet",by decide⟩,(e.ports.map Metered.Port.name).toArray,.base,
    ⟨0,0⟩,image,initial,rows,cells,input,#[],.executed⟩
  let ops ← journal s.mem context s.cursor
  let invoked := ops.filter fun op => match op with | .invoke .. => true | _ => false
  unless decide (invoked = (s.child.map (·.2.1)).toList) do throw "child and immutable journal disagree"
  let some after := CallJournal.close prior ops outcome | throw "inconsistent read"
  let frame : Frame := ⟨context,prior,after,ops,s.cursor,left⟩
  unless after.cells == (if tag == 0 then s.storage else prior.cells) do throw "wrong storage"
  let observed := receipt frame outcome rows.size used
  let output := Metered.outputs e observed ⟨raw,start,stop⟩
  let witness : Metered.Witness := ⟨{raw with publicOutput := output},start,stop⟩
  let evidence : Metered.Evidence := ⟨request,e,observed,witness⟩
  if let some (child,_,proof) := s.child then
    let published := Metered.settle proof.request.before (world child) observed.outcome
    unless Metered.pair evidence proof published do throw "linked frame or settlement rejected"
    if Metered.pair evidence {proof with result := {proof.result with remaining := proof.result.remaining+1}}
        published then throw "forged child gas passed"
  else
    unless (observed.ops.filter Metered.Op.edge).isEmpty do throw "missing child witness"
  unless MeteredABI.accepts p.table request e observed witness do throw "typed metered frame rejected"
  if (q.getObjVal? "check_gas_branch").toOption == some (.bool true) then
    let some g := MeteredGuard.recognize p.cls e | throw "missing initial gas proof"
    let flag ← scalar s.mem ⟨1,g.slot⟩
    let delta ← scalar s.mem ⟨2,0⟩
    let low := decide (request.gas < g.cost)
    unless (flag == 0) == low &&
        delta + g.cost == request.gas + (if low then 2^128 else 0) &&
        rows.any (fun t => t.pc == ⟨0,g.target request.gas⟩) do
      throw "first gas decision differs from the immutable execution"
  if (q.getObjVal? "require_minimal_proof").toOption == some (.bool true) then
    unless MeteredABI.minimalTarget request e do throw "minimal theorem target differs"
    unless request.valid e && request.args.size < 2^64 do throw "minimal request outside theorem"
    unless MeteredResult.possible request request.stepLimit observed &&
        MeteredResult.possible request observed.steps observed do
      throw "receipt outside the proved metered specification"
    if MeteredResult.possible request (observed.steps-1) observed ||
        MeteredResult.possible request request.stepLimit {observed with remaining := left+1} ||
        MeteredResult.possible {request with budget := 9999} request.stepLimit observed then
      throw "incorrect step limit, gas or precharge accepted"
    let proved := MeteredABI.expected request
    let canonical := MeteredABI.constructed request
    unless MeteredABI.accepts p.table request e proved canonical &&
        Metered.check request e proved canonical && decide (observed = proved) do
      throw "minimal execution differs from the proved witness"
    let changed := {request with cls := {p.cls with code := p.cls.code.set! 0 (Felt.ofNat 0)}}
    if MeteredABI.minimalTarget changed e ||
        MeteredABI.minimalTarget {request with ctx := {context with emptyDeployments := true}} e ||
        MeteredABI.minimalTarget request {e with offset := e.offset+1} ||
        MeteredABI.minimalTarget {request with cls := {p.cls with entries := [e,e]}} e then
      throw "minimal theorem accepted altered code or dispatch"
  if (q.getObjVal? "controls").toOption == some (.bool true) then
    let verify := Metered.frame request e
    if Metered.frame {request with stepLimit := observed.steps-1} e observed witness then
      throw "trace exceeding its public step limit passed"
    let bad := {witness with fixture := {witness.fixture with successors := rows.pop}}
    if verify observed bad then throw "truncated trace passed"
    if verify {observed with outcome := {observed.outcome with panic := !outcome.panic}} witness then
      throw "changed panic tag passed"
    if verify {observed with remaining := left+1} witness then throw "changed gas passed"
    if verify observed {witness with hi := ⟨stop.segment,stop.offset+1⟩} then throw "changed span passed"
    if Metered.frame {request with ctx := {request.ctx with selector := e.selector+1}} e observed witness then
      throw "changed selector passed"
    if verify {observed with after := {observed.after with events := ([],[])::observed.after.events}} witness then
      throw "changed committed events passed"
    if !ops.isEmpty && verify {observed with ops := observed.ops.drop 1} witness then
      throw "dropped effect passed"
    if ops.any (fun x => match x with | .contractMiss .. | .invoke .. => true | _ => false) then
      if Metered.frame {request with ctx := {context with emptyDeployments := !emptyDeployments}}
          e observed witness then throw "changed deployment assumption passed"
    let altered := observed.ops.map fun x => match x with
      | .eventFailure g ks ds => Metered.Op.eventFailure g ks (0::ds)
      | .contractMiss g a sel args => Metered.Op.contractMiss g (a+1) sel args
      | .emit g ks ds => Metered.Op.emit g ks (0::ds)
      | _ => x
    if decide (altered ≠ observed.ops) then
      let some wrong := Metered.close request.before altered observed.outcome | throw "effect control"
      if verify {observed with ops := altered,after := wrong} witness then throw "changed effect data passed"
    if outcome.panic then
      let some pending := Metered.replay request.before observed.ops | throw "missing provisional state"
      if decide (pending ≠ observed.after) && verify {observed with after := pending} witness then
        throw "failed frame committed"
    if ops.any (fun x => match x with | .info .. => true | _ => false) then
      if Metered.frame {request with ctx := {request.ctx with caller := caller+1}} e observed witness then
        throw "changed caller passed"
  let app ← monitor q args frame outcome
  let loads := costLoads s.mem (initial :: rows.toList).dropLast
  if (q.getObjVal? "prices").toOption == some (.bool true) then
    priceControls (Metered.statement request e observed witness) witness s.mem loads
  let extra := if (q.getObjVal? "prices").toOption == some (.bool true) then
    [("cost_loads",toJson loads)] else []
  let audit := if (q.getObjVal? "include_trace").toOption == some (.bool true) then
    [("trace", snapshot witness.fixture prior after)] else []
  let mode := if emptyDeployments then
    [("empty_deployments",toJson true),("committed",toJson (!outcome.panic))] else []
  return (after,outcome,left,Json.mkObj (app ++ extra ++ audit ++ mode ++ [("status",toJson (if tag == 0 then "success" else "panic")),
    ("values",toJson data),("gas_counter",toJson left),("effects",toJson s.effects),
    ("steps",toJson rows.size),("range_check",toJson rc.offset)]),s.child.map Prod.fst,evidence)

private def paired (j peer : Json) : Check Json := do
  let root ← j.getObjValAs? Nat "address"
  let asset ← peer.getObjValAs? Nat "address"
  unless root != asset && root < 2^251 && asset < 2^251 do throw "invalid peer"
  let template ← peer.getObjVal? "external"
  let selector ← decimal (← template.getObjValAs? String "selector")
  let vault ← program j
  let token ← program peer
  let mut caller : CallJournal.World := ⟨[],[]⟩
  let mut callee : CallJournal.World := ⟨[],[]⟩
  let mut rows := #[]
  for q in (← j.getObjValAs? (Array Json) "calls") do
    let dest ← q.getObjValAs? Nat "address"
    if dest == asset then
      let (next,_,_,row,_,_) ← call token callee q
      callee := next
      rows := rows.push row
    else
      unless dest == root do throw "unbound top level address"
      let prior := callee
      let invoke := fun (gas : Nat) (args : List Nat) => do
        let request := (((template.setObjVal! "caller" (toJson root)).setObjVal! "address" (toJson asset)).setObjVal!
          "calldata" (toJson (args.map toString))).setObjVal! "gas" (toJson gas)
        let (next,o,left,row,_,proof) ← call token prior request
        return (next,o,left,row,proof)
      let (next,o,_,row,child,_) ← call vault caller q (some ⟨asset,selector,invoke⟩)
      caller := next
      callee := CallJournal.settle prior (child.getD prior) o
      rows := rows.push row
  unless rows.size > 0 do throw "empty paired history"
  return .arr rows

def run (j : Json) : Check Json := do
  let emptyDeployments ← match j.getObjVal? "empty_deployments" with
    | .ok value => value.getBool?
    | .error _ => pure false
  if emptyDeployments && (j.getObjVal? "registry").isOk then throw "registry in empty deployment map"
  if let .ok peer := j.getObjVal? "peer" then
    if emptyDeployments || (peer.getObjVal? "empty_deployments").isOk then
      throw "paired plans require a live peer"
    return ← paired j peer
  let p ← program j
  let calls ← j.getObjValAs? (Array Json) "calls"
  let some first := calls[0]? | throw "empty plan"
  let owner ← first.getObjValAs? Nat "address"
  let mut state : CallJournal.World := ⟨[],[]⟩
  let mut actions := #[]
  let mut results := #[]
  for q in calls do
    let (next,_,_,row,_,evidence) ← (call p state q none emptyDeployments).mapError fun e =>
      s!"call {results.size} {e}"
    unless owner == evidence.request.ctx.address do throw "single-owner history changed address"
    actions := actions.push (MeteredHistory.fromEvidence evidence)
    state := next
    results := results.push row
  let replay := MeteredHistory.run p.cls p.table owner ⟨[],[]⟩
  unless decide (replay actions.toList = some (world state)) do
    throw "typed history did not reproduce final storage and publications"
  if (j.getObjVal? "reject_missing_first").toOption == some (.bool true) then
    unless (replay (actions.toList.drop 1)).isNone do
      throw "counter readback passed without its constructor"
  return .arr results

end ClassRun

def main (args : List String) : IO Unit := do
  let (run,files) := match args with
    | "--initial-gas" :: rest => (ClassRun.initialGas,rest)
    | _ => (ClassRun.run,args)
  if files.isEmpty then throw (IO.userError "expected a metered call plan")
  for file in files do
    let input ← IO.FS.readFile file
    let results ← IO.ofExcept ((Json.parse input >>= run).mapError fun e => s!"{file}: {e}")
    IO.println results.compress
