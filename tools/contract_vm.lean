import CairoVM.Execution.Deduction
import CairoVM.Trace.Soundness
import CairoVM.Builtins.RangeCheck
import Lean.Data.Json
import HairyCairoSpec.Host.Spending

/-! Differential execution for original metered classes. Only this tool imports
the independent VM. Hints propose cells. Check the completed immutable trace,
including code and range-check stop pointer, a second time before reporting.
This process supplies concrete observations, never a contract-class grant. -/

open CairoVM Lean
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

private def arg (m : Store) (r : Registers) (j : Json) : Check Nat := do
  if let .ok n := j.getObjValAs? String "Immediate" then return ← decimal n
  scalar m (← stack r (← j.getObjVal? "Deref"))

private def ascii (s : String) : Nat := s.toList.foldl (fun n c => n*256 + c.toNat) 0

structure Context where
  caller : Nat
  address : Nat
  selector : Nat

private def contextCells (ctx : Context) (seg : Int) : Array Trace.Binding :=
  block seg 2 #[val ctx.caller,val ctx.address,val ctx.selector]

/-- One edge to a distinct account. Only the driver constructs this function.
It calls the same checked interpreter with a fresh store, the caller's address,
the requested calldata and the actual residual budget. -/
structure Peer where
  address : Nat
  selector : Nat
  invoke : Nat → List Nat → Check (CallJournal.World × CallABI.Outcome × Nat × Json)

structure Host where
  peer : Option Peer := none
  child : Option (CallJournal.World × CallJournal.Op) := none
  context : Context
  mem : Store
  storage : Cells
  cursor : Nat := 0
  fresh : Int := 32
  effects : Array Json := #[]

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
  if tag == ascii "CallContract" then
    let some peer := s.peer | throw "unbound or recursive child"
    let address ← atCell 2
    let selector ← atCell 3
    unless gas ≥ 61000 && s.child.isNone && address == peer.address &&
        address != s.context.address && selector == peer.selector do throw "call outside peer profile"
    let args ← span s.mem 3 (s.cursor+4)
    -- The child is precharged 10,000 by its own wrapper. Charge it only once.
    let (world,outcome,left,report) ← peer.invoke (gas-51000) args
    let data := outcome.words ++ (if outcome.panic then [ascii "ENTRYPOINT_FAILED"] else [])
    let failed := CallABI.tag outcome.panic
    let reply := block 3 (s.cursor+6) #[val left,val failed,ptr s.fresh 0,ptr s.fresh data.length]
    let m ← load s.mem (reply ++ block s.fresh 0 (data.toArray.map val))
    let op := CallJournal.Op.invoke gas address selector args left failed data
    let effect := Json.arr #[.str "CallContract",.str (toString gas),.str (toString address),
      .str (toString selector),toJson (args.map toString),.str (toString left),.str (toString failed),
      toJson (data.map toString),report]
    return {s with mem := m, fresh := s.fresh+1, cursor := s.cursor+10,
                   child := some (world,op), effects := s.effects.push effect}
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
    unless (← atCell 2) == 0 && gas ≥ 5000 do throw "storage domain or syscall gas"
    let key ← atCell 3
    unless key < 2^251 do throw "invalid storage address"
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
    unless gas ≥ 1000 do throw "event gas"
    let ks ← span s.mem 3 (s.cursor+2)
    let data ← span s.mem 3 (s.cursor+4)
    row := #[toJson "EmitEvent",toJson (toString gas),toJson (ks.map toString),toJson (data.map toString)]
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
    if kind == ascii "CallContract" then
      let target ← get 2
      let selector ← get 3
      let args ← span m 3 (cursor+4)
      let left ← get 6
      let tag ← get 7
      let words ← span m 3 (cursor+8)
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
      unless gas ≥ 1000 && (← get 6) == gas-1000 && (← get 7) == 0 do throw "event response"
      let keys ← span m 3 (cursor+2)
      let data ← span m 3 (cursor+4)
      ops := CallJournal.Op.emit gas keys data :: ops
      cursor := cursor + 8
    else
      let key ← get 3
      unless gas ≥ 5000 && (← get 2) == 0 && key < 2^251 do throw "storage request"
      if kind == ascii "StorageRead" then
        unless (← get 4) == gas-5000 && (← get 5) == 0 do throw "read response"
        ops := CallJournal.Op.read gas key (← get 6) :: ops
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

def effects (a : Frame) (base : Nat) (o : CallABI.Outcome) (m : Store) : Bool :=
  decide (a.remaining < feltModulus) &&
  m.read ⟨1,base+1⟩ == some (val a.remaining) &&
  m.read ⟨1,base+2⟩ == some (ptr 3 a.stop) &&
  decide ((journal m a.context a.stop).toOption = some a.ops) &&
  decide (CallJournal.close a.before a.ops o = some a.after)

/-- Pin the tag, both pointers and every returned cell in the very store
which satisfies the Cairo VM Lean CPU and builtin checks. -/
def boundary (a : Frame) (base : Nat) (lo hi : Address) (k : Nat) (o : CallABI.Outcome)
    (m : Store) : Bool :=
  effects a base o m && decide (k < feltModulus) &&
  m.read ⟨1,base+3⟩ == some (val k) &&
  m.read ⟨1,base+4⟩ == some (.relocatable lo) &&
  m.read ⟨1,base+5⟩ == some (.relocatable hi) &&
  decide (payload m k lo hi = some o)

/-- The caller cannot pick a different part of the execution stack as the result. -/
def check (c : Trace.Statement) (f : Trace.Fixture) (a : Frame) (base : Nat) (lo hi : Address)
    (k : Nat) (o : CallABI.Outcome) : Bool :=
  decide (c.final.ap = base + 6) && Trace.checkWith (boundary a base lo hi k o) c f

/-- No honesty assumption on the hint outputs. The semantic host and the
choice of public statement still require separate justification. -/
theorem accepted {c : Trace.Statement} {f : Trace.Fixture} {lo hi : Address}
    {a : Frame} {base k : Nat} {o : CallABI.Outcome}
    (ok : check c f a base lo hi k o = true) :
    c.final.ap = base + 6 ∧ ∃ m, Trace.Accepted c f m ∧
      m.read ⟨1,base+1⟩ = some (val a.remaining) ∧
      m.read ⟨1,base+2⟩ = some (ptr 3 a.stop) ∧
      (journal m a.context a.stop).toOption = some a.ops ∧
      CallJournal.close a.before a.ops o = some a.after ∧
      m.read ⟨1,base+3⟩ = some (val (CallABI.tag o.panic)) ∧
      m.read ⟨1,base+4⟩ = some (.relocatable lo) ∧
      m.read ⟨1,base+5⟩ = some (.relocatable hi) ∧
      lo.segment = hi.segment ∧ lo.offset + o.words.length = hi.offset ∧
      CallABI.Contents (view m lo.segment) lo.offset o.words := by
  obtain ⟨pos,runOk⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true pos,?_⟩
  obtain ⟨m,run,h⟩ := Trace.checkWith_sound runOk
  simp only [boundary,effects,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨host,_⟩,tag⟩,first⟩,last⟩,contents⟩ := h
  obtain ⟨⟨⟨⟨_,gas⟩,sys⟩,record⟩,commit⟩ := host
  obtain ⟨same,size,_,kind,cells⟩ := CallABI.decode_iff.mp contents
  subst k
  exact ⟨m,run,gas,sys,record,commit,tag,first,last,same,size,cells⟩

/-- A second decision, independent of successful compilation or trace checking.
The caller supplies the layout and the transfer amount for this trace. -/
def spend (l : Spending.Layout) (a : Frame) (amount : Nat) (o : CallABI.Outcome) : Bool :=
  Spending.check l a.before a.after a.context.caller amount o

/-- Any accepted witness that passes the spending monitor for a denied call
contains the panic tag in its checked store and rolls back every effect. -/
theorem denied {c : Trace.Statement} {f : Trace.Fixture} {lo hi : Address}
    {a : Frame} {base k : Nat} {o : CallABI.Outcome} {l : Spending.Layout} {n : Nat}
    (ok : check c f a base lo hi k o = true) (law : spend l a n o = true)
    (bad : a.context.caller ≠ CallJournal.get a.before l.spender ∨ CallJournal.get a.before l.grant < n) :
    a.after = a.before ∧ o.panic = true ∧ ∃ m, Trace.Accepted c f m ∧
      m.read ⟨1,base+3⟩ = some (val 1) ∧
      (journal m a.context a.stop).toOption = some a.ops := by
  obtain ⟨_,m,run,_,_,record,_,tag,_⟩ := accepted ok
  obtain ⟨panic,rolled⟩ := Spending.denied law bad
  rw [panic] at tag
  exact ⟨rolled,panic,m,run,tag,record⟩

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

private def call (code : Array Felt) (hints : Array (Nat × Json)) (prior : CallJournal.World)
    (q : Json) (peer : Option Peer := none) :
    Check (CallJournal.World × CallABI.Outcome × Nat × Json × Option CallJournal.World) := do
  let budget ← q.getObjValAs? Nat "gas"
  let entry ← q.getObjValAs? Nat "offset"
  let args ← (← q.getObjValAs? (Array String) "calldata").mapM decimal
  unless budget ≥ 10000 && budget ≤ 2^63 && entry < code.size do throw "bad call"
  let names ← q.getObjValAs? (Array String) "builtins"
  unless names.size ≤ 10 && names.contains "range_check" && decide names.toList.Nodup do
    throw "missing or repeated range check"
  -- The compiler may fetch the builtin costs by calling the runner's appended ret.
  -- An unused builtin may only pass its original pointer straight through.
  let rcIndex := names.idxOf "range_check"
  let pointers := names.mapIdx fun i name =>
    if name == "range_check" then ptr 2 0 else ptr (Int.ofNat (8+i)) (if name == "segment_arena" then 3 else 0)
  let input := block 1 0 (pointers ++ #[val (budget-10000),ptr 3 0,ptr 4 0,ptr 4 args.size,
    ptr 1 0,ptr 5 0]) ++ block 4 0 (args.map val) ++ block 0 (code.size+1) #[ptr 6 0] ++
    block 6 0 (#[4050,583,4085,491,230,604,3334].map val)
  let image := code.push (Felt.ofNat 0x208b7fff7fff7ffe)
  let m ← load Store.empty (block 0 0 (image.map Value.felt) ++ input)
  let initial : Registers := ⟨⟨0,entry⟩,names.size+6,names.size+6⟩
  let caller ← q.getObjValAs? Nat "caller"
  let address ← q.getObjValAs? Nat "address"
  let selector ← decimal (← q.getObjValAs? String "selector")
  unless address < 2^251 && caller < 2^251 && selector < 2^250 do throw "context outside profile"
  let context := Context.mk caller address selector
  let mut s : Host := {mem := m, storage := prior.cells, context := context, peer := peer}
  let mut r := initial
  let mut rows := #[]
  for _ in [:4096] do
    if r.pc.segment != 0 then break
    for (pc,h) in hints do
      if pc == r.pc.offset then s ← hint s r h
    let n ← (Execution.Deduction.step .base ⟨r,s.mem⟩).mapError fun e => s!"pc {r.pc.offset}: {repr e}"
    r := n.regs
    s := {s with mem := n.memory}
    rows := rows.push r
  unless r.pc == ⟨5,0⟩ && r.fp == 0 && r.ap ≥ 2*names.size + 11 && r.ap < 65536 do throw "return frame"
  let first := r.ap - 5 - names.size
  let base := r.ap - 6
  for i in [:names.size] do
    if i != rcIndex then
      unless (← read s.mem ⟨1,first+i⟩) == (pointers[i]?).getD (val 0) do throw "other builtin used"
  unless s.mem.bindings.all (fun b => b.1.segment < 8 || b.1.segment ≥ 32) do
    throw "unsupported builtin memory"
  let rc ← pointer s.mem ⟨1,first+rcIndex⟩
  let left ← scalar s.mem ⟨1,base+1⟩
  let tag ← scalar s.mem ⟨1,base+3⟩
  unless tag ≤ 1 && left ≤ budget && rc.segment == 2 && rc.offset < 65536 &&
    (← pointer s.mem ⟨1,base+2⟩) == ⟨3,s.cursor⟩ do throw "return cells"
  let start ← pointer s.mem ⟨1,base+4⟩
  let stop ← pointer s.mem ⟨1,base+5⟩
  let some outcome := payload s.mem tag start stop | throw "bad result payload"
  let data := outcome.words.map toString
  let result ← (Array.range (names.size+5)).mapM fun i => read s.mem ⟨1,first+i⟩
  let words := outcome.words.toArray
  let output := block 1 first result ++ block start.segment start.offset (words.map val)
  let rule := Builtin.RangeCheck.binding .standard ⟨2,rc.offset,rc.offset,some ⟨1,first+rcIndex⟩⟩
  let statement : Trace.Statement := ⟨⟨0,0⟩,image,input,output,initial,r,⟨"starknet",by decide⟩,
    [(⟨"range_check",by decide⟩,rule)]⟩
  let cells := s.mem.bindings.toArray.map fun (a,v) => (⟨a,v⟩ : Trace.Binding)
  let witness : Trace.Fixture := ⟨statement.layout,#[⟨"range_check",by decide⟩],.base,
    statement.programBase,image,initial,rows,cells,input,output,.executed⟩
  let ops ← journal s.mem context s.cursor
  let invoked := ops.filter fun op => match op with | .invoke .. => true | _ => false
  unless decide (invoked = (s.child.map Prod.snd).toList) do throw "child and immutable journal disagree"
  let some after := CallJournal.close prior ops outcome | throw "inconsistent read"
  let frame : Frame := ⟨context,prior,after,ops,s.cursor,left⟩
  unless after.cells == (if tag == 0 then s.storage else prior.cells) do throw "wrong storage"
  unless check statement witness frame base start stop tag outcome do
    throw "Cairo VM Lean rejected trace, range check or payload"
  if (q.getObjVal? "controls").toOption == some (.bool true) then
    let bad := {witness with successors := rows.pop}
    if Trace.check statement bad then throw "truncated trace passed"
    let wrong := {outcome with panic := !outcome.panic}
    if boundary frame base start stop tag wrong s.mem then throw "changed panic tag passed"
    if !ops.isEmpty && effects {frame with ops := ops.drop 1} base outcome s.mem then
      throw "dropped effect passed"
    if ops.any (fun op => match op with | .info .. => true | _ => false) then
      let changed := {context with caller := caller + 1}
      if effects {frame with context := changed} base outcome s.mem then throw "changed caller passed"
    if effects {frame with remaining := left+1} base outcome s.mem then throw "changed gas passed"
  let app ← monitor q args frame outcome
  return (after,outcome,left,Json.mkObj (app ++ [("status",toJson (if tag == 0 then "success" else "panic")),
    ("values",toJson data),("gas_counter",toJson left),("effects",toJson s.effects),
    ("steps",toJson rows.size),("range_check",toJson rc.offset)]),s.child.map Prod.fst)

private def paired (j peer : Json) : Check Json := do
  let root ← j.getObjValAs? Nat "address"
  let asset ← peer.getObjValAs? Nat "address"
  unless root != asset && root < 2^251 && asset < 2^251 do throw "invalid peer"
  let template ← peer.getObjVal? "external"
  let selector ← decimal (← template.getObjValAs? String "selector")
  let program := fun (image : Json) => do
    let words ← ((← image.getObjValAs? (Array String) "words").mapM decimal)
    unless words.size > 0 && words.size ≤ 65536 do throw "invalid paired image"
    return (words.map Felt.ofNat, ← image.getObjValAs? (Array (Nat × Json)) "hints")
  let (code,hints) ← program j
  let (token,tokenHints) ← program peer
  let mut caller : CallJournal.World := ⟨[],[]⟩
  let mut callee : CallJournal.World := ⟨[],[]⟩
  let mut rows := #[]
  for q in (← j.getObjValAs? (Array Json) "calls") do
    let dest ← q.getObjValAs? Nat "address"
    if dest == asset then
      let (next,_,_,row,_) ← call token tokenHints callee q
      callee := next
      rows := rows.push row
    else
      unless dest == root do throw "unbound top level address"
      let prior := callee
      let invoke := fun (gas : Nat) (args : List Nat) => do
        let request := (((template.setObjVal! "caller" (toJson root)).setObjVal! "address" (toJson asset)).setObjVal!
          "calldata" (toJson (args.map toString))).setObjVal! "gas" (toJson gas)
        let (next,o,left,row,_) ← call token tokenHints prior request
        return (next,o,left,row)
      let (next,o,_,row,child) ← call code hints caller q (some ⟨asset,selector,invoke⟩)
      caller := next
      callee := CallJournal.settle prior (child.getD prior) o
      rows := rows.push row
  unless rows.size > 0 do throw "empty paired history"
  return .arr rows

def run (j : Json) : Check Json := do
  if let .ok peer := j.getObjVal? "peer" then return ← paired j peer
  let code ← (← j.getObjValAs? (Array String) "words").mapM decimal
  let hints ← j.getObjValAs? (Array (Nat × Json)) "hints"
  let calls ← j.getObjValAs? (Array Json) "calls"
  unless calls.size > 0 && code.size ≤ 65536 do throw "empty plan or oversized program"
  let mut world : CallJournal.World := ⟨[],[]⟩
  let mut results := #[]
  for q in calls do
    let (next,_,_,row,_) ← (call (code.map Felt.ofNat) hints world q).mapError fun e =>
      s!"call {results.size} {e}"
    world := next
    results := results.push row
  return .arr results

end ClassRun

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected a metered call plan")
  for file in args do
    let input ← IO.FS.readFile file
    let results ← IO.ofExcept ((Json.parse input >>= ClassRun.run).mapError fun e => s!"{file}: {e}")
    IO.println results.compress
