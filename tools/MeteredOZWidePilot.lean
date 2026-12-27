import MeteredOZWideTape
import contract_vm

/-! Untrusted proposer. Run the ordinary deduction and hints with distinct
pilot limbs, then mark each candidate operand. No certificate uses these
constants to establish an equation or classify a branch. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredOZ.Pay (Actors pieces)
open MeteredPayment (B)
open MeteredPayment.Progress (base)
open MeteredOZ.Spend (setPair)
open MeteredOZ.Wide HairyCairoSpec.Host

namespace ClassRun
open private hint load scalar supply from contract_vm

namespace Pilot256

def size := 123456789996
def top := 456777123894

private def seed (d : Cut) (lo hi under gap : Nat) : Pair :=
  match d with
  | .under => ⟨lo,under⟩
  | .short => ⟨gap,top⟩
  | .equal => ⟨lo,top⟩
  | .borrow => ⟨gap,hi⟩
  | .spare => ⟨lo,hi⟩

def inputs (u : Branch) : Data :=
  let g := match u.gate with
    | .direct => ⟨0,0⟩
    | .unlimited => ⟨B-1,B-1⟩
    | .finite last c =>
      seed c (if last then B-1 else 6000000000001) 7222333456655 1177777 50000003
  let p := seed u.debit 3000000001273 3111666766555 1711777 50000007
  let d := match u.credit with
    | .ok => ⟨2000000027777,2222355555444⟩
    | .carry => ⟨B-2000000001,2222355555444⟩
    | .cliff => ⟨B-2000000001,B-1-top⟩
    | .overflow => ⟨2000000027777,B-217111111⟩
    | .both => ⟨B-2000000001,B-217111111⟩
  ⟨⟨size,top⟩,p,d,g⟩

private def cutTerms (p : Twins) : List Expr :=
  let lo := p.lo.minus av
  let hi := p.hi.minus ah
  [p.lo,p.hi,lo,hi,lo.plus (lit B),hi.plus (lit B),hi.minus (lit 1)]

private def terms (u : Branch) : List Expr :=
  let g := grantWords u
  let r := credit u
  let lo := r.lo.plus av
  let hi := r.hi.plus ah
  let wrap := hi.minus (lit B)
  [av,ah,r.lo,r.hi,lo,hi,lo.minus (lit B),wrap,hi.plus (lit 1),wrap.plus (lit 1),
    hi.minus (lit (B-1)),wrap.minus (lit (B-1))] ++ cutTerms (debit u) ++
    if u.gate.directCall then [] else
      [g.lo.minus (lit (B-1)),g.hi.minus (lit (B-1))] ++ cutTerms g

abbrev Marks := List (Felt × Expr)

private def mark (cs : Marks) (n : Felt) := (cs.lookup n).getD (Form.const n)

private def annotate (cs : Marks) : Value → Cell
  | .felt n => encode (mark cs n)
  | v => .fixed v

private def column (cs : Marks) (raw : List (Address × Value)) (s : Int) : Array Cell := Id.run do
  let mut xs := #[]
  for (a,v) in raw do
    if a.segment != s then continue
    let i := a.offset - base s
    if i ≥ 65536 then return #[]
    if i ≥ xs.size then xs := xs ++ Array.replicate (i+1-xs.size) (k 0)
    xs := xs.set! i (annotate cs v)
  return xs

private def packets (cs : Marks) (ops : List CallJournal.Op) : Check (List Packet) := do
  let part := fun n => MeteredOZ.Wide.Part.mk (mark cs (Felt.ofNat n))
  let mut seg := (33 : Int)
  let mut result := []
  for action in ops do
    match action with
    | .info g .. => result := .info g :: result
    | .read g key v => result := .access false g key (part v) :: result
    | .write g key v => result := .access true g key (part v) :: result
    | .emit g [topic,src,dst] [l,h] =>
      result := .log seg g topic src dst (part l) (part h) :: result
      seg := seg+2
    | _ => throw "unsupported pilot journal"
  return result.reverse

def request (p : Program) (a : Actors) (u : Branch) : Request :=
  let x := inputs u
  let s := setPair (setPair (setPair ⟨[],[]⟩ a.source x.payer.num) a.sink x.recipient.num)
    a.authority x.grant.num
  let q : Query := ⟨s,!u.gate.directCall,⟨⟨size,by decide⟩,⟨top,by decide⟩⟩,1024⟩
  q.request a p.cls

def initialStore (p : Program) :=
  load Store.empty (block 0 0 ((image p.cls).map Value.felt))

def propose (p : Program) (initialMemory : Store) (a : Actors) (u : Branch) : Check Plan := do
  let q := request p a u
  let e := u.entry
  let memory ← load initialMemory (Metered.inputs q e)
  let mut s : Host := {mem := memory, storage := q.before.cells, context := q.ctx}
  let mut r := initial e
  let mut rows := []
  for _ in [:1024] do
    if r.pc.segment != 0 then break
    for (pc,h) in p.hints do
      if pc == r.pc.offset then s ← hint s r h
    let m ← supply s.mem e r
    let n ← (Execution.Deduction.step .base ⟨r,m⟩).mapError fun err => s!"pc {r.pc.offset}: {repr err}"
    r := n.regs
    s := {s with mem := n.memory}
    rows := r :: rows
  unless r.pc == ⟨5,0⟩ && r.ap ≥ 5 do throw "pilot did not return"
  let x := inputs u
  let cs := (terms u).map fun e => (e.eval x.env,e)
  let raw := s.mem.bindings.filter (·.1.segment != 0)
  let cols := pieces.map fun i => (i,column cs raw i)
  let charges ← packets cs (← journal s.mem q.ctx s.cursor)
  let left ← scalar s.mem ⟨1,r.ap-5⟩
  return ⟨⟨rows.reverse,fun i => (cols.lookup i).getD #[],charges,left⟩,a,u⟩

end Pilot256
end ClassRun
