import HairyCairoSpec.Casm.SegmentedRun
import HairyCairoSpec.EndToEnd.Direct

/-!
# Which cells of a program hold addresses

`EndToEnd/Typed` covers one function without calls and loops. This file has a check for whole programs, with calls,
recursion, arrays, enums and constants in the code. `EndToEnd/CellsSound` proves that every run of code that
passes is a run of typed cells (`Casm.Segmented`).

A certificate has *nodes*. A node belongs to one instruction and says what some cells hold when control is
there. One instruction can have several nodes, because the same cell of an enum may hold an address in one variant and
a zero in the other. The known value of the tag tells them apart. The certificate is a proposal
(`tools/cell_kinds.py`): `Cert.ok` checks each node against its successors, so recursion needs no bound.

Addresses that point into data, for example into an array, belong to a *region*: all cells that are read through such
an address hold the same kind. Regions may overlap in flat memory. Nothing is assumed about where a prover puts them.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm

/-- What a cell holds. -/
inductive Kind where
  /-- A number. -/
  | number
  /-- An address in the code. -/
  | code
  /-- A saved frame pointer. -/
  | frame
  /-- The return address of the first frame. -/
  | halt
  /-- An address into region `r`. -/
  | region (r : Nat)
  deriving DecidableEq, Repr

/-- The segment of an address. The segments of the regions come after the code, the stack and the caller. -/
def Kind.segment : Kind → Option Nat
  | .number => none
  | .code => some 0
  | .frame => some 1
  | .halt => some 3
  | .region r => some (4 + r)

/-- A value that is known before the program runs. -/
inductive Val where
  /-- This number. -/
  | word (n : Nat)
  /-- The address of this offset in the code. -/
  | code (o : Nat)
  deriving DecidableEq, Repr

/-- What is known about a cell. -/
inductive Fact where
  /-- Nothing has used it yet. -/
  | free
  /-- Its kind, and its value if it is known. -/
  | held (k : Kind) (v : Option Val)
  deriving DecidableEq, Repr

/-- A cell of the stack, by its distance from a register. -/
inductive Key where
  /-- `[fp + x]`. -/
  | fp (x : Int)
  /-- `[ap + y]`. -/
  | ap (y : Int)
  deriving DecidableEq, Repr

/-- What is known at a node. A cell from `ap` on that is not listed is free. Nothing is known about any other
cell that is not listed. -/
structure Env where
  /-- `ap - fp`, if it is static. Then all cells are listed by their distance from `fp`. -/
  dist : Option Nat
  /-- The listed cells. -/
  cells : List (Key × Fact)
  deriving Repr

/-- The name of a cell in the list. -/
def Env.canon (e : Env) : Key → Key
  | .fp x => .fp x
  | .ap y => match e.dist with
    | some d => .fp (d + y)
    | none => .ap y

/-- The distance from `ap`, if it is static. With an unknown `ap - fp`, listed cells of `fp` are below `ap`. -/
def Env.pos (e : Env) : Key → Option Int
  | .ap y => some y
  | .fp x => e.dist.map fun d : Nat => x - (d : Int)

/-- Whether a cell is at `ap + n` or above, or may be. -/
def Env.from (e : Env) (n : Nat) (key : Key) : Bool :=
  match e.pos key with
  | some y => decide ((n : Int) ≤ y)
  | none => false

/-- What is known about a cell. -/
def Env.look (e : Env) (key : Key) : Option Fact :=
  match e.cells.lookup (e.canon key) with
  | some f => some f
  | none => if e.from 0 (e.canon key) then some .free else none

/-- The kind and the value of a cell that has a kind. -/
def Env.held (e : Env) (key : Key) : Option (Kind × Option Val) :=
  match e.look key with
  | some (.held k v) => some (k, v)
  | _ => none

/-- Record what a cell holds. -/
def Env.put (e : Env) (key : Key) (k : Kind) (v : Option Val) : Env :=
  { e with cells := (e.canon key, .held k v) :: e.cells.filter fun x => x.1 != e.canon key }

/-- The list names each cell in one way, and a free cell belongs to the present frame. -/
def Env.wf (e : Env) : Bool :=
  e.cells.all fun x => match x with
    | (.ap _, f) => e.dist.isNone && f != .free
    | (.fp x, f) => f != .free || decide (0 ≤ x)

/-- One instruction in one case. -/
structure Node where
  /-- The offset of the instruction. -/
  at_ : Nat
  /-- The function that it belongs to. -/
  owner : Nat
  /-- What is known there. -/
  env : Env
  /-- The nodes that can follow: one for an instruction that goes on, two for a branch, one for each case of a
  called function. `none` is a branch that is never taken. For a `ret` it is the case of its function. -/
  next : List (Option Nat)
  /-- The called function, for a `call`. -/
  callee : Nat := 0
  deriving Repr

/-- A result cell `[ap - y]`, with its kind and known value. -/
abbrev Cell := Nat × Kind × Option Val

/-- A function. -/
structure Fn where
  /-- Its first node. -/
  entry : Nat
  /-- `ap - fp` at every `ret`, if it is static. -/
  growth : Option Nat
  /-- What the result cells hold, for each way to return. -/
  cases : List (List Cell)
  deriving Repr

/-- The proposal for one program. -/
structure Cert where
  /-- The nodes. -/
  nodes : Array Node
  /-- The functions. -/
  fns : Array Fn
  /-- What the cells of each region hold. -/
  regions : Array Kind
  /-- The program reads at most this far below an address. -/
  low : Nat
  /-- An address or `ap` moves by at most this much in one step. -/
  step : Nat
  /-- A cell behind the code that holds an address, as the table of prices of a contract. -/
  tail : Option (Nat × Kind)
  /-- Addresses that the check cannot bound: an instruction, and a cell that holds such an address when control is there.
  A hint chooses them (`array_new`), the code reads them from memory, or the code adds an amount that is not known to be
  small to an address (`values.at(i)`). -/
  given : List (Nat × Key)
  deriving Repr

/-! ## Assertions -/

/-- What an operand or a result holds. -/
structure Found where
  /-- Its kind. -/
  kind : Kind
  /-- Its known value. -/
  val : Option Val
  /-- Whether an address is certainly small, so that a free cell may receive it. -/
  sure : Bool

/-- An operand in a register cell. -/
def key (r : Register) (off : Offset) : Key :=
  match r with
  | .ap => .ap off.val
  | .fp => .fp off.val

/-- Whether an address may be computed with and read. -/
def Kind.data : Kind → Bool
  | .code | .region _ => true
  | _ => false

/-- The second operand. -/
def Cert.source (c : Cert) (ws : List Int) (o : Nat) (e : Env) (i : Instruction) : Option Found :=
  match i.op1Addr with
  | .imm => ws[o + 1]?.map fun w => ⟨.number, some (.word (Felt.ofInt w).val), true⟩
  | .ap => (e.held (.ap i.off2.val)).map fun x => ⟨x.1, x.2, true⟩
  | .fp => (e.held (.fp i.off2.val)).map fun x => ⟨x.1, x.2, true⟩
  | .op0 =>
    match e.held (key i.op0Register i.off1) with
    | some (.region r, _) =>
      if -(c.low : Int) ≤ i.off2.val then c.regions[r]?.map fun k => ⟨k, none, k == .number⟩ else none
    | some (.code, v) =>
      if 0 ≤ i.off2.val then
        match c.tail, v with
        | none, _ => some ⟨.number, none, true⟩
        | some (t, k), some (.code p) =>
          if (p : Int) + i.off2.val = t then some ⟨k, none, k == .number⟩ else some ⟨.number, none, true⟩
        | _, _ => none
      else none
    | _ => none

/-- An address in the code, moved. -/
def Val.move : Option Val → Nat → Option Val
  | some (.code o), n => some (.code (o + n))
  | _, _ => none

/-- The result of an assertion. -/
def Cert.result (c : Cert) (ws : List Int) (o : Nat) (e : Env) (i : Instruction) : Option Found :=
  match i.res with
  | .op1 => c.source ws o e i
  | .mul =>
    match e.held (key i.op0Register i.off1), c.source ws o e i with
    | some (.number, _), some ⟨.number, _, _⟩ => some ⟨.number, none, true⟩
    | _, _ => none
  | .add =>
    match e.held (key i.op0Register i.off1), c.source ws o e i with
    | some (.number, _), some ⟨.number, _, _⟩ => some ⟨.number, none, true⟩
    | some (k, v), some ⟨.number, some (.word n), _⟩ =>
      if k.data then (if n ≤ c.step then some ⟨k, Val.move v n, true⟩ else some ⟨k, none, false⟩) else none
    | some (k, _), some ⟨.number, _, _⟩ => if k.data then some ⟨k, none, false⟩ else none
    | some (.number, _), some ⟨k, _, _⟩ => if k.data then some ⟨k, none, false⟩ else none
    | _, _ => none
  | .unconstrained => none

/-- What is known after an assertion. -/
def Cert.after (c : Cert) (ws : List Int) (o : Nat) (e : Env) (i : Instruction) : Option Env :=
  match c.result ws o e i, e.look (key i.dstRegister i.off0) with
  | some f, some (.held k v) =>
    if k = f.kind then some (e.put (key i.dstRegister i.off0) k (f.val.or v)) else none
  | some f, some .free => if f.sure then some (e.put (key i.dstRegister i.off0) f.kind f.val) else none
  | _, _ => none

/-! ## Moving to another node -/

/-- How the names of a node translate to the names of the node before it. -/
structure Shift where
  /-- The change of `ap`. -/
  up : Nat
  /-- Whether a new frame starts, at the new `ap`. -/
  fresh : Bool

/-- The same cell, in the names of the node before. -/
def Shift.back (s : Shift) : Key → Key
  | .ap y => .ap (y + s.up)
  | .fp x => if s.fresh then .ap (x + s.up) else .fp x

/-- An address into a region. -/
def Kind.isRegion : Kind → Bool
  | .region r => decide (r < 2 ^ 62)
  | _ => false

/-- A cell of the frame itself, and not an argument. -/
def Key.own : Key → Bool
  | .fp x => decide (0 ≤ x)
  | .ap _ => false

/-- The next node says that a cell has a kind. Either this is known, or the cell is free and receives a number
or a listed address. -/
def Cert.claim (c : Cert) (at_ : Nat) (s : Shift) (e : Env) (x : Key × Fact) : Option Env :=
  match x.2 with
  | .free => some e
  | .held k v =>
    match e.look (s.back x.1) with
    | some (.held k' v') => if k = k' ∧ (v = none ∨ v = v') then some e else none
    | some .free =>
      if v = none ∧ (k = .number ∨ k.isRegion ∧ (at_, x.1) ∈ c.given) ∧ (s.fresh = false ∨ x.1.own) then
        some (e.put (s.back x.1) k none) else none
    | none => none

/-- All claims, one after the other. -/
def Cert.claims (c : Cert) (at_ : Nat) (s : Shift) : Env → List (Key × Fact) → Option Env
  | e, [] => some e
  | e, x :: xs => (c.claim at_ s e x).bind fun e => c.claims at_ s e xs

/-- The name of a cell for the next node. -/
def Shift.forth (s : Shift) (e : Env) (key : Key) : Option Key :=
  (e.pos key).map fun y => if s.fresh then .fp (y - s.up) else .ap (y - s.up)

/-- The distance of `ap` and `fp` at the next node. -/
def Shift.dist (s : Shift) (e : Env) (d : Option Nat) : Bool :=
  match d with
  | none => !s.fresh
  | some d => if s.fresh then d == 0 else e.dist.any fun d' => d == d' + s.up

/-- **What the node `n` says follows from `e`**, after a move. -/
def Cert.arrive (c : Cert) (s : Shift) (e : Env) (n : Node) : Bool :=
  n.env.wf && s.dist e n.env.dist &&
    match c.claims n.at_ s e n.env.cells with
    | none => false
    | some g =>
      n.env.cells.all (fun x => (x.2 != .free || g.look (s.back x.1) == some .free) && match x.1 with
        | .fp x => n.env.dist.isSome || !g.from s.up (.fp x) && (g.look (.fp x)).isSome
        | .ap _ => true) &&
      g.cells.all fun x => match x with
        | (_, .free) => true
        | (key, .held _ _) => !g.from s.up key ||
            (s.forth g key).any fun key => (n.env.held key).isSome

/-! ## Calls and returns -/

/-- Every cell with a kind is below `ap`. -/
def Env.low (e : Env) : Bool :=
  e.cells.all fun x => match x with
    | (_, .free) => true
    | (key, .held _ _) => !e.from 0 key

/-- The frame of a called function: both saved words. -/
def Env.saved (e : Env) (o : Nat) : Env :=
  (e.put (.ap 0) .frame none).put (.ap 1) .code (some (.code (o + 2)))

/-- What is known after a call: the cells below the call, and the result cells. -/
def Env.back (e : Env) (growth : Option Nat) (cells : List Cell) : Env :=
  let old := e.cells.filter fun x => !e.from 0 x.1
  match e.dist, growth with
  | some d, some g => ⟨some (d + 2 + g), old ++ cells.map fun x => (.fp ((d + 2 + g : Nat) - (x.1 : Int)), .held x.2.1 x.2.2)⟩
  | _, _ => ⟨none, (old.filterMap fun x => match x.1, growth with
      | .fp _, _ => some x
      | .ap y, some g => some (.ap (y - 2 - g), x.2)
      | .ap _, none => none) ++ cells.map fun x => (.ap (-(x.1 : Int)), .held x.2.1 x.2.2)⟩

/-- `[x] = [x] + n` holds for no value. The compiler ends a path with it that no run takes. -/
def fails (ws : List Int) (o : Nat) (i : Instruction) : Bool :=
  i.opcode == .assertEq && i.res == .add && i.op1Addr == .imm && i.off2.val == 1 && i.dstRegister == i.op0Register &&
    i.off0.val == i.off1.val && ws[o + 1]?.any fun w => (Felt.ofInt w).val != 0

/-- The change of `ap`. -/
def Cert.apMove (c : Cert) (ws : List Int) (o : Nat) (i : Instruction) : Option Nat :=
  match i.apUpdate with
  | .regular => some 0
  | .add1 => some 1
  | .add2 => none
  | .add => if i.op1Addr = .imm then
      ws[o + 1]?.bind fun w => if (Felt.ofInt w).val ≤ c.step then some (Felt.ofInt w).val else none else none

/-- The offset that a jump by `w` words leads to. -/
def target (o : Nat) (w : Int) (n : Nat) : Bool := (o : Int) + w == n

/-- The node after a step, which must be at the offset `o`. -/
def Cert.goes (c : Cert) (owner : Nat) (s : Shift) (e : Env) (to : Node → Bool) (next : Nat) : Bool :=
  c.nodes[next]?.any fun n => n.owner == owner && to n && c.arrive s e n

/-- A `call`: the called function starts with what the caller has written, and each case of it goes on after the call. -/
def Cert.calls (c : Cert) (ws : List Int) (n : Node) (i : Instruction) : Bool :=
  i.op1Addr == .imm && n.env.low &&
    c.fns[n.callee]?.any fun f =>
      c.goes n.callee ⟨2, true⟩ (n.env.saved n.at_) (fun m => ws[n.at_ + 1]?.any fun w => target n.at_ w m.at_) f.entry &&
      f.cases.length == n.next.length &&
      (f.cases.zip n.next).all fun x => x.2.any fun next =>
        (n.env.back f.growth x.1).wf &&
          c.goes n.owner ⟨0, false⟩ (n.env.back f.growth x.1) (fun m => m.at_ == n.at_ + 2) next

/-- A `ret`: one of the cases of the function holds. -/
def Cert.returns (c : Cert) (n : Node) : Bool :=
  n.env.low && c.fns[n.owner]?.any fun f =>
    (f.growth.isNone || f.growth == n.env.dist) && n.next.length == 1 &&
      n.next.any fun j => j.any fun j => f.cases[j]?.any fun case =>
        case.all fun x => decide (1 ≤ x.1) && (n.env.held (.ap (-(x.1 : Int)))).any fun y =>
          x.2.1 == y.1 && (x.2.2.isNone || x.2.2 == y.2)

/-- A jump. The tag of a jump table has to be known. -/
def Cert.jumps (c : Cert) (ws : List Int) (n : Node) (i : Instruction) (up : Nat) : Bool :=
  match i.pcUpdate, n.next with
  | .regular, [some a] => i.op1Addr == .imm && c.goes n.owner ⟨up, false⟩ n.env (·.at_ == n.at_ + 2) a
  | .jumpRel, [some a] =>
    match i.op1Addr with
    | .imm => c.goes n.owner ⟨up, false⟩ n.env (fun m => ws[n.at_ + 1]?.any fun w => target n.at_ w m.at_) a
    | .ap | .fp =>
      match n.env.held (key (if i.op1Addr = .ap then .ap else .fp) i.off2) with
      | some (.number, some (.word v)) => c.goes n.owner ⟨up, false⟩ n.env (·.at_ == n.at_ + v) a
      | _ => false
    | .op0 => false
  | .jnz, [a, b] => i.op1Addr == .imm &&
    match n.env.held (key i.dstRegister i.off0) with
    | none => false
    | some (k, v) =>
      (match a with
        | some a => c.goes n.owner ⟨up, false⟩ (n.env.put (key i.dstRegister i.off0) k (some (.word 0))) (·.at_ == n.at_ + 2) a
        | none => match v with
          | some (.word x) => x != 0
          | _ => false) &&
      match b with
      | some b => c.goes n.owner ⟨up, false⟩ n.env (fun m => ws[n.at_ + 1]?.any fun w => target n.at_ w m.at_) b
      | none => v == some (.word 0)
  | _, _ => false

/-- **The check of one node.** -/
def Cert.node (c : Cert) (ws : List Int) (n : Node) : Bool :=
  match instrAt ws n.at_ with
  | none => false
  | some i => n.env.wf && i.dedicated && i.opcodeExtension == .stone && decide (n.at_ + i.size ≤ ws.length) &&
    match i.opcode with
    | .call => c.calls ws n i
    | .ret => c.returns n
    | .nop => match c.apMove ws n.at_ i with
      | some up => c.jumps ws n i up
      | none => false
    | .assertEq => fails ws n.at_ i || match c.apMove ws n.at_ i, c.after ws n.at_ n.env i, n.next with
      | some up, some e, [some a] => c.goes n.owner ⟨up, false⟩ e (·.at_ == n.at_ + i.size) a
      | _, _, _ => false

/-- **The check of a program.** -/
def Cert.ok (c : Cert) (ws : List Int) : Bool :=
  c.nodes.all (c.node ws) && decide (2 ≤ c.step) &&
    match c.tail with
    | none => true
    | some (t, k) => decide (ws.length ≤ t) && k.isRegion

/-- What the caller of the program has written below the first frame: the arguments and both saved words. -/
def entryEnv (args : List Kind) : Env :=
  ⟨some 0, (.fp (-1), .held .halt none) :: (.fp (-2), .held .frame none) ::
    args.zipIdx.map fun x => (.fp ((x.2 : Int) - args.length - 2), .held x.1 none)⟩

/-- **The check of an entry point**: function `f` starts at the offset `o`, with these arguments. -/
def Cert.starts (c : Cert) (args : List Kind) (f o : Nat) : Bool :=
  args.all (fun k => k == .number || k.isRegion) &&
    c.fns[f]?.any fun fn => c.goes f ⟨0, false⟩ (entryEnv args) (·.at_ == o) fn.entry

end HairyCairoSpec.EndToEnd.Cells
