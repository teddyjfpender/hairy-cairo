import HairyCairoSpec.Refine.OwnershipRegion

/-! # What one frame knows about append rights

`Refine.OwnershipAbstract` drops every right at a read it cannot place and at
every call. This domain keeps them. A `Frame` says what the cells of one stack
frame hold, relative to the rights that the frame and its suspended callers own:

* `rights`: for each owned right, cells that hold a pointer into its segment,
  each with its distance to the end (`Dist`);
* `safe`: cells whose pointers reach no owned segment (`Kind`);
* `tags`: cells known to be zero, or known not to be;
* `up`: how far `ap` is above `fp`, when that is known.

`Frame.exec` is the transfer function of one instruction. It returns the new
frame and whether the read was placed. A read is placed when it is through a
safe cell, below a known end, at a known end by an assertion (a store, which
advances the right), or through a cell of a held right at an unknown offset. The
last one gives that right up and keeps the others. A read through any other cell is not placed:
the frame drops every right, and the caller of `exec` must drop the rights of the
suspended frames too.

`Frame.covers` forgets at joins and hands rights over at calls and returns: each
right the target wants is matched with one right of the source, so one right never
serves two (`Frame.covers_count`, `Frame.give_count`). `Frame.give` splits a caller's frame at a call into what the
callee takes and what the caller keeps.

`Holds` is the meaning; every function here has a soundness theorem for it.
-/

namespace HairyCairoSpec.Refine.Ownership.Calls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Refine.Ownership.Abstract (moves moves_sound)

/-! ## The domain -/

/-- Where a pointer is relative to the end of its array. -/
inductive Dist
  /-- `d` cells before the end. -/
  | at (d : Nat)
  /-- `e` cells and some number of blocks of `w` cells before the end. -/
  | mul (w e : Nat)
  /-- The sum of the cell and `c` is the end. The cell need not be a pointer. -/
  | gap (c : CellRef)
  /-- Somewhere in the segment. -/
  | any
  deriving DecidableEq, Repr, Inhabited

/-- Why a pointer reaches no owned segment. -/
inductive Kind
  /-- It flows from elsewhere: reads at any offset are safe. -/
  | any
  /-- The next `z` cells are in an allocation that no right names. -/
  | room (z : Nat)
  /-- It is the address of word `a` of the image. -/
  | code (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The cells of one right. -/
abbrev Cells := List (CellRef × Dist)

/-- The safe cells. -/
abbrev Safes := List (CellRef × Kind)

/-- What one stack frame knows. -/
structure Frame where
  /-- The rights it owns. -/
  rights : List Cells := []
  /-- Pointers that reach no owned segment. -/
  safe : Safes := []
  /-- Cells known to be zero (`true`), or not to be zero. -/
  tags : List (CellRef × Bool) := []
  /-- `ap - fp`. -/
  up : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The cell in terms of `fp` when `ap - fp` is known. -/
def norm (u : Option Nat) (c : CellRef) : CellRef :=
  match u, c.register with
  | some d, .ap => ⟨.fp, d + c.offset⟩
  | _, _ => c

/-- The entry is a pointer into the array. -/
def Dist.ptr : Dist → Bool
  | .gap _ => false
  | _ => true

/-- What an unknown offset leaves of a distance. -/
def Dist.weak : Dist → Option Dist
  | .gap _ => none
  | _ => some .any

/-- What an unknown offset leaves of a safe pointer. -/
def Kind.weak : Kind → Option Kind
  | .room _ => none
  | _ => some .any

/-- The distance of the pointer moved up by `v`. -/
def Dist.plus (v : Int) : Dist → Option Dist
  | .at d => some (if 0 ≤ v ∧ v ≤ d then .at (d - v.toNat) else .any)
  | .mul w e => some (if 0 ≤ v ∧ v ≤ e then .mul w (e - v.toNat) else .any)
  | .gap _ => none
  | .any => some .any

/-- The safe pointer moved up by `v`. -/
def Kind.plus (v : Int) : Kind → Option Kind
  | .any => some .any
  | .room z => if 0 ≤ v ∧ v ≤ z then some (.room (z - v.toNat)) else none
  | .code a => some (if 0 ≤ v ∧ a + v < 2 ^ 64 then .code (a + v.toNat) else .any)

/-- The pointer entries of these rights, as safe cells. -/
def freed (rs : List Cells) : Safes := rs.flatMap fun t => (t.filter (·.2.ptr)).map fun e => (e.1, .any)

/-- Give up the rights that satisfy `p`: their cells reach no owned segment any more. -/
def Frame.release (p : Cells → Bool) (s : Frame) : Frame :=
  {s with rights := s.rights.filter (!p ·), safe := freed (s.rights.filter p) ++ s.safe}

/-! ## Reads -/

/-- The end moved past one stored cell. -/
def Dist.next : Dist → Option Dist
  | .at d => some (.at (d + 1))
  | .mul w e => some (.mul w (e + 1))
  | .gap _ => none
  | .any => some .any

/-- The cells of a right after a store at its end. -/
def advance (t : Cells) : Cells := t.filterMap fun e => e.2.next.map (e.1, ·)

/-- Advance the first right whose end `[c] + off` is. -/
def growAt (c : CellRef) (off : Int) : List Cells → Option (List Cells)
  | [] => none
  | t :: ts =>
    if decide (0 ≤ off) && t.contains (c, .at off.toNat) then some (advance t :: ts)
    else (growAt c off ts).map (t :: ·)

/-- A read at `off` is before the end. -/
def Dist.before (off : Int) : Dist → Bool
  | .at d | .mul _ d => decide (0 ≤ off) && decide (off < d)
  | _ => false

/-- A read at `off` through the safe pointer reaches no owned segment. -/
def Kind.fits (off : Int) : Kind → Bool
  | .room z => decide (0 ≤ off) && decide (off < z)
  | _ => true

/-- `[c] + off` is before the end of the right. -/
def inside (c : CellRef) (off : Int) (t : Cells) : Bool := t.any fun e => e.1 == c && e.2.before off

/-- `[c] + off` is safe. -/
def isSafe (c : CellRef) (off : Int) (s : Safes) : Bool := s.any fun e => e.1 == c && e.2.fits off

/-- The right has a pointer in `c`. -/
def points (c : CellRef) (t : Cells) : Bool := t.any fun e => e.1 == c && e.2.ptr

/-- The frame after a read of `[[c] + off]`, by an assertion if `store`, and whether the read was placed. -/
def Frame.read (c : CellRef) (off : Int) (store : Bool) (s : Frame) : Frame × Bool :=
  match if store then growAt c off s.rights else none with
  | some rs => ({s with rights := rs}, true)
  | none =>
    if s.rights.any (inside c off) || isSafe c off s.safe then (s, true)
    else if s.rights.any (points c) then (s.release (points c), true)
    else (s.release fun _ => true, false)

/-! ## What an instruction teaches -/

/-- The entries an executed assertion copies or moves to other cells. -/
def carried {α : Type} (ins : Instr) (u : Option Nat) (plus : Int → α → Option α) (weak : α → Option α)
    (t : List (CellRef × α)) : List (CellRef × α) :=
  match ins.body with
  | .assertEq a (.deref b) => t.flatMap fun e =>
      (if e.1 == norm u b then [(norm u a, e.2)] else []) ++
        if e.1 == norm u a then [(norm u b, e.2)] else []
  | .assertEq a (.binOp .add b (.imm v)) => t.flatMap fun e =>
      (if e.1 == norm u b then ((plus v e.2).map (norm u a, ·)).toList else []) ++
        if e.1 == norm u a then ((weak e.2).map (norm u b, ·)).toList else []
  | .assertEq a (.binOp .add b (.deref c)) => t.flatMap fun e =>
      if e.1 == norm u b || e.1 == norm u c then ((weak e.2).map (norm u a, ·)).toList else []
  | _ => []

/-- `[a] = [b] + [c]` with `a` at the end and one operand a whole number of
elements before it: the operands sum to the end. -/
def gaps (ins : Instr) (u : Option Nat) (t : Cells) : Cells :=
  match ins.body with
  | .assertEq a (.binOp .add b (.deref c)) =>
    if t.contains (norm u a, .at 0) then t.flatMap fun e =>
      match e.2 with
      | .mul _ 0 => (if e.1 == norm u c then [(norm u b, .gap (norm u c))] else []) ++
          if e.1 == norm u b then [(norm u c, .gap (norm u b))] else []
      | _ => []
    else []
  | _ => []

/-- A read of the builtin-cost pointer after the `len` words of the image. -/
def costs (len : Nat) (ins : Instr) (u : Option Nat) (s : Safes) : Safes :=
  match ins.body with
  | .assertEq a (.doubleDeref b off) =>
    if s.any fun e => e.1 == norm u b && match e.2 with
      | .code x => decide ((x : Int) + off = len + 1)
      | _ => false
    then [(norm u a, .any)] else []
  | _ => []

/-- Zero and nonzero cells an assertion teaches. -/
def zeros (ins : Instr) (u : Option Nat) (t : List (CellRef × Bool)) : List (CellRef × Bool) :=
  match ins.body with
  | .assertEq a (.deref b) => t.flatMap fun e =>
      (if e.1 == norm u b then [(norm u a, e.2)] else []) ++
        if e.1 == norm u a then [(norm u b, e.2)] else []
  | .assertEq a (.imm v) =>
    if v == 0 then [(norm u a, true)] else if 0 < v ∧ v < 2 ^ 64 then [(norm u a, false)] else []
  | _ => []

/-- The entries of `new` that are not in `old`, then `old`. -/
def add {α : Type} [BEq α] (new old : List α) : List α := new.filter (!old.contains ·) ++ old

/-- The frame with what the instruction teaches. -/
def Frame.learn (len : Nat) (ins : Instr) (s : Frame) : Frame :=
  {s with
    rights := s.rights.map fun t => add (carried ins s.up Dist.plus Dist.weak t ++ gaps ins s.up t) t
    safe := add (carried ins s.up Kind.plus Kind.weak s.safe ++ costs len ins s.up s.safe) s.safe
    tags := add (zeros ins s.up s.tags) s.tags}

/-! ## Moving `ap` -/

/-- The cell after `ap` moved up by `d`, or by an unknown amount. -/
def moveCell (d : Option Nat) (c : CellRef) : Option CellRef :=
  match c.register, d with
  | .fp, _ => some c
  | .ap, some d => some (c.shift d)
  | .ap, none => none

/-- `moveCell` in each entry. -/
def moveAll {α : Type} (d : Option Nat) (t : List (CellRef × α)) : List (CellRef × α) :=
  t.filterMap fun e => (moveCell d e.1).map (·, e.2)

/-- `moveCell` in a distance. -/
def Dist.move (d : Option Nat) : Dist → Option Dist
  | .gap c => (moveCell d c).map .gap
  | x => some x

/-- The cells of a right after `ap` moved. -/
def moveRight (d : Option Nat) (t : Cells) : Cells :=
  t.filterMap fun e => (moveCell d e.1).bind fun c => (e.2.move d).map (c, ·)

/-- The frame after `ap` moved. -/
def Frame.move (d : Option Nat) (s : Frame) : Frame :=
  ⟨s.rights.map (moveRight d), moveAll d s.safe, moveAll d s.tags,
    s.up.bind fun u => d.map (u + ·)⟩

/-! ## One instruction -/

/-- An `AllocSegment` hint at `o`: the cell it writes. -/
def openAt (sites : List AllocSite) (o : Nat) : Option AllocSite :=
  sites.find? fun a => a.pc == o && a.size == none

/-- An `AllocConstantSize` hint at `o`: the cell it writes and the size. -/
def chunkAt (sites : List AllocSite) (o : Nat) : Option AllocSite :=
  sites.find? fun a => a.pc == o && a.size != none

/-- The new chunk's pointer is safe within the chunk. -/
def Frame.chunk (sites : List AllocSite) (o : Nat) (s : Frame) : Frame :=
  match openAt sites o, chunkAt sites o with
  | none, some a => {s with safe := (norm s.up a.dst, .room (a.size.getD 0)) :: s.safe}
  | _, _ => s

/-- A hint that opens a segment gives a right, if the step uses no pointer. -/
def Frame.mint (sites : List AllocSite) (o : Nat) (ins : Instr) (s : Frame) : Frame :=
  match openAt sites o with
  | some a => if ins.through.isNone then {s with rights := [(norm s.up a.dst, .at 0)] :: s.rights} else s
  | none => s

/-- The instruction's read, if it has one. -/
def Frame.access (ins : Instr) (s : Frame) : Frame × Bool :=
  match ins.through with
  | some (b, off) => s.read (norm s.up b) off ins.isAssert
  | none => (s, true)

/-- **The frame after the instruction at `o`**, and whether its read was placed. -/
def Frame.exec (len : Nat) (sites : List AllocSite) (o : Nat) (ins : Instr) (s : Frame) : Frame × Bool :=
  let x := (s.chunk sites o).access ins
  (((x.1.mint sites o ins).learn len ins).move (moves ins), x.2)

/-- `[a] = [a] + v` with a small nonzero `v` never holds. -/
def dead (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq a (.binOp .add b (.imm v)) => a == b && decide (0 < v) && decide (v < 2 ^ 64)
  | _ => false

/-- A nonzero `c` puts a pointer it measures at least one element before the end. -/
def nonempty (c : CellRef) (t : Cells) : Cells :=
  t.map fun e =>
    match e.2 with
    | .mul w 0 => if t.contains (c, .gap e.1) then (e.1, .mul w w) else e
    | _ => e

/-- The frame when `[c]` is zero, or when it is not. `none` if it knows otherwise. -/
def Frame.assume (c : CellRef) (zero : Bool) (s : Frame) : Option Frame :=
  let c := norm s.up c
  if s.tags.contains (c, !zero) then none else
    some {s with
      tags := add [(c, zero)] s.tags
      rights := if zero then s.rights else s.rights.map (nonempty c)}

/-! ## Forgetting and handing over -/

/-- The first distance follows from the second. -/
def Dist.le (u : Option Nat) : Dist → Dist → Bool
  | .any, d => d.ptr
  | .at d, .at d' => d == d'
  | .mul w e, .at d => decide (e ≤ d) && (d - e) % w == 0
  | .mul w e, .mul w' e' => w' % w == 0 && decide (e ≤ e') && (e' - e) % w == 0
  | .gap c, .gap c' => norm u c == c'
  | _, _ => false

/-- The first kind follows from the second. -/
def Kind.le : Kind → Kind → Bool
  | .any, .any | .any, .code _ => true
  | .room a, .room b => decide (a ≤ b)
  | .code a, .code b => a == b
  | _, _ => false

/-- Every entry of `t` follows from one of `s`. -/
def follows (u : Option Nat) (s t : Cells) : Bool :=
  t.all fun e => s.any fun e' => norm u e.1 == e'.1 && e.2.le u e'.2

/-- Remove the first right that `t` follows from. -/
def take (u : Option Nat) (t : Cells) : List Cells → Option (List Cells)
  | [] => none
  | s :: ss => if follows u s t then some ss else (take u t ss).map (s :: ·)

/-- Remove a right for each of the first list: no right serves two. -/
def takeAll (u : Option Nat) : List Cells → List Cells → Option (List Cells)
  | [], ss => some ss
  | t :: ts, ss => (take u t ss).bind (takeAll u ts)

/-- The entry follows from a safe cell. -/
def hasSafe (u : Option Nat) (s : Safes) (e : CellRef × Kind) : Bool :=
  s.any fun e' => norm u e.1 == e'.1 && e.2.le e'.2

/-- **`t` follows from `s`.** Rights left over are given up. -/
def Frame.covers (s t : Frame) : Bool :=
  (t.up == none || t.up == s.up) &&
    match takeAll s.up t.rights s.rights with
    | none => false
    | some l => t.safe.all (hasSafe s.up (freed l ++ s.safe)) &&
        t.tags.all fun e => s.tags.contains (norm s.up e.1, e.2)

/-- One of the alternatives follows from `s`. -/
def Frame.coversAny (s : Frame) (ts : List Frame) : Bool := ts.any s.covers

/-! ## Calls -/

/-- The callee's cell in the caller's registers at the `call`: the callee
starts with `ap = fp`, two cells above the caller's `ap`. -/
def pull (c : CellRef) : CellRef := ⟨.ap, c.offset + 2⟩

/-- What a function wants from its caller: rights and safe cells, by its `fp`. -/
structure Wants where
  /-- One right per array. -/
  rights : List Cells := []
  /-- Other pointers. -/
  safe : Safes := []
  deriving DecidableEq, Repr, Inhabited

/-- The frame a function starts with. -/
def Wants.frame (w : Wants) : Frame := ⟨w.rights.map (·.filter (·.2.ptr)), w.safe, [], some 0⟩

/-- `w` in the caller's registers. -/
def Wants.pulled (w : Wants) : Wants :=
  ⟨w.rights.map fun t => (t.filter (·.2.ptr)).map fun e => (pull e.1, e.2),
    w.safe.map fun e => (pull e.1, e.2)⟩

/-- **The caller's side of a call.** The callee's rights are taken from the
caller's, one for each. A right the callee wants only as a safe pointer is given up. `none` when
the caller does not have what the callee wants. The rest stays with the caller,
unless the callee may read through an unknown pointer. -/
def Frame.give (s : Frame) (w : Wants) (clean : Bool) : Option Frame :=
  let q := w.pulled
  match takeAll s.up q.rights s.rights with
  | none => none
  | some l =>
    let k := Frame.release (fun t => !clean ||
      q.safe.any fun e => !hasSafe s.up s.safe e && points (norm s.up e.1) t) {s with rights := l}
    if q.safe.all (hasSafe s.up k.safe) then some k else none

/-- Only entries relative to `ap`, which a `ret` keeps. -/
def onTop {α : Type} (t : List (CellRef × α)) : List (CellRef × α) := t.filter (·.1.register == .ap)

/-- **The caller's frame after the callee returned** to word `back` in the state
`post`, with `ap` at `up` above the callee's `fp`. -/
def Frame.resume (back : Nat) (k : Frame) (post : Frame) : Frame :=
  let k := k.move (post.up.map (· + 2))
  let cell := match post.up with
    | some e => [(norm k.up ⟨.ap, -1 - (e : Int)⟩, Kind.code back)]
    | none => []
  ⟨post.rights.map (fun t => (onTop (t.filter (·.2.ptr))).map fun e => (norm k.up e.1, e.2)) ++ k.rights,
    (onTop post.safe).map (fun e => (norm k.up e.1, e.2)) ++ cell ++ k.safe,
    (onTop post.tags).map (fun e => (norm k.up e.1, e.2)) ++ k.tags, k.up⟩

end HairyCairoSpec.Refine.Ownership.Calls
