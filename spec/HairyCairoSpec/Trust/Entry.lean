import HairyCairoSpec.Trust.Provenance

/-! # What the caller of a program guarantees

`AllocatorContract` and `SegmentProvenance` speak of memory the run allocates.
A function may be the root of a run, and then its array and pointer arguments
were made by the caller, before the first step. This file states what the
caller must guarantee about them, as a third trusted premise,
`EntryContract` (id `alloc.entry`). Like the other two it is a `Prop` and is
never postulated: a theorem that uses it takes it as a hypothesis, the receipt
names it in its own `calls` field, and the release gate counts it only when
the opt-in policy names it together with `alloc.segments` and
`alloc.provenance`. It is enabled nowhere.

* `EntryShape` lists the arguments by the frame cells that hold them: each
  array the function owns (start cell, end cell, words per element) and each
  other pointer (builtins, snapshots, boxes, dictionaries). The checker reads
  it off the function's Sierra signature.
* `Flow s c`: cell `c` holds a pointer obtained from the one in cell `s` by
  executed copies, immediate offsets and additions. It is `Derived` with two more rules: an executed
  `[a] = [b] + imm` also passes backwards, and `[a] = [b] + [c]` passes to `[a]`.
  In the Cairo VM a sum is a pointer only if exactly one operand is a pointer,
  and then into the same segment.
* `Elsewhere s`: `s` is a pointer that is no array of the run: a listed
  pointer argument, a return address a `call` stored, or the builtin-cost
  pointer the runner stores after the image.

`EntryContract` then has two parts.

**What the caller guarantees.** Each owned array argument has a segment of its
own in the memory that exists before the first step (`prior`), no two share a
cell (`apart`), its end lies in that segment, and its length is a whole number
of elements (`ends`). Passing one array for two arguments breaks `apart`.

**What the VM guarantees of pointers.** Reading through a pointer that flows
from an owned array argument stays in its segment (`arrays`), from an
`AllocSegment` allocation in that allocation (`opened`), and from any other
pointer in prior memory outside every owned array argument (`others`). The
last clause includes a promise of the caller: no other argument points into an
array it hands over.

What the contract cannot say: a trace starts at the first step, so "unread"
means unread by the run. That the caller did not write the cells past the end
of an array before the call is not expressible here and is not claimed.

`EntryContract.not_of_shared` and `not_of_alias` are the negative controls.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership

/-- The destination and the two sources of an executed `[a] = [b] + [c]`. -/
def _root_.HairyCairoSpec.Casm.Instr.sums (ins : Instr) (s : Registers) : Option (Nat × Nat × Nat) :=
  match ins.body with
  | .assertEq a (.binOp .add b (.deref c)) => do pure (← a.addr s, ← b.addr s, ← c.addr s)
  | _ => none

/-- Cell `c` holds a pointer obtained from the one in cell `s`. -/
inductive Flow (m : Memory) (tr : Nat → Registers) (n : Nat) (s : Nat) : Nat → Prop
  /-- The cell itself. -/
  | source : Flow m tr n s s
  /-- The destination of an executed copy. -/
  | copy {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.copies m (tr k) = some (a, b) → Flow m tr n s b → Flow m tr n s a
  /-- The source of an executed copy. -/
  | store {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.copies m (tr k) = some (a, b) → Flow m tr n s a → Flow m tr n s b
  /-- The destination of an executed immediate offset. -/
  | offset {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.offsets (tr k) = some (a, b) → Flow m tr n s b → Flow m tr n s a
  /-- The source of an executed immediate offset. -/
  | back {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.offsets (tr k) = some (a, b) → Flow m tr n s a → Flow m tr n s b
  /-- The destination of an executed addition to the pointer. -/
  | left {k : Nat} {ins : Instr} {a b c : Nat} : Executes m tr n k ins →
      ins.sums (tr k) = some (a, b, c) → Flow m tr n s b → Flow m tr n s a
  /-- The destination of an executed addition of the pointer. -/
  | right {k : Nat} {ins : Instr} {a b c : Nat} : Executes m tr n k ins →
      ins.sums (tr k) = some (a, b, c) → Flow m tr n s c → Flow m tr n s a

/-- Every cell a step reads through a pointer that flows from `s` satisfies `S`. -/
def Reaches (m : Memory) (tr : Nat → Registers) (n s : Nat) (S : Nat → Prop) : Prop :=
  ∀ {k : Nat} {ins : Instr}, Executes m tr n k ins → ∀ {b : CellRef} {off : Int},
    ins.through = some (b, off) → ∀ {p c : Nat}, b.addr (tr k) = some p → Flow m tr n s p →
      ins.throughCell m (tr k) = some c → S c

/-- An array argument the function owns: the cells of its two pointers and the
words per element. -/
structure ArrayArg where
  /-- The cell of the start pointer. -/
  start : CellRef
  /-- The cell of the end pointer. -/
  stop : CellRef
  /-- Words per element. -/
  width : Nat
  deriving DecidableEq, Repr

/-- The arguments of the entry function that hold pointers. -/
structure EntryShape where
  /-- The arrays the function receives and owns. -/
  arrays : List ArrayArg
  /-- Every other pointer it receives. -/
  pointers : List CellRef
  deriving DecidableEq, Repr

/-- Cell `s` holds a pointer that is no array of the run: a listed argument,
the builtin-cost pointer after the image of `len` words, or a stored return address. -/
inductive Elsewhere (shape : EntryShape) (base len : Nat) (m : Memory) (tr : Nat → Registers) (n : Nat) :
    Nat → Prop
  /-- A pointer argument. -/
  | argument {c : CellRef} {s : Nat} : c ∈ shape.pointers → c.addr (tr 0) = some s →
      Elsewhere shape base len m tr n s
  /-- The builtin-cost pointer, one word past the `ret` that follows the image. -/
  | costs : Elsewhere shape base len m tr n (base + len + 1)
  /-- The return address an executed `call` stored. -/
  | back {k : Nat} {t : DerefOrImm} {rel inc : Bool} : Executes m tr n k ⟨.call t rel, inc⟩ →
      Elsewhere shape base len m tr n ((tr k).ap + 1)

/-- **The entry contract** (policy id `alloc.entry`), for the arguments `shape`
and the segments `lent` of its arrays. See the module documentation. -/
structure EntryContract (R : Relocation) (base len : Nat) (sites : List AllocSite) (m : Memory)
    (tr : Nat → Registers) (n : Nat) (allocs : List Allocation) (shape : EntryShape)
    (lent : List Segment) : Prop where
  /-- One segment per array argument. -/
  count : lent.length = shape.arrays.length
  /-- The caller made them before the first step, outside program, stack and code. -/
  prior : ∀ g ∈ lent, R.builtinBase ≤ g.base ∧ g.stop ≤ R.floor
  /-- No two array arguments share a cell. -/
  apart : lent.Pairwise fun g g' => g.Disjoint g'
  /-- The end is in the segment, a whole number of elements after the start. -/
  ends : ∀ i, ∀ h : i < shape.arrays.length, ∀ h' : i < lent.length, ∃ s e : Felt,
    shape.arrays[i].start.read m (tr 0) = some s ∧ shape.arrays[i].stop.read m (tr 0) = some e ∧
    lent[i].base ≤ s.val ∧ e.val ≤ lent[i].stop ∧ ∃ j, s.val + shape.arrays[i].width * j = e.val
  /-- The other pointer arguments are in the frame. -/
  held : ∀ c ∈ shape.pointers, ∃ x, c.read m (tr 0) = some x
  /-- Pointers of an array argument stay in its segment. -/
  arrays : ∀ i, ∀ h : i < shape.arrays.length, ∀ h' : i < lent.length, ∀ s,
    shape.arrays[i].start.addr (tr 0) = some s ∨ shape.arrays[i].stop.addr (tr 0) = some s →
      Reaches m tr n s fun c => lent[i].has c = true
  /-- Pointers of a new segment stay in it. -/
  opened : ∀ i s, Opens base sites m tr allocs i s → ∀ h : i < allocs.length,
    Reaches m tr n s fun c => allocs[i].seg.has c = true
  /-- Every other pointer stays in prior memory and off the array arguments. -/
  others : ∀ s, Elsewhere shape base len m tr n s →
    Reaches m tr n s fun c => c < R.floor ∧ ∀ g ∈ lent, g.has c = false

namespace EntryContract

variable {R : Relocation} {base len : Nat} {sites : List AllocSite} {m : Memory}
  {tr : Nat → Registers} {n : Nat} {allocs : List Allocation} {shape : EntryShape}
  {lent : List Segment}

/-- **Negative control: an array passed twice.** If two array arguments hold
one end pointer and the run writes at it, no choice of segments satisfies the contract. -/
theorem not_of_shared {i j : Nat} (hi : i < shape.arrays.length) (hj : j < shape.arrays.length)
    (ne : i ≠ j) {k k' : Nat} {ins ins' : Instr} (ex : Executes m tr n k ins)
    (ex' : Executes m tr n k' ins') {b b' : CellRef} {off off' : Int} (thr : ins.through = some (b, off))
    (thr' : ins'.through = some (b', off')) {s s' p p' c : Nat}
    (hs : shape.arrays[i].stop.addr (tr 0) = some s) (hs' : shape.arrays[j].stop.addr (tr 0) = some s')
    (hp : b.addr (tr k) = some p) (hp' : b'.addr (tr k') = some p') (f : Flow m tr n s p)
    (f' : Flow m tr n s' p') (hc : ins.throughCell m (tr k) = some c)
    (hc' : ins'.throughCell m (tr k') = some c) :
    ¬EntryContract R base len sites m tr n allocs shape lent := by
  intro h
  have li : i < lent.length := h.count ▸ hi
  have lj : j < lent.length := h.count ▸ hj
  have a := h.arrays i hi li s (.inr hs) ex thr hp f hc
  have b := h.arrays j hj lj s' (.inr hs') ex' thr' hp' f' hc'
  have pw := List.pairwise_iff_getElem.mp h.apart
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pw i j li lj lt c a b
  · exact pw j i lj li lt c b a

/-- **Negative control: a second pointer into an owned array.** The contract
fails when the run reads one cell through an array argument and through another argument. -/
theorem not_of_alias {i : Nat} (hi : i < shape.arrays.length) {q : CellRef} (hq : q ∈ shape.pointers)
    {k k' : Nat} {ins ins' : Instr} (ex : Executes m tr n k ins) (ex' : Executes m tr n k' ins')
    {b b' : CellRef} {off off' : Int} (thr : ins.through = some (b, off))
    (thr' : ins'.through = some (b', off')) {s s' p p' c : Nat}
    (hs : shape.arrays[i].stop.addr (tr 0) = some s) (hs' : q.addr (tr 0) = some s')
    (hp : b.addr (tr k) = some p) (hp' : b'.addr (tr k') = some p') (f : Flow m tr n s p)
    (f' : Flow m tr n s' p') (hc : ins.throughCell m (tr k) = some c)
    (hc' : ins'.throughCell m (tr k') = some c) :
    ¬EntryContract R base len sites m tr n allocs shape lent := by
  intro h
  have li : i < lent.length := h.count ▸ hi
  have a := h.arrays i hi li s (.inr hs) ex thr hp f hc
  have b := (h.others s' (.argument hq hs') ex' thr' hp' f' hc').2 _ (List.getElem_mem li)
  rw [a] at b
  contradiction

end EntryContract

end HairyCairoSpec.Trust
