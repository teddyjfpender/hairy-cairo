import HairyCairoSpec.Refine.OwnershipFresh

/-! # Segment provenance

`AllocatorContract` describes relocated memory as flat addresses. The Cairo VM
runs on relocatable values: a pointer names its segment, and arithmetic never
moves it to another one. This file states the one consequence of that fact
which the flat model loses, as a second trusted premise,
`SegmentProvenance` (id `alloc.provenance`). Like the allocator contract it is
a `Prop`, never postulated: a theorem that uses it takes it as a hypothesis.
The ownership receipt names it in its own `append` field, and the release gate
counts it only when the opt-in policy names it together with `alloc.segments`.

* `Opens i d`: allocation `i` was made by an `AllocSegment` hint, and `d` is
  the cell the hint wrote the new segment's base to.
* `Derived i c`: memory cell `c` holds a pointer obtained from that base by
  executed instructions alone. An executed `[a] = [b]` or `[a] = [[b] + k]`
  makes both cells equal relocatable values, so derivation passes both ways;
  an executed `[a] = [b] + imm` keeps the segment.
* `SegmentProvenance`: an executed `[[b] + k]` operand whose pointer cell `b`
  is derived from allocation `i` reads a cell of that allocation's segment.

This is the VM's rule for relocatable values: the operand's address is
`(segment i, offset)`, and relocation gives segment `i` room for every offset
the run uses. It does not say that the cell is fresh, that the pointer is the
end of an array, or that no other pointer reaches it. Those are proved
(`HairyCairoSpec.Refine.OwnershipToken`). It is limited to `AllocSegment`:
chunks of `AllocConstantSize` share one VM segment, so the VM does not confine
a pointer to its chunk.

Like the allocator contract, it is a premise about runs of the honest Cairo VM,
and a proof does not enforce it: an accepted execution breaks it by giving two
hints one address (`HairyCairoChecker.V1.Adversary.shared_contracts`).

`SegmentProvenance.not_of_escape` is the negative control.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership

/-- The two cells an executed copy makes equal: destination, then source. -/
def _root_.HairyCairoSpec.Casm.Instr.copies (ins : Instr) (m : Memory) (s : Registers) :
    Option (Nat × Nat) :=
  match ins.body with
  | .assertEq a (.deref b) => do pure (← a.addr s, ← b.addr s)
  | .assertEq a (.doubleDeref _ _) => do pure (← a.addr s, ← ins.throughCell m s)
  | _ => none

/-- The destination and the source of an executed `[a] = [b] + imm`. -/
def _root_.HairyCairoSpec.Casm.Instr.offsets (ins : Instr) (s : Registers) : Option (Nat × Nat) :=
  match ins.body with
  | .assertEq a (.binOp .add b (.imm _)) => do pure (← a.addr s, ← b.addr s)
  | _ => none

/-- Step `k` executes the valid instruction `ins`. -/
def Executes (m : Memory) (tr : Nat → Registers) (n k : Nat) (ins : Instr) : Prop :=
  k < n ∧ Loaded m (tr k).pc ins.words ∧ ins.valid = true

/-- Allocation `i` opened a new segment, and the hint wrote its base to cell `d`. -/
def Opens (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers)
    (allocs : List Allocation) (i d : Nat) : Prop :=
  ∃ (h : i < allocs.length), ∃ site ∈ sites, site.size = none ∧
    site.Hit base m (tr allocs[i].step) allocs[i] ∧ site.dst.addr (tr allocs[i].step) = some d

/-- Cell `c` holds a pointer obtained from the base of allocation `i` by
executed copies and immediate offsets. -/
inductive Derived (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers) (n : Nat)
    (allocs : List Allocation) (i : Nat) : Nat → Prop
  /-- The cell the allocation hint wrote. -/
  | base {d : Nat} : Opens base sites m tr allocs i d → Derived base sites m tr n allocs i d
  /-- The destination of an executed copy. -/
  | copy {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.copies m (tr k) = some (a, b) → Derived base sites m tr n allocs i b →
      Derived base sites m tr n allocs i a
  /-- The source of an executed copy, for example the cell a store fills. -/
  | store {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.copies m (tr k) = some (a, b) → Derived base sites m tr n allocs i a →
      Derived base sites m tr n allocs i b
  /-- The destination of an executed immediate offset. -/
  | offset {k : Nat} {ins : Instr} {a b : Nat} : Executes m tr n k ins →
      ins.offsets (tr k) = some (a, b) → Derived base sites m tr n allocs i b →
      Derived base sites m tr n allocs i a

/-- **Segment provenance** (id `alloc.provenance`). Every cell a step reads
through a pointer derived from an `AllocSegment` allocation lies in that
allocation's segment. A hypothesis of the theorems that use it, never assumed. -/
def SegmentProvenance (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers)
    (n : Nat) (allocs : List Allocation) : Prop :=
  ∀ {k : Nat} {ins : Instr}, Executes m tr n k ins → ∀ {b : CellRef} {off : Int},
    ins.through = some (b, off) → ∀ {i p c : Nat}, b.addr (tr k) = some p →
      Derived base sites m tr n allocs i p → ins.throughCell m (tr k) = some c →
        ∀ h : i < allocs.length, allocs[i].seg.has c = true

/-- **Negative control.** A run that reads outside the segment its pointer
was derived from has no segment provenance. -/
theorem SegmentProvenance.not_of_escape {base : Nat} {sites : List AllocSite} {m : Memory}
    {tr : Nat → Registers} {n : Nat} {allocs : List Allocation} {k : Nat} {ins : Instr}
    (ex : Executes m tr n k ins) {b : CellRef} {off : Int} (thr : ins.through = some (b, off))
    {i p c : Nat} (hp : b.addr (tr k) = some p) (d : Derived base sites m tr n allocs i p)
    (hc : ins.throughCell m (tr k) = some c) (h : i < allocs.length)
    (out : allocs[i].seg.has c = false) : ¬SegmentProvenance base sites m tr n allocs := by
  intro prov
  have := prov ex thr hp d hc h
  rw [out] at this
  contradiction

end HairyCairoSpec.Trust
