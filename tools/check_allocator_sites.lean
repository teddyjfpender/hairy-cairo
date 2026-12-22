import HairyCairoChecker.SierraCasm.Allocator

/-! Focused tests of `Alloc.allocSites`, the allocation sites the allocator
contract reads from an artifact's hint table. String parsing does not reduce
in the kernel, so these run as a program. The registry's own allocation
renderings must be accepted with their exact destination and size; a hint
that may create memory elsewhere must be listed as a maker; a forged rendering,
a non-immediate size, a hint that edits relocation or an unknown hint must make
the derivation fail. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Alloc

private def casm (hints : List (Nat × List String)) : Casm := ⟨none, #[], hints⟩

private def expect (name : String) (got want : Option (List AllocSite)) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"{name}: expected {repr want}, got {repr got}")

private def expectMakers (name : String) (got want : List Nat) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"{name}: expected makers {want}, got {got}")

private def testLess : String :=
  "Core(Core(TestLessThan { lhs: Deref(CellRef { register: AP, offset: -1 }), rhs: Immediate(BigIntAsHex { value: 340282366920938463463374607431768211456 }), dst: CellRef { register: AP, offset: 0 } }))"

def main : IO Unit := do
  let mut accepted := 0
  let mut refused := 0
  -- The registry's renderings, including negative and FP offsets.
  for d in [(⟨.ap, 0⟩ : CellRef), ⟨.fp, 3⟩, ⟨.ap, -2⟩, ⟨.fp, -5⟩] do
    expect "segment" (allocSites (casm [(7, [renderSegment d])])) (some [⟨7, d, none⟩])
    for n in [1, 3, 8] do
      expect "constant" (allocSites (casm [(9, [renderConstant n d])])) (some [⟨9, d, some n⟩])
      accepted := accepted + 1
    accepted := accepted + 1
  for ins in ([[], [[.deref ⟨.ap, 0⟩]]] : List (List Refine.RefExpr)) do
    for (pc, h) in Impl.hints .arrayNew ins do
      expect "registry array_new" (allocSites (casm [(pc, [h])])) (some [⟨pc, ⟨.ap, 0⟩, none⟩])
      accepted := accepted + 1
  for n in [1, 2, 4, 8] do
    for (pc, h) in renderAllocation n do
      expect "registry allocation" (allocSites (casm [(pc, [h])])) (some [⟨pc, ⟨.ap, 0⟩, some n⟩])
      accepted := accepted + 1
  -- Pure hints are skipped; several hints at one pc are all read.
  expect "pure" (allocSites (casm [(0, [testLess]), (4, [testLess, renderSegment ⟨.ap, 0⟩])]))
    (some [⟨4, ⟨.ap, 0⟩, none⟩])
  accepted := accepted + 1
  -- Makers: listed by word, so that the contract covers the memory they create.
  let makers := [
    "Starknet(SystemCall { system: Deref(CellRef { register: FP, offset: -3 }) })",
    "Starknet(Cheatcode { selector: BigIntAsHex { value: 0 } })",
    "Core(Core(AllocFelt252Dict { segment_arena_ptr: Deref(CellRef { register: FP, offset: -3 }) }))"]
  for h in makers do
    let c := casm [(0, [renderSegment ⟨.ap, 0⟩]), (2, [testLess, h])]
    expect s!"maker {h}" (allocSites c) (some [⟨0, ⟨.ap, 0⟩, none⟩])
    expectMakers h (makerSites c) [2]
    accepted := accepted + 1
  -- Hints that create no memory are neither.
  for h in [testLess, "External(AddTrace { flag: Immediate(BigIntAsHex { value: 0 }) })"] do
    let c := casm [(2, [h])]
    expect s!"pure {h}" (allocSites c) (some [])
    expectMakers h (makerSites c) []
    accepted := accepted + 1
  -- Refused: unknown hints, hints that change relocation or runner parameters, forged renderings, non-immediate sizes.
  let refusedHints := [
    "External(AddRelocationRule { src: Deref(CellRef { register: FP, offset: -3 }), dst: Deref(CellRef { register: FP, offset: -4 }) })",
    "External(WriteRunParam { index: Immediate(BigIntAsHex { value: 0 }), dst: CellRef { register: AP, offset: 0 } })",
    "Starknet(SystemCallX { system: Deref(CellRef { register: FP, offset: -3 }) })",
    "Core(Core(AllocFelt252DictX { segment_arena_ptr: Deref(CellRef { register: FP, offset: -3 }) }))",
    "Core(Core(AllocSegment { dst: CellRef { register: AP, offset: +0 } }))",
    "Core(Core(AllocSegment { dst: CellRef { register: XP, offset: 0 } }))",
    "Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } })) ",
    "Core(Core(AllocSegment  { dst: CellRef { register: AP, offset: 0 } }))",
    "Core(Core(AllocConstantSize { size: Deref(CellRef { register: AP, offset: 0 }), dst: CellRef { register: AP, offset: 0 } }))",
    "Core(Core(AllocConstantSize { size: Immediate(BigIntAsHex { value: -1 }), dst: CellRef { register: AP, offset: 0 } }))",
    "Core(Core(AllocConstantSize { size: Immediate(BigIntAsHex { value: 03 }), dst: CellRef { register: AP, offset: 0 } }))",
    "Core(Core(TestLessThanX { lhs: Deref(CellRef { register: AP, offset: -1 }) }))",
    ""]
  for h in refusedHints do
    expect s!"refused {h}" (allocSites (casm [(0, [renderSegment ⟨.ap, 0⟩]), (2, [h])])) none
    refused := refused + 1
  IO.println s!"Checked {accepted} allocation-site derivations and refused {refused} unclassified hints."
