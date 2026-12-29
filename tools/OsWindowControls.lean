import HairyCairoChecker.Starknet.OsWindows

/-! Positive and negative controls for the independent PC partition.
The register values here test the boundary predicate alone. -/

open HairyCairoChecker.V1.OsWindows HairyCairoSpec.Casm

private def rows : Array Registers := #[
  ⟨14, 16, 11⟩, ⟨6919, 24, 11⟩, ⟨18000, 26, 26⟩, ⟨18003, 29, 26⟩,
  ⟨6920, 32, 11⟩, ⟨8907, 54, 39⟩, ⟨20000, 56, 56⟩, ⟨8908, 57, 39⟩]

private def row (i : Nat) : Registers := rows[i]?.getD ⟨0,0,0⟩
private def first : Window := ⟨2, 2, row 2, row 4⟩
private def second : Window := ⟨6, 1, row 6, row 7⟩
private def changed (k : Nat) (r : Registers) (i : Nat) := if i = k then r else row i

#guard check row 17000 8 0 [first, second]
#guard check row 17000 2 0 []
#guard !(check row 17000 8 0 [])
#guard !(check row 17000 8 0 [first])
#guard !(check row 17000 8 0 [second])
#guard !(check row 17000 8 0 [first, first, second])
#guard !(check row 17000 8 0 [second, first])
#guard !(check row 17000 7 0 [first, second])
#guard !(check row 17000 8 0 [{first with count := 0}, second])
#guard !(check row 17000 8 0 [{first with first := 1}, second])
#guard !(check row 17000 8 0 [{first with back := row 3}, second])
#guard !(check row 17000 8 0 [first, {second with entry := row 2}])
#guard !(check (changed 3 (row 4)) 17000 8 0 [first, second])
#guard !(check (changed 0 (row 3)) 17000 8 0 [first, second])
#guard !(check (changed 1 ⟨6919, 23, 11⟩) 17000 8 0 [first, second])
#guard !(check (changed 5 ⟨8907, 54, 38⟩) 17000 8 0 [first, second])
#guard !(check (changed 5 ⟨8906, 54, 39⟩) 17000 8 0 [first, second])

private def high (fp i : Nat) : Registers :=
  if i = 5 then ⟨8907, fp-2, 39⟩ else changed 6 ⟨20000, fp, fp⟩ i

private def budget (fp : Nat) :=
  check (high fp) 17000 8 0 [first, {second with entry := high fp 6}]

#guard budget (2^64 - 2^16 - 1)
#guard !(budget (2^64 - 2^16))
