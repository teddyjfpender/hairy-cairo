import HairyCairoSpec.Trust.OsBatchFailure
import Std.Data.HashMap

/-! Check an explicit projection of both modular segments. The projection includes
each referenced word. No implicit defaults are used for absent memory. See
`tools/check_os_batch.py` for the PIE-to-address convention and invocation. -/

open HairyCairoSpec HairyCairoSpec.Trust.OsBatch
open HairyCairoSpec.Sierra (Heap)
open HairyCairoSpec.Sierra.Circuit (Layout Query)
open HairyCairoSpec.Trust.OsBatchVisit

private abbrev Cells := Std.HashMap Nat Felt

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "expected an unsigned decimal word")
  return n

private def runFile (path : String) : IO Unit := do
  let input ← IO.FS.Handle.mk path .read
  let [a,b,c,d] := (← input.getLine).trimAscii.toString.splitOn " "
    | throw (IO.userError "expected four segment endpoints")
  let lo ← nat a
  let hi ← nat b
  let first ← nat c
  let last ← nat d
  unless lo ≤ hi ∧ hi ≤ first ∧ first ≤ last ∧ last < 2^64 do
    throw (IO.userError "invalid, overlapping or unordered modular segments")
  let mut map : Cells := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [key,value] := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "expected address and word")
    let addr ← nat key
    let word ← nat value
    unless addr < 2^64 ∧ word < PRIME do throw (IO.userError "address or word out of range")
    if map.contains addr then throw (IO.userError "repeated address")
    map := map.insert addr (Felt.ofNat' word)
  unless hi-lo + (last-first) ≤ map.size do throw (IO.userError "missing header words")
  let heap : Heap := fun i => map[i]?
  unless check .add heap lo hi do throw (IO.userError "AddMod evidence failed")
  unless check .mul heap first last do throw (IO.userError "MulMod evidence failed")
  IO.println s!"Checked {(hi-lo)/7} AddMod and {(last-first)/7} MulMod rows in {map.size} observed cells."

-- The first header of this two-gate batch names the second gate past the
-- first header's stop. The first input uses two nonzero limbs.
private def sample (z w : Nat) : Heap :=
  let words : List Nat :=
    [17,0,0,0,20,14,2, 17,0,0,0,20,17,1,
     0,4,8, 8,4,12,
     14,1,0,0, 9,0,0,0, z,0,0,0, w,0,0,0]
  fun i => words[i]?.map Felt.ofNat'

private def controls (k : Family) (z w : Nat) : Bool :=
  let h := sample z w
  let replace := fun (a v : Nat) (i : Nat) => if i = a then some (Felt.ofNat' v) else h i
  checkAt k h 0 14 0 && checkAt k h 0 14 7 && !checkAt k h 0 14 1 && !checkAt k h 0 14 14 &&
    !check k h 0 7 && !check k h 0 13 &&
    (List.range 36).all (fun j => !check k (fun i => if i = j then none else h i) 0 14) &&
    [(0,0), (0,2^96), (4,21), (5,15), (6,0), (6,2^64), (6,3), (7,16),
     (11,21), (12,14), (13,2), (14,2^64), (16,4), (17,0),
     (20,2^96), (21,0), (28,z+1), (32,w+1), (35,2^96)].all
       (fun (addr,v) => !check k (replace addr v) 0 14)


-- One reduction modulo 17 followed by a doubling. The values are in a
-- different segment from the two one-row headers and the descriptor.
private def assigned (headers descriptor values : List Nat) (i : Nat) : Option Felt :=
  let cell := if i < 32 then headers[i]? else if i < 64 then descriptor[i-32]? else values[i-64]?
  cell.map Felt.ofNat'

private def accepted : Bool :=
  let l : Layout := { inputs := 1, adds := [⟨2,2,3⟩], muls := [⟨0,1,2⟩] }
  let q : Query := ⟨0,7,32,1,35,1,72,[17,0,0,0]⟩
  let a : Span := ⟨0,7,0,7⟩
  let b : Span := ⟨7,14,7,14⟩
  let h := assigned [17,0,0,0,64,32,1, 17,0,0,0,64,35,1]
    [8,8,12, 0,4,8] [1,0,0,0, 12,0,0,0, 12,0,0,0, 7,0,0,0]
  check .add h 0 7 && check .mul h 7 14 && records h a b l q q.nm &&
    !records h { a with last := 0 } b l q q.nm && !records h a { b with first := 8 } l q q.nm &&
    !records h a b { l with adds := [⟨2,2,0⟩] } q q.nm &&
    !records h a b l { q with tail := 76 } q.nm && !records h a b l q 2 &&
    ([0,4,7,11,13,32,35,37,64,65,66,67] : List Nat).all fun j =>
      !records (fun i => if i = j then none else h i) a b l q q.nm

-- Multiplication reduces the raw zero input. The requested inverse fails.
-- Nullifier one times the reduced zero points to the four fresh RC96 zeros.
private def rejected : Bool :=
  let l : Layout := { inputs := 1, muls := [⟨0,1,2⟩,⟨3,2,0⟩] }
  let q : Query := ⟨0,0,32,0,32,2,72,[17,0,0,0]⟩
  let b : Span := ⟨0,14,0,14⟩
  let v : Rejection := ⟨64,87,80,86,16,38,12,8,[1,0,0,0]⟩
  let h := assigned [17,0,0,0,64,32,1, 17,0,0,0,64,38,1]
    [0,4,8, 12,8,0, 12,8,16]
    [1,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0, 0,0,0,0,1,1,16]
  check .mul h 0 14 && records h ⟨0,0,0,0⟩ b l q 1 && reject h b l q 1 v &&
    !reject h { b with last := 7 } l q 1 v && !reject h b l q 2 v &&
    !reject h b l q 1 { v with last := 86 } && !reject h b l q 1 { v with left := 8 } &&
    !reject h b l q 1 { v with delta := 0 } &&
    !reject (fun i => if i = 76 then some 17 else h i) b l q 1 { v with limbs := q.m } &&
    ([7,8,9,10,11,12,13,35,36,37,38,39,40,76,77,78,79,80,81,82,83,84,85,86] : List Nat).all fun j =>
      !reject (fun i => if i = j then none else h i) b l q 1 v

/-- Check a modular projection or exercise positive and negative controls. -/
def main (args : List String) : IO Unit := do
  match args with
  | ["--self-test"] =>
    unless controls .add 7 16 && controls .mul 16 8 do
      throw (IO.userError "modular gate control failed")
    unless accepted && rejected do throw (IO.userError "circuit visit control failed")
    IO.println "AddMod and MulMod passed two-gate controls, including continuations beyond a header slice."
  | [path] => runFile path
  | _ => throw (IO.userError "usage: check_os_batch.lean (--self-test | projection.txt)")
