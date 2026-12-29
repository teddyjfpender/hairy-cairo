import HairyCairoSpec.Trust.OsBatch
import Std.Data.HashMap

/-! Check an explicit projection of both modular segments. The projection includes
each referenced word. No implicit defaults are used for absent memory. See
`tools/check_os_batch.py` for the PIE-to-address convention and invocation. -/

open HairyCairoSpec HairyCairoSpec.Trust.OsBatch
open HairyCairoSpec.Sierra (Heap)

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

def main (args : List String) : IO Unit := do
  match args with
  | ["--self-test"] =>
    unless controls .add 7 16 && controls .mul 16 8 do
      throw (IO.userError "modular gate control failed")
    IO.println "AddMod and MulMod passed two-gate controls, including continuations beyond a header slice."
  | [path] => runFile path
  | _ => throw (IO.userError "usage: check_os_batch.lean (--self-test | projection.txt)")
