import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Focused tests of Automatic.replay. The synthetic annotations isolate
each prefix check. The signed tests run actual compiled instructions in
a standalone frame with a RET at each exit. No full-program certificate
is asserted by these fragment tests. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker.V1.Automatic

-- The program pushes 42 and 13, then stops at RET. Several synthetic
-- statements may label the same PC, including the terminal one.
private def synthetic (rows : List (Nat × Compiled)) : Annot where
  n := rows.length + 1
  pcOf i := if i == rows.length then 4 else (rows[i]?.map Prod.fst).getD 5
  stmt i := if i == rows.length then some (.ret []) else none
  words := []
  env _ := none
  comp i := rows[i]?.map Prod.snd

private def atPc (pc : Nat) (off : Int) (k : Nat := 1) (uses : Nat := 2) : Nat × Compiled :=
  (pc, ⟨[], [], uses, some (⟨.ap, off⟩, k)⟩)

private def probe (rows : List (Nat × Compiled)) (image : Array Felt)
    (floor : Nat := 11) (count : Nat := 2) (start : Registers := ⟨1,9,9⟩) : Bool :=
  (replay (synthetic rows) image 9 floor count start).isSome

private def checkPrefixes : IO Unit := do
  let push := Felt.ofNat' 5189976364521848832
  let ret := Felt.ofNat' 2345108766317314046
  let high := Felt.ofNat' (2^128)
  -- The AP-relative references at the three boundaries all read [6].
  -- Range cells occupy [11,14). The first one belongs to the offset k.
  let good : Array Felt := #[0, push, 42, push, 13, ret, 11,11,11,42,13,0,Felt.ofNat' (2^128-1),1]
  let bad := good.set! 13 high
  let first := atPc 0 (-3)
  let middle := atPc 2 (-4)
  let last := atPc 4 (-5)
  let rows := [first,middle,last]
  let small := atPc 0 (-3) 0 1
  let controls : List (String × Bool) := [
    ("non-RC", probe [] good),
    ("no base, no uses", probe [(0, ⟨[],[],0,none⟩)] good),
    ("exact end, max value", probe rows good),
    ("valid shared PC", probe [small,first,middle,last] good),
    ("unreached PC", probe [atPc 1 (-99)] bad),
    ("zero steps at RET", probe [last] good 11 0 ⟨5,11,9⟩),
    ("bad state still has valid instructions", probe [] bad),
    ("base absent", !(probe [(0, ⟨[],[],1,none⟩)] good)),
    ("first", !(probe [first] bad)),
    ("middle", !(probe [small,middle] bad)),
    ("final", !(probe [small,last] bad)),
    ("zero steps at bad RET", !(probe [last] bad 11 0 ⟨5,11,9⟩)),
    ("second obligation at shared PC", !(probe [small,first] bad)),
    ("first obligation at shared PC", !(probe [first,small] bad)),
    ("oversized cell within offset prefix", !(probe [middle] (good.set! 11 high))),
    ("offset only, even without new consumption", !(probe [atPc 0 (-3) 3 0] bad)),
    ("source underflow", !(probe [atPc 0 (-10)] good)),
    ("source is sentinel 0", !(probe [atPc 0 (-9)] (good.set! 0 11))),
    ("source beyond image", !(probe [atPc 0 5] good)),
    ("RC base 0", !(probe rows (good.set! 6 0))),
    ("base below RC segment", !(probe rows (good.set! 6 10))),
    ("base outside image", !(probe rows (good.set! 6 14))),
    ("base wraps in a field", !(probe rows (good.set! 6 (Felt.ofInt (-1))))),
    ("truncated image", !(probe rows (good.extract 0 13))),
    ("huge k", !(probe [atPc 0 (-3) (2^220) 3] good)),
    ("huge count", !(probe [atPc 0 (-3) 0 (2^220)] good)),
    ("initial AP overlaps", !(probe [] good 8)),
    ("intermediate AP overlaps", !(probe [] good 9)),
    ("final AP overlaps", !(probe [] good 10)),
    ("RC start past supplied image", !(probe [] good 15)),
    ("incorrect step count", !(probe rows good 11 1)),
    ("wrong value for first push", !(probe [] (good.set! 9 41)))]
  for (name,ok) in controls do
    unless ok do throw (IO.userError name)
  IO.println s!"Passed {controls.length} prefix and range checks."

-- Run the lowering with the range annotation present or intentionally
-- erased, holding the instructions, registers and memory image fixed.
private def fragment (c : Compiled) (rc : Bool) : Annot where
  n := 3
  pcOf i := [0,c.size,40,41][i]?.getD 41
  stmt i := if i == 0 then none else some (.ret [])
  words := []
  env _ := none
  comp i := if i == 0 && rc then some c else none

private def put (image : Array Felt) (base : Nat) (xs : List Felt) : Array Felt :=
  Id.run do
    let mut a := image
    for x in xs, i in [base:base+xs.length] do a := a.set! i x
    return a

-- Produce a candidate image for either branch at *any* x. On the wrong
-- branch the field equations still hold, but a range cell exceeds its bound.
private def witness (image : Array Felt) (bits : Nat) (x : Felt) (accept : Bool) : Array Felt :=
  let len := 2^bits
  let h := 2^(bits-1)
  if accept then
    let lo := x + Felt.ofNat' h
    let hi := x + Felt.ofNat' (2^128 - h)
    let body := if bits == 128 then [lo] else [lo,hi]
    put (put image 67 (1 :: body)) 128 body
  else
    let m := 2^128 - 2
    let v := (x - Felt.ofNat' h).val
    let q := (PRIME - len) / m
    let z := min m (v/q)
    let y := v - z*q
    let b := y + (2^128 - ((PRIME - len) % m))
    let guard := Felt.ofNat' z - Felt.ofNat' (2^128 - 1)
    let stack := [0, Felt.ofNat' v, Felt.ofNat' z, Felt.ofNat' y,
      Felt.ofNat' (z*q), Felt.ofNat' b, guard]
    put (put image 67 stack) 128 [Felt.ofNat' y, Felt.ofNat' b, Felt.ofNat' z]

private def checkSigned (bits : Nat) (a : Int) (accept : Bool) : IO Unit := do
  let tag := s!"i{bits}({a})"
  let some c := narrowIntervalImpl (2^(bits-1)) (2^bits) 40 LocalWitness.unary
    | throw (IO.userError s!"{tag} failed to lower")
  let x := Felt.ofInt a
  let ret := retInstr.words.map Felt.ofInt
  let image := put (Array.replicate 131 0) 1 ((wordsOf c.code).map Felt.ofInt)
  let image := put (put (put image 41 ret) (1+c.size) ret) 64 [128,x]
  let run := fun arm img rc floor =>
    let n := if arm then (if bits == 128 then 3 else 5) else 10
    replay (fragment c rc) img 64 floor n ⟨1,67,64⟩
  let good := witness image bits x accept
  let some ⟨t, _⟩ := run accept good true 128
    | throw (IO.userError s!"{tag} valid path rejected")
  unless t.pc == (if accept then 1+c.size else 41) && t.fp == 64 &&
      t.ap == (if accept then (if bits == 128 then 69 else 70) else 74) do
    throw (IO.userError s!"{tag} wrong final registers")
  let challenge := fun name arm img floor => do
    unless (run arm img false floor).isSome && (run arm img true floor).isNone do
      throw (IO.userError s!"{tag} range obligation did not isolate {name}")
  challenge "opposite branch" (!accept) (witness image bits x (!accept)) 128
  challenge "reserved floor" accept good 129
  if accept then
    -- Success consumes one or two cells, but the annotation requires
    -- the entire prefix up to the three-cell maximum over both arms.
    challenge "high third cell" accept (good.set! 130 (Felt.ofNat' (2^128))) 128
    challenge "missing third cell" accept (good.extract 0 130) 128

/-- Run the prefix controls and both branches at each signed width. -/
def main : IO Unit := do
  checkPrefixes
  for bits in [8,16,32,64,128] do
    let h := (2^(bits-1) : Int)
    for x in [-h, -1, 0, h-1] do checkSigned bits x true
    for x in [-h-1, h, h+1, (PRIME/2 : Nat)] do checkSigned bits x false
  IO.println "Checked 40 signed narrowing paths and rejected 120 mutations with valid raw steps."
