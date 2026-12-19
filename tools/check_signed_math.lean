import HairyCairoSpec.Refine.MathSigned

/-! Check the arithmetic bridge on signed integer pairs using independent
piecewise results. Start the range-check pointer at -1 to exercise field wrap. -/
open HairyCairoSpec HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.MathUnsigned (Answer)
open HairyCairoSpec.Refine.MathSigned

private def rep (z : Int) : Felt :=
  Felt.ofNat' (if z < 0 then PRIME - z.natAbs else z.natAbs)

private def expect (label : String) (actual expected : Answer) : IO Unit := do
  if actual ≠ expected then
    throw (IO.userError s!"{label} gave {repr actual} instead of {repr expected}")

def main : IO Unit := do
  let p : Felt := rep (-1)
  let mut pairs := 0
  let mut count := 0
  for bits in [8,16,32,64,128] do
    let n : Nat := 2 ^ bits
    let half := n / 2
    let h : Int := half
    let inputs := if bits = 8 then (List.range 256).map fun (v : Nat) => (v : Int) - 128
                  else [-h,-h + 1,-h / 2,-1,0,1,h / 2,h - 2,h - 1]
    let cost := if bits = 128 then 1 else 2
    for a in inputs do
      let x := rep a
      unless asInt x = a do throw (IO.userError "signed roundtrip")
      for b in inputs do
        let y := rep b
        for sub in [false,true] do
          let z := if sub then a - b else a + b
          let (branch, value, rc) := if z < -h then (1,z + n,0) else
            if h ≤ z then (2,z - n,0) else (0,z,cost-1)
          let got := overflow sub h p x y
          expect "signed overflow" got ⟨branch, [[Felt.ofNat' rc],[rep value]]⟩
          count := count + 1
        let d := if a < b then a - b + n else a - b
        expect "difference" (diff n p x y) ⟨if a < b then 1 else 0, [[0],[rep d]]⟩
        count := count + 1
        if bits < 128 then
          expect "wide" (wide x y) ⟨0, [[rep (a * b)]]⟩
          count := count + 1
        pairs := pairs + 1
    for v in [0,1,half-1,half,half+1,n,2^128-1,2^128,PRIME/2,PRIME-half-1,PRIME-half,PRIME-half+1,PRIME-1] do
      let x := Felt.ofNat' v
      let want : Answer := if v < half || v ≥ PRIME - half then
        ⟨0, [[Felt.ofNat' (cost-1)], [x]]⟩ else ⟨1,[[2]]⟩
      expect "narrow" (fromField half cost p x) want
      count := count + 1
  unless pairs == 65860 && count == 263424 do throw (IO.userError "signed coverage changed")
  IO.println s!"{pairs} operand pairs, {count} exact answer checks including pointer wrap"
