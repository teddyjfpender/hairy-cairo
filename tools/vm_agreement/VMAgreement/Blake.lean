import HairyCairoSpec.Casm.Blake
import CairoVM.Execution.Blake.Compression
import Mathlib.Tactic.IntervalCases

/-!
# Blake2s compression

`Air.Step` takes the compression function from `Casm`, so the step comparison in the main build does not
test it. cairo-vm-lean has its own. They are equal.
-/

namespace VMAgreement.Blake

open HairyCairoSpec.Casm

open private rotr mix mixReference sigma round compressWith from CairoVM.Execution.Blake.Compression

/-- A vector of 32-bit words. -/
def words {n : Nat} (v : Vector UInt32 n) : Vector Blake.Word n := v.map UInt32.toBitVec

/-- One mixing step of cairo-vm-lean on four lanes. -/
def lane (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) : Vector UInt32 16 :=
  let (wa, wb, wc, wd) := mixReference v[a] v[b] v[c] v[d] x y
  (((v.set a wa).set b wb).set c wc).set d wd

theorem lane_eq (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) :
    words (lane v a b c d x y) = Blake.mix (words v) a b c d x.toBitVec y.toBitVec := by
  simp [words, lane, mixReference, Blake.mix, Vector.map_set, Vector.get]

/-- A round is eight mixing steps. The step stays abstract, so that no equation unfolds it. -/
theorem round_lanes (words : Vector UInt32 16 → HairyCairoSpec.Casm.Blake.Block)
    (g : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 × UInt32 × UInt32 × UInt32)
    (f : HairyCairoSpec.Casm.Blake.Block → Fin 16 → Fin 16 → Fin 16 → Fin 16 → UInt32 → UInt32 →
      HairyCairoSpec.Casm.Blake.Block)
    (step : ∀ (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32),
      words ((((v.set a (g v[a] v[b] v[c] v[d] x y).1).set b (g v[a] v[b] v[c] v[d] x y).2.1).set c
        (g v[a] v[b] v[c] v[d] x y).2.2.1).set d (g v[a] v[b] v[c] v[d] x y).2.2.2) =
          f (words v) a b c d x y)
    (m v : Vector UInt32 16) (s : Vector (Fin 16) 16) :
    words (round g m v s) =
      f (f (f (f (f (f (f (f (words v) 0 4 8 12 m[s[(0 : Fin 16)]] m[s[(1 : Fin 16)]])
        1 5 9 13 m[s[(2 : Fin 16)]] m[s[(3 : Fin 16)]])
        2 6 10 14 m[s[(4 : Fin 16)]] m[s[(5 : Fin 16)]])
        3 7 11 15 m[s[(6 : Fin 16)]] m[s[(7 : Fin 16)]])
        0 5 10 15 m[s[(8 : Fin 16)]] m[s[(9 : Fin 16)]])
        1 6 11 12 m[s[(10 : Fin 16)]] m[s[(11 : Fin 16)]])
        2 7 8 13 m[s[(12 : Fin 16)]] m[s[(13 : Fin 16)]])
        3 4 9 14 m[s[(14 : Fin 16)]] m[s[(15 : Fin 16)]] := by
  rw [← step, ← step, ← step, ← step, ← step, ← step, ← step, ← step]
  rfl

theorem round_eq (m v : Vector UInt32 16) (s : Vector (Fin 16) 16) :
    words (round mixReference m v s) = Blake.round (words m) (words v) s := by
  have get : ∀ i, (words m).get (s.get i) = (m[s[i]]).toBitVec := fun i => by
    simp [words, Vector.get]
  rw [round_lanes words mixReference (fun v a b c d x y => Blake.mix v a b c d x.toBitVec y.toBitVec)
    fun v a b c d x y => lane_eq v a b c d x y]
  unfold Blake.round
  simp only [get]

theorem rounds_eq (m : Vector UInt32 16) (ps : List (Vector (Fin 16) 16)) (v : Vector UInt32 16) :
    words (ps.foldl (round mixReference m) v) = ps.foldl (Blake.round (words m)) (words v) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons, List.foldl_cons, ih, round_eq]

theorem sigma_eq : sigma.toArray.toList = Blake.permutations := rfl

/-- The working vector before the first round. -/
theorem start_eq (h : Vector UInt32 8) (x y : UInt32) :
    words (h ++ #v[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      0x510E527F ^^^ x, 0x9B05688C, 0x1F83D9AB ^^^ y, 0x5BE0CD19] : Vector UInt32 16) =
    #v[(words h)[0], (words h)[1], (words h)[2], (words h)[3], (words h)[4], (words h)[5],
      (words h)[6], (words h)[7], 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f ^^^ x.toBitVec, 0x9b05688c, 0x1f83d9ab ^^^ y.toBitVec, 0x5be0cd19] := by
  apply Vector.ext
  intro i lt
  rw [words, Vector.getElem_map]
  interval_cases i <;>
    first
    | (rw [Vector.getElem_append_left (by decide)]; simp [words])
    | (rw [Vector.getElem_append_right (by decide) (by decide)]; rfl)

/-- **The two compression functions are equal.** -/
theorem compress_eq (h : Vector UInt32 8) (m : Vector UInt32 16) (t : UInt32) (last : Bool) :
    words (CairoVM.Execution.Blake.compress h m t last) =
      Blake.compress (words h) (words m) t.toBitVec last := by
  have flag : (if last then (0xffffffff : UInt32) else 0).toBitVec =
      (if last then (0xffffffff : HairyCairoSpec.Casm.Blake.Word) else 0) := by cases last <;> rfl
  have finish : ∀ v : Vector UInt32 16,
      words (Vector.ofFn fun j : Fin 8 => h[j] ^^^ v[j.val] ^^^ v[8 + j.val]) =
        Vector.ofFn fun j : Fin 8 => (words h).get j ^^^ (words v)[j.val] ^^^ (words v)[8 + j.val] := by
    intro v
    apply Vector.ext
    intro i lt
    simp [words, Vector.get]
  rw [CairoVM.Execution.Blake.compress_eq_spec]
  unfold CairoVM.Execution.Blake.compressionSpec compressWith Blake.compress
  dsimp only
  rw [finish, ← Array.foldl_toList, sigma_eq, rounds_eq, start_eq, flag]

end VMAgreement.Blake
