import HairyCairoSpec.Refine.Squash.Body
import HairyCairoSpec.Sierra.Libfuncs.Squash
import HairyCairoSpec.Refine.Field

/-! # Word offsets, stack heights and costs of the individual blocks

Each transition is a specialization of the general rule for the
corresponding instruction sequence. The displayed PCs and heights are
checked by definitional equality with the emitted block.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm

namespace Layout

variable {w : Walk} {n a f : Nat}

theorem move8 (h : Layout w) (run : w.At n 8 (a+6) (f+6)) :
    ∃ m, n = m+19 ∧ Facts w.mem a f part8 ∧ w.At m 31 (a+19) (f+6) :=
  Walk.enter (h.atPC 8) run

theorem move33 (h : Layout w) (run : w.At n 33 (a+3) (f+6)) :
    ∃ m, n = m+9 ∧ Facts w.mem a f part33 ∧ w.At m 45 (a+12) (f+6) :=
  Walk.enter (h.atPC 33) run

theorem move46 (h : Layout w) (run : w.At n 46 (a+5) (f+5)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part46 ∧ w.At m 47 (a+6) (f+5) :=
  Walk.enter (h.atPC 46) run

theorem split49 (h : Layout w) (run : w.At n 49 (a+9) (f+5)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (f+5) = 0 ∧ w.At m 51 (a+9) (f+5)) ∨
       (get w.mem (f+5) ≠ 0 ∧ w.At m 55 (a+9) (f+5))) :=
  Walk.test (h.atPC 49) (by rw [h.size]; decide) run

theorem move51 (h : Layout w) (run : w.At n 51 (a+9) (f+5)) :
    ∃ m, n = m+3 ∧ Facts w.mem a f part51 ∧ w.At m 54 (a+12) (f+5) :=
  Walk.enter (h.atPC 51) run

theorem move55 (h : Layout w) (run : w.At n 55 (a+9) (f+5)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part55 ∧ w.At m 57 (a+10) (f+5) :=
  Walk.enter (h.atPC 55) run

theorem split57 (h : Layout w) (run : w.At n 57 (a+10) (f+5)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (f+7) = 0 ∧ w.At m 59 (a+11) (f+5)) ∨
       (get w.mem (f+7) ≠ 0 ∧ w.At m 64 (a+11) (f+5))) :=
  Walk.test (h.atPC 57) (by rw [h.size]; decide) run

theorem move59 (h : Layout w) (run : w.At n 59 (a+11) (f+5)) :
    ∃ m, n = m+2 ∧ Facts w.mem a f part59 ∧ w.At m 62 (a+11) (f+5) :=
  Walk.enter (h.atPC 59) run

theorem move64 (h : Layout w) (run : w.At n 64 (a+11) (f+5)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part64 ∧ w.At m 65 (a+11) (f+5) :=
  Walk.enter (h.atPC 64) run

theorem move65 (h : Layout w) (run : w.At n 65 (a+11) (f+5)) :
    ∃ m, n = m+6 ∧ Facts w.mem a f part65 ∧ w.At m 72 (a+17) (f+5) :=
  Walk.enter (h.atPC 65) run

theorem move74 (h : Layout w) (run : w.At n 74 (a+2) (f+5)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part74 ∧ w.At m 75 (a+3) (f+5) :=
  Walk.enter (h.atPC 74) run

theorem move76 (h : Layout w) (run : w.At n 76 (a+9) (f+9)) :
    ∃ m, n = m+10 ∧ Facts w.mem a f part76 ∧ w.At m 89 (a+18) (f+9) :=
  Walk.enter (h.atPC 76) run

theorem split89 (h : Layout w) (run : w.At n 89 (a+18) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (a+14) = 0 ∧ w.At m 91 (a+18) (f+9)) ∨
       (get w.mem (a+14) ≠ 0 ∧ w.At m 104 (a+18) (f+9))) :=
  Walk.test (h.atPC 89) (by rw [h.size]; decide) run

theorem move91 (h : Layout w) (run : w.At n 91 (a+3) (f+9)) :
    ∃ m, n = m+8 ∧ Facts w.mem a f part91 ∧ w.At m 102 (a+10) (f+9) :=
  Walk.enter (h.atPC 91) run

theorem split102 (h : Layout w) (run : w.At n 102 (a+10) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (a+6) = 0 ∧ w.At m 104 (a+10) (f+9)) ∨
       (get w.mem (a+6) ≠ 0 ∧ w.At m 91 (a+10) (f+9))) :=
  Walk.test (h.atPC 102) (by rw [h.size]; decide) run

theorem move104 (h : Layout w) (run : w.At n 104 (a+3) (f+9)) :
    ∃ m, n = m+5 ∧ Facts w.mem a f part104 ∧ w.At m 109 (a+5) (f+9) :=
  Walk.enter (h.atPC 104) run

theorem split109 (h : Layout w) (run : w.At n 109 (a+5) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (f+10) = 0 ∧ w.At m 111 (a+5) (f+9)) ∨
       (get w.mem (f+10) ≠ 0 ∧ w.At m 116 (a+5) (f+9))) :=
  Walk.test (h.atPC 109) (by rw [h.size]; decide) run

theorem move111 (h : Layout w) (run : w.At n 111 (a+5) (f+9)) :
    ∃ m, n = m+2 ∧ Facts w.mem a f part111 ∧ w.At m 115 (a+7) (f+9) :=
  Walk.enter (h.atPC 111) run

theorem split116 (h : Layout w) (run : w.At n 116 (a+5) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (f+6) = 0 ∧ w.At m 118 (a+5) (f+9)) ∨
       (get w.mem (f+6) ≠ 0 ∧ w.At m 130 (a+5) (f+9))) :=
  Walk.test (h.atPC 116) (by rw [h.size]; decide) run

theorem move118 (h : Layout w) (run : w.At n 118 (a+5) (f+9)) :
    ∃ m, n = m+8 ∧ Facts w.mem a f part118 ∧ w.At m 128 (a+12) (f+9) :=
  Walk.enter (h.atPC 118) run

theorem move130 (h : Layout w) (run : w.At n 130 (a+5) (f+9)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part130 ∧ w.At m 131 (a+6) (f+9) :=
  Walk.enter (h.atPC 130) run

theorem split131 (h : Layout w) (run : w.At n 131 (a+6) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (a+5) = 0 ∧ w.At m 133 (a+6) (f+9)) ∨
       (get w.mem (a+5) ≠ 0 ∧ w.At m 135 (a+6) (f+9))) :=
  Walk.test (h.atPC 131) (by rw [h.size]; decide) run

theorem move133 (h : Layout w) (run : w.At n 133 (a+6) (f+9)) :
    ∃ m, n = m+1 ∧ Facts w.mem a f part133 ∧ w.At m 135 (a+6) (f+9) :=
  Walk.enter (h.atPC 133) run

theorem move135 (h : Layout w) (run : w.At n 135 (a+6) (f+9)) :
    ∃ m, n = m+10 ∧ Facts w.mem a f part135 ∧ w.At m 147 (a+16) (f+9) :=
  Walk.enter (h.atPC 135) run

theorem split147 (h : Layout w) (run : w.At n 147 (a+16) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (a+16) = 0 ∧ w.At m 149 (a+17) (f+9)) ∨
       (get w.mem (a+16) ≠ 0 ∧ w.At m 159 (a+17) (f+9))) :=
  Walk.test (h.atPC 147) (by rw [h.size]; decide) run

theorem move149 (h : Layout w) (run : w.At n 149 (a+17) (f+9)) :
    ∃ m, n = m+5 ∧ Facts w.mem a f part149 ∧ w.At m 157 (a+20) (f+9) :=
  Walk.enter (h.atPC 149) run

theorem split159 (h : Layout w) (run : w.At n 159 (a+17) (f+9)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (a+17) = 0 ∧ w.At m 161 (a+18) (f+9)) ∨
       (get w.mem (a+17) ≠ 0 ∧ w.At m 169 (a+18) (f+9))) :=
  Walk.test (h.atPC 159) (by rw [h.size]; decide) run

theorem move161 (h : Layout w) (run : w.At n 161 (a+18) (f+9)) :
    ∃ m, n = m+4 ∧ Facts w.mem a f part161 ∧ w.At m 167 (a+20) (f+9) :=
  Walk.enter (h.atPC 161) run

theorem move169 (h : Layout w) (run : w.At n 169 (a+18) (f+9)) :
    ∃ m, n = m+3 ∧ Facts w.mem a f part169 ∧ w.At m 172 (a+20) (f+9) :=
  Walk.enter (h.atPC 169) run

theorem move172 (h : Layout w) (run : w.At n 172 (a+20) (f+9)) :
    ∃ m, n = m+5 ∧ Facts w.mem a f part172 ∧ w.At m 178 (a+25) (f+9) :=
  Walk.enter (h.atPC 172) run

theorem move178 (h : Layout w) (run : w.At n 178 (a+5) (f+9)) :
    ∃ m, n = m+2 ∧ Facts w.mem a f part178 ∧ w.At m 181 (a+7) (f+9) :=
  Walk.enter (h.atPC 178) run

theorem call4 (h : Layout w) (run : w.At n 4 a f) :
    ∃ m, n = m+1 ∧ w.Saved (a+2) 6 f ∧ w.At m 8 (a+2) (a+2) :=
  Walk.push (h.atPC 4) (by rw [h.size]; decide) run

theorem jump6 (h : Layout w) (run : w.At n 6 a f) :
    ∃ m, n = m+1 ∧ w.At m 184 a f :=
  Walk.go (h.atPC 6) (by rw [h.size]; decide) run

theorem call31 (h : Layout w) (run : w.At n 31 a f) :
    ∃ m, n = m+1 ∧ w.Saved (a+2) 33 f ∧ w.At m 46 (a+2) (a+2) :=
  Walk.push (h.atPC 31) (by rw [h.size]; decide) run

theorem jump62 (h : Layout w) (run : w.At n 62 a f) :
    ∃ m, n = m+1 ∧ w.At m 65 a f :=
  Walk.go (h.atPC 62) (by rw [h.size]; decide) run

theorem call72 (h : Layout w) (run : w.At n 72 a f) :
    ∃ m, n = m+1 ∧ w.Saved (a+2) 74 f ∧ w.At m 76 (a+2) (a+2) :=
  Walk.push (h.atPC 72) (by rw [h.size]; decide) run

theorem jump128 (h : Layout w) (run : w.At n 128 a f) :
    ∃ m, n = m+1 ∧ w.At m 178 a f :=
  Walk.go (h.atPC 128) (by rw [h.size]; decide) run

theorem jump157 (h : Layout w) (run : w.At n 157 a f) :
    ∃ m, n = m+1 ∧ w.At m 172 a f :=
  Walk.go (h.atPC 157) (by rw [h.size]; decide) run

theorem jump167 (h : Layout w) (run : w.At n 167 a f) :
    ∃ m, n = m+1 ∧ w.At m 172 a f :=
  Walk.go (h.atPC 167) (by rw [h.size]; decide) run

theorem call181 (h : Layout w) (run : w.At n 181 a f) :
    ∃ m, n = m+1 ∧ w.Saved (a+2) 183 f ∧ w.At m 76 (a+2) (a+2) :=
  Walk.push (h.atPC 181) (by rw [h.size]; decide) run

end Layout

theorem int0 : Felt.ofInt 0 = 0 := by decide
theorem int1 : Felt.ofInt 1 = 1 := by decide
theorem int2 : Felt.ofInt 2 = 2 := by decide
theorem int3 : Felt.ofInt 3 = 3 := by decide
theorem int5 : Felt.ofInt 5 = 5 := by decide
theorem neg1 : Felt.ofInt (-1) = -1 := by decide

theorem nat0 : Felt.ofNat' 0 = 0 := by decide
theorem nat1 : Felt.ofNat' 1 = 1 := by decide

theorem natAdd (a b : Nat) : Felt.ofNat' (a+b) = Felt.ofNat' a + Felt.ofNat' b := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod]

theorem Walk.atGet {w : Walk} {i : Nat} {x : Felt} (eq : x = get w.mem i) :
    w.mem i = some x := eq ▸ w.read i

end HairyCairoSpec.Refine.Squash
