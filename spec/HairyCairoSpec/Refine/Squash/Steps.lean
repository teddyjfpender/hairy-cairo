import HairyCairoSpec.Refine.Squash.Body
import HairyCairoSpec.Sierra.Libfuncs.Squash
import HairyCairoSpec.Refine.Field

/-! # Word offsets, stack heights and costs of the individual blocks

Each row specializes one of the four transition rules. The proof still
checks each PC, stack height and cost by definitional equality against
the emitted instructions in the schedule.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm

namespace Layout

variable {w : Walk} {n a f : Nat} (h : Layout w)
include h

local macro "straightBlock " name:ident body:ident " pc " src:num " => " dst:num
    " ap " start:num " => " finish:num " fp " frame:num " steps " cost:num : command =>
  `(theorem $name (run : w.At n $src (a+$start) (f+$frame)) :
      ∃ m, n = m+$cost ∧ Facts w.mem a f $body ∧ w.At m $dst (a+$finish) (f+$frame) :=
    Walk.enter (h.atPC $src) run)

local macro "branchBlock " name:ident addr:term:max " pc " src:num " => " no:num " | " yes:num
    " ap " start:num " => " finish:num " fp " frame:num : command =>
  `(theorem $name (run : w.At n $src (a+$start) (f+$frame)) :
      ∃ m, n = m+1 ∧
        ((get w.mem $addr = 0 ∧ w.At m $no (a+$finish) (f+$frame)) ∨
         (get w.mem $addr ≠ 0 ∧ w.At m $yes (a+$finish) (f+$frame))) :=
    Walk.test (h.atPC $src) (by rw [h.size]; decide) run)

local macro "callBlock " name:ident " pc " src:num " => " dst:num " save " ret:num : command =>
  `(theorem $name (run : w.At n $src a f) :
      ∃ m, n = m+1 ∧ w.Saved (a+2) $ret f ∧ w.At m $dst (a+2) (a+2) :=
    Walk.push (h.atPC $src) (by rw [h.size]; decide) run)

local macro "jumpBlock " name:ident " pc " src:num " => " dst:num : command =>
  `(theorem $name (run : w.At n $src a f) :
      ∃ m, n = m+1 ∧ w.At m $dst a f :=
    Walk.go (h.atPC $src) (by rw [h.size]; decide) run)

callBlock call4 pc 4 => 8 save 6
jumpBlock jump6 pc 6 => 184
straightBlock move8 part8 pc 8 => 31 ap 6 => 19 fp 6 steps 19
callBlock call31 pc 31 => 46 save 33
straightBlock move33 part33 pc 33 => 45 ap 3 => 12 fp 6 steps 9
straightBlock move46 part46 pc 46 => 47 ap 5 => 6 fp 5 steps 1
branchBlock split49 (f+5) pc 49 => 51 | 55 ap 9 => 9 fp 5
straightBlock move51 part51 pc 51 => 54 ap 9 => 12 fp 5 steps 3
straightBlock move55 part55 pc 55 => 57 ap 9 => 10 fp 5 steps 1
branchBlock split57 (f+7) pc 57 => 59 | 64 ap 10 => 11 fp 5
straightBlock move59 part59 pc 59 => 62 ap 11 => 11 fp 5 steps 2
jumpBlock jump62 pc 62 => 65
straightBlock move64 part64 pc 64 => 65 ap 11 => 11 fp 5 steps 1
straightBlock move65 part65 pc 65 => 72 ap 11 => 17 fp 5 steps 6
callBlock call72 pc 72 => 76 save 74
straightBlock move74 part74 pc 74 => 75 ap 2 => 3 fp 5 steps 1
straightBlock move76 part76 pc 76 => 89 ap 9 => 18 fp 9 steps 10
branchBlock split89 (a+14) pc 89 => 91 | 104 ap 18 => 18 fp 9
straightBlock move91 part91 pc 91 => 102 ap 3 => 10 fp 9 steps 8
branchBlock split102 (a+6) pc 102 => 104 | 91 ap 10 => 10 fp 9
straightBlock move104 part104 pc 104 => 109 ap 3 => 5 fp 9 steps 5
branchBlock split109 (f+10) pc 109 => 111 | 116 ap 5 => 5 fp 9
straightBlock move111 part111 pc 111 => 115 ap 5 => 7 fp 9 steps 2
branchBlock split116 (f+6) pc 116 => 118 | 130 ap 5 => 5 fp 9
straightBlock move118 part118 pc 118 => 128 ap 5 => 12 fp 9 steps 8
jumpBlock jump128 pc 128 => 178
straightBlock move130 part130 pc 130 => 131 ap 5 => 6 fp 9 steps 1
branchBlock split131 (a+5) pc 131 => 133 | 135 ap 6 => 6 fp 9
straightBlock move133 part133 pc 133 => 135 ap 6 => 6 fp 9 steps 1
straightBlock move135 part135 pc 135 => 147 ap 6 => 16 fp 9 steps 10
branchBlock split147 (a+16) pc 147 => 149 | 159 ap 16 => 17 fp 9
straightBlock move149 part149 pc 149 => 157 ap 17 => 20 fp 9 steps 5
jumpBlock jump157 pc 157 => 172
branchBlock split159 (a+17) pc 159 => 161 | 169 ap 17 => 18 fp 9
straightBlock move161 part161 pc 161 => 167 ap 18 => 20 fp 9 steps 4
jumpBlock jump167 pc 167 => 172
straightBlock move169 part169 pc 169 => 172 ap 18 => 20 fp 9 steps 3
straightBlock move172 part172 pc 172 => 178 ap 20 => 25 fp 9 steps 5
straightBlock move178 part178 pc 178 => 181 ap 5 => 7 fp 9 steps 2
callBlock call181 pc 181 => 76 save 183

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
