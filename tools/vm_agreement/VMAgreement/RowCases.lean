import VMAgreement.Rows

/-!
# The premises of `Rows` can hold, and `ext` alone is not enough

Rows for a packed addition and for both Blake2s instructions, from raw columns. The kernel evaluates the
constraints. The lookup tables are made for the rows. They are not a committed trace with a balance.

`wrapped_row` is an accepted row that `Step.ext` misses.
-/

namespace VMAgreement.Rows.Cases

open HairyCairoSpec
open CairoVM.Refinement.Air

private instance : Fact Stwo.P.Prime := ⟨m31_prime⟩

/-- Addresses and values. -/
abbrev Cells := List (Nat × Nat)

/-- The value at an address. -/
def look (cs : Cells) (n : Nat) : Option Nat := cs.lookup n

theorem mem_of_look {cs : Cells} {n v : Nat} (h : look cs n = some v) : (n, v) ∈ cs := by
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- The listed cells. Every other cell holds `2^200`, which is not a packed element. -/
def memOf (cs : Cells) (x : Felt252) : Felt252 :=
  (((look cs (ZMod.val (n := Felt252Prime) x)).getD (2 ^ 200) : Nat) : ZMod Felt252Prime)

/-- Nine bits of a value, from position `9 * i`. -/
def chunk (v i : Nat) : Nat := v >>> (9 * i) &&& 511

/-- A value as a word of the memory table. -/
def dig (v : Nat) : Felt252Words := fun i => (chunk v i : K)

/-- Each chunk is the difference of two consecutive remainders, so the sum telescopes. -/
theorem chunk_sum (v n : Nat) : ∑ i : Fin n, chunk v i * 2^(9 * i.val) = v % 2^(9 * n) := by
  have next (i : Nat) : v % 2^(9 * (i + 1)) = v % 2^(9 * i) + chunk v i * 2^(9 * i) := by
    rw [chunk, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 9, Nat.mul_succ, pow_add,
      Nat.mod_mul, Nat.mul_comm (2^(9 * i))]
  rw [Fin.sum_univ_eq_sum_range fun i => chunk v i * 2^(9 * i),
    Finset.sum_congr rfl fun i _ => (Nat.sub_eq_of_eq_add' (next i)).symm,
    Finset.sum_range_tsub (f := fun i => v % 2^(9 * i))
      (monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans_eq (next i).symm)]
  simp [Nat.mod_one]

theorem dig_range (v : Nat) : Felt252Nats.IsRangeChecked (fun i => chunk v i) (dig v) :=
  fun _ => ⟨rfl, Nat.and_lt_two_pow (n := 9) _ (by decide)⟩

/-- Lookup tables that hold exactly the listed cells. -/
def tablesOf (cs : Cells) (small : ∀ c ∈ cs, c.2 < 2^252) (_ : ∀ c ∈ cs, c.1 ≤ 2^29) :
    RangeCheck.Tables (memOf cs) where
  idAt a := (look cs a.val).map fun _ => a
  bigAt a := (look cs a.val).map dig
  rangeChecked _ _ h := (Option.map_eq_some_iff.mp h).elim fun v hv => ⟨_, hv.2 ▸ dig_range v⟩
  memory a _ _ ha hw := by
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [hv] at hw
    obtain rfl := Option.some.inj hw
    have lt := small _ (mem_of_look hv)
    rw [Felt252Nats.eval_Felt252Words_eq (dig_range v), ← Felt252Nats.cast_eval_nat]
    have sum : Felt252Nats.eval_nat (fun i => chunk v i) = v := by
      unfold Felt252Nats.eval_nat
      have := chunk_sum v 28
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le lt (by decide))] at this
      exact this
    rw [sum]
    have av : ZMod.val (n := Felt252Prime) ((a.val : Nat) : ZMod Felt252Prime) = a.val := by
      have := ZMod.val_lt a
      exact ZMod.val_natCast_of_lt (lt_trans this (by decide))
    show (((look cs _).getD _ : Nat) : ZMod Felt252Prime) = _
    rw [show look cs (ZMod.val (n := Felt252Prime) ((a.val : Nat) : ZMod Felt252Prime)) = some v by
      rw [av]; exact hv]
    rfl

theorem dom_of (cs small addr) : Dom (QM31.Tables.ofResolved (tablesOf cs small addr)) := by
  intro a id h
  obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp h
  exact addr _ (mem_of_look hv)

/-! ## A packed addition

`[fp + 105] = [fp + 105] + [fp + 105]` over packed elements, with `ap++`. -/

/-- The instruction. -/
def word : Nat := 32873 * (1 + 2^16 + 2^32) + 43 * 2^48 + 288 * 2^54 + 3 * 2^63

/-- The instruction at address 1, and zero at 100 and 125. -/
def cells : Cells := [(1, word), (100, 0), (125, 0)]

/-- Their tables. -/
def tabs := tablesOf cells (by decide) (by decide)

/-- An operand of the row: the packed element zero. -/
def operand (id : Nat) : List Nat := id :: (List.replicate 16 0 ++ [133837754, 133837754])

/-- The raw columns, for a frame pointer and the address that it leads to. -/
def cols (fp id : Nat) : Array Nat :=
  ([1, 1, 200, fp, 32873, 32873, 32873, 1, 1, 0, 1, 1, 1, fp, fp, fp] ++ operand id ++ operand id ++
    operand id).toArray

/-- The decoding of the instruction. -/
def find (pc : K) : Option VerifyInstruction.Row :=
  if pc = 1 then some ⟨1, ⟨32873, 32873, 32873, 344, 288, 3⟩, 105, 64, 1, 26, 16, 9, 6, 4, 1⟩ else none

set_option maxRecDepth 100000 in
open QM31OpcodeExecution in
/-- With `fp = 20` the row is accepted. -/
theorem good_row : check (cols 20 125) (QM31.Tables.ofResolved tabs) find ⟨1, 200, 20⟩ ⟨2, 201, 20⟩ =
    true := by
  decide +kernel

/-- **The premises of `packed_check` hold together**, with narrow registers. -/
theorem good_step : Air.Step (memOf cells) (lift up ⟨1, 200, 20⟩) (lift up ⟨2, 201, 20⟩) ∧
    (lift up ⟨1, 200, 20⟩).Narrow :=
  ⟨packed_check lifts_up good_row (dom_of _ _ _), by decide +kernel⟩

/-- Six below `2^31`. -/
def wrapped : RegisterState K := ⟨1, 200, 2147483642⟩

set_option maxRecDepth 100000 in
open QM31OpcodeExecution in
/-- With `fp` five below the modulus the row is accepted too. `[fp + 105]` is then cell 100. -/
theorem wrapped_row : check (cols 2147483642 100) (QM31.Tables.ofResolved tabs) find
    wrapped ⟨2, 201, 2147483642⟩ = true := by
  decide +kernel

/-- **`ext` alone is too strict.** The same word and registers do not satisfy its assertion, because it reads
the cell `2^31 + 99`. Without `Step.wide` the accepted row would not be a step. -/
theorem wrapped_not_ext {i : Casm.Instruction}
    (dec : Casm.decode (show Fe from memOf cells (lift up wrapped).pc).val = some i) :
    ¬ Air.Extension (memOf cells) i (lift up wrapped) := by
  have at_ : (show Fe from memOf cells (lift up wrapped).pc).val = word := by decide +kernel
  rw [at_, show Casm.decode word = some ⟨⟨32873⟩, ⟨32873⟩, ⟨32873⟩, .fp, .fp, .fp, .add, .regular, .add1,
    .assertEq, .qm31⟩ by decide] at dec
  obtain rfl := Option.some.inj dec
  rintro ⟨-, -, a, b, ha, -⟩
  have big : (show Fe from Air.Memory.at (memOf cells) ((lift up wrapped).base .fp) ⟨32873⟩).val =
      2 ^ 200 := by
    unfold Air.Memory.at
    decide +kernel
  have eq : a.pack.val = 2 ^ 200 := by rw [← big]; exact congrArg _ ha.symm
  rw [VMAgreement.Packed.pack_eq] at eq
  have small := CairoVM.Execution.QM31.number_lt (VMAgreement.Packed.element a)
  change CairoVM.Execution.QM31.number _ = _ at eq
  omega

/-- It is one because of `wide`. -/
theorem wrapped_step : Air.Step (memOf cells) (lift up wrapped) (lift up ⟨2, 201, 2147483642⟩) :=
  packed_check lifts_up wrapped_row (dom_of _ _ _)

/-! ## Blake2s

`[ap]`, `[fp + 101]` and `[fp + 102]` point to the output, the state and the message. All inputs are zero. -/

open CairoVM.Refinement.Air.Blake CairoVM.Refinement.Air.BlakeOpcodeExecution

/-- The sixteen working words. -/
abbrev BSt := CairoVM.Refinement.Air.Blake.State

/-- The reads of a zero word. -/
theorem small (a : K) : let w : WordRead := ⟨a, 0, 0, 0⟩
    some (List.replicate 28 0) = some (w.digits 0) ∧ w.low7.val < 128 ∧ (w.mid2 0).val < 4 ∧ w.high5.val < 32 ∧
      (w.d0 0).val < 512 ∧ w.d2.val < 512 := by
  have h : let w : WordRead := ⟨0, 0, 0, 0⟩
    some (List.replicate 28 0) = some (w.digits 0) ∧ w.low7.val < 128 ∧ (w.mid2 0).val < 4 ∧ w.high5.val < 32 ∧
      (w.d0 0).val < 512 ∧ w.d2.val < 512 := by decide +kernel
  exact h

theorem carry_of {x y z s k : Nat} (e : x + y + z = s + 65536 * k) :
    ((x : K) + y + z - s) * (65536 : K)⁻¹ = k := by
  rw [inverse_radix]
  have : ((x + y + z : Nat) : K) = ((s + 65536 * k : Nat) : K) := by rw [e]
  push_cast at this
  have two : (65536 : K) * 32768 = 1 := by decide
  linear_combination 32768 * this + (k : K) * two

theorem gate_of {k : Nat} (h : k < 3) : CarryGate (k : K) := by
  interval_cases k <;> unfold CarryGate <;> decide

/-- The addition gates accept every correct sum. -/
theorem sum_complete (a b c : UInt32) : SumGates a b c (a + b + c) := by
  have ha : a.toNat < 4294967296 := a.toNat_lt_size
  have hb : b.toNat < 4294967296 := b.toNat_lt_size
  have hc : c.toNat < 4294967296 := c.toNat_lt_size
  have hs : (a + b + c).toNat = (a.toNat + b.toNat + c.toNat) % 4294967296 := by
    simp [UInt32.toNat_add]
  let k := (low a + low b + low c) / 65536
  let l := (high a + high b + high c + k) / 65536
  have kl : k < 3 := by unfold k low; omega
  have ll : l < 3 := by unfold l high; omega
  have e1 : low a + low b + low c = low (a + b + c) + 65536 * k := by unfold k low; omega
  have e2 : high a + high b + (high c + k) = high (a + b + c) + 65536 * l := by unfold l k high low; omega
  have c1 : lowCarry a b c (a + b + c) = (k : K) := carry_of e1
  have c2 : highCarry a b c (a + b + c) = (l : K) := by
    unfold highCarry; rw [c1]; have := carry_of e2; push_cast at this ⊢; rw [← this]; ring
  exact ⟨c1 ▸ gate_of kl, c2 ▸ gate_of ll⟩

theorem turned (r : Rotation) (a b : UInt32) : XorRot r a b ⟨r.assemble a.toBitVec b.toBitVec⟩ := rfl

/-- Every mixing step has a witness: the sums and rotations that the relation itself names. -/
theorem g_complete (a b c d x y : UInt32) : ∃ out, GUse a b c d x y out :=
  ⟨⟨_, _, _, _⟩, _, _, _, _, sum_complete .., turned .., sum_complete .., turned .., sum_complete ..,
    turned .., sum_complete .., turned ..⟩

theorem path_complete (m : CairoVM.Execution.Blake.Message) (s : Order) (ps : List Indices) (v : BSt) :
    Path (GroupUse m s) v ps (ps.foldl (mixGroup m s) v) := by
  induction ps generalizing v with
  | nil => exact .nil v
  | cons p ps ih =>
    exact .cons ((g_complete ..).imp fun _ use => ⟨use, use.result ▸ rfl⟩) (ih _)

/-- So every round is accepted. -/
theorem round_complete (m) (s : Order) (v : BSt) : RoundUse m v s (round m v s) := path_complete m s groups v

/-- The message. -/
def zero : CairoVM.Execution.Blake.Message := Vector.replicate 16 0

/-- The words after `i` rounds. -/
def st (last : Bool) (i : Nat) : BSt :=
  (schedule.toArray.toList.take i).foldl (round zero) (initial (Vector.replicate 8 0) 0 last)

/-- The ten rounds. -/
def wit (last : Bool) : RoundWitness where
  states i := st last i.val
  rounds i := ⟨7, i.val, 7, i.val + 1, 300, 300, st last i.val, st last (i.val + 1), schedule[i], zero,
    fun j => ⟨300 + (schedule[i][j].val : K), 0, 0, 0⟩⟩

theorem linked_steps (last : Bool) (i : Fin 10) :
    st last (i.val + 1) = round zero (st last i.val) schedule[i] := by
  revert last i; decide +kernel

theorem zero_read {t : QM31.Tables} {a : K} {s : Order} {j : Fin 16} (id : t.addressToId a = some a)
    (digits : t.idToDigits a = some (List.replicate 28 0)) :
    WordRead.Accepts ⟨a, 0, 0, 0⟩ t a (zero[s[j]]) := by
  rw [show ∀ k : Fin 16, zero[k] = 0 by decide]
  exact ⟨id, digits.trans (small _).1, (small _).2.1, (small _).2.2.1, (small _).2.2.2.1,
    (small _).2.2.2.2.1, (small _).2.2.2.2.2⟩

/-- The raw columns for an ordinary block. -/
def blockCols : Array Nat := #[
  1, 1, 200, 20, 32868, 32869, 32870, 1, 1, 1, 1, 1, 20, 121, 300, 0, 0, 0, 0, 20, 122, 300, 0,
  0, 0, 0, 200, 400, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, 301,
  0, 0, 0, 0, 0, 302, 0, 0, 0, 0, 0, 303, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 305, 0, 0, 0, 0, 0,
  306, 0, 0, 0, 0, 0, 307, 0, 0, 127, 82, 14, 81, 49532, 33046, 47598, 51154, 24020, 2902, 4645,
  6341, 52406, 43812, 2634, 9381, 42317, 20331, 54904, 41989, 29014, 61232, 14819, 24949, 9821,
  23277, 51572, 1988, 22683, 44127, 6240, 1859, 60844, 60438, 4390, 51717, 300, 45098, 28198,
  32781, 42663, 31625, 20923, 56145, 7937, 37933, 1915, 4650, 9190, 18657, 41853, 51038, 28160,
  88, 7049, 13, 400, 64, 10665, 20, 401, 61, 5230, 10, 402, 109, 1984, 3, 403, 74, 478, 0, 404,
  9, 2297, 4, 405, 36, 10463, 20, 406, 99, 7040, 13, 407]

/-- The cells for an ordinary block. -/
def blockCells : Cells := [
  (1, 9803070191631171684), (120, 0), (121, 300), (122, 300), (200, 400), (300, 0), (301, 0),
  (302, 0), (303, 0), (304, 0), (305, 0), (306, 0), (307, 0), (308, 0), (309, 0), (310, 0),
  (311, 0), (312, 0), (313, 0), (314, 0), (315, 0), (400, 1848029226), (401, 2795995149), (402,
  1371241353), (403, 520215377), (404, 125539373), (405, 602280490), (406, 2742896865), (407,
  1845544798)]

/-- Their tables. -/
def blockTabs := tablesOf blockCells (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem block_row : check blockCols 7 (QM31.Tables.ofResolved blockTabs)
    (roundLookup 7 (packed (ActiveOpcode.columns blockCols) 21) (wit false)) ⟨1, 200, 20⟩ ⟨2, 201, 20⟩ =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem block_rounds : CompressionRows (QM31.Tables.ofResolved blockTabs) 7
    (ActiveOpcode.columns blockCols) (wit false) where
  initial := by decide +kernel
  linked i := ⟨rfl, show (300 : K) = _ by decide +kernel, rfl, rfl⟩
  rounds i := by
    refine ⟨rfl, fun j => ?_, ?_, rfl, ⟨rfl, rfl⟩, rfl⟩
    · have reads : ∀ i : Fin 10, ∀ j : Fin 16,
          (QM31.Tables.ofResolved blockTabs).addressToId ((300 : K) + (schedule[i][j].val : K)) =
            some (300 + (schedule[i][j].val : K)) ∧
          (QM31.Tables.ofResolved blockTabs).idToDigits (300 + (schedule[i][j].val : K)) =
            some (List.replicate 28 0) := by decide +kernel
      exact zero_read (reads i j).1 (reads i j).2
    · show RoundUse zero (st false i.val) schedule[i] (st false (i.val + 1))
      rw [linked_steps]; exact round_complete _ _ _
  feed := by decide +kernel

/-- **The premises of `blake_check` hold together** for an ordinary block. -/
theorem block_step : Air.Step (memOf blockCells) (lift up ⟨1, 200, 20⟩) (lift up ⟨2, 201, 20⟩) :=
  blake_check lifts_up block_row block_rounds (dom_of _ _ _)

/-- The raw columns for the final block. -/
def finalCols : Array Nat := #[
  1, 1, 200, 20, 32868, 32869, 32870, 1, 1, 1, 1, 2, 20, 121, 300, 0, 0, 0, 0, 20, 122, 300, 0,
  0, 0, 0, 200, 400, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 120, 0, 0, 0, 0, 0, 300, 0, 0, 0, 0, 0, 301,
  0, 0, 0, 0, 0, 302, 0, 0, 0, 0, 0, 303, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 305, 0, 0, 0, 0, 0,
  306, 0, 0, 0, 0, 0, 307, 0, 0, 127, 82, 14, 81, 56704, 16492, 56997, 21022, 54886, 15973,
  34018, 20161, 29629, 1584, 52858, 26148, 45627, 55714, 60717, 49590, 40339, 1408, 49054,
  35643, 64602, 47880, 51988, 61781, 22236, 49978, 56579, 967, 64045, 53210, 52213, 34331, 300,
  16403, 17900, 24891, 55589, 10812, 34157, 20470, 49044, 9569, 50442, 4985, 26083, 18454, 5752,
  9944, 18349, 32, 4475, 8, 400, 48, 13897, 27, 401, 21, 8539, 16, 402, 39, 12261, 23, 403, 18,
  12610, 24, 404, 9, 6520, 12, 405, 36, 1438, 2, 406, 19, 4587, 8, 407]

/-- The cells for the final block. -/
def finalCells : Cells := [
  (1, 19026442228485947492), (120, 0), (121, 300), (122, 300), (200, 400), (300, 0), (301, 0),
  (302, 0), (303, 0), (304, 0), (305, 0), (306, 0), (307, 0), (308, 0), (309, 0), (310, 0),
  (311, 0), (312, 0), (313, 0), (314, 0), (315, 0), (400, 1173110803), (401, 3643105595), (402,
  2238523964), (403, 3214168054), (404, 3305776481), (405, 1709380473), (406, 376981526), (407,
  1202530008)]

/-- Their tables. -/
def finalTabs := tablesOf finalCells (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem final_row : check finalCols 7 (QM31.Tables.ofResolved finalTabs)
    (roundLookup 7 (packed (ActiveOpcode.columns finalCols) 21) (wit true)) ⟨1, 200, 20⟩ ⟨2, 201, 20⟩ =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem final_rounds : CompressionRows (QM31.Tables.ofResolved finalTabs) 7
    (ActiveOpcode.columns finalCols) (wit true) where
  initial := by decide +kernel
  linked i := ⟨rfl, show (300 : K) = _ by decide +kernel, rfl, rfl⟩
  rounds i := by
    refine ⟨rfl, fun j => ?_, ?_, rfl, ⟨rfl, rfl⟩, rfl⟩
    · have reads : ∀ i : Fin 10, ∀ j : Fin 16,
          (QM31.Tables.ofResolved finalTabs).addressToId ((300 : K) + (schedule[i][j].val : K)) =
            some (300 + (schedule[i][j].val : K)) ∧
          (QM31.Tables.ofResolved finalTabs).idToDigits (300 + (schedule[i][j].val : K)) =
            some (List.replicate 28 0) := by decide +kernel
      exact zero_read (reads i j).1 (reads i j).2
    · show RoundUse zero (st true i.val) schedule[i] (st true (i.val + 1))
      rw [linked_steps]; exact round_complete _ _ _
  feed := by decide +kernel

/-- **The premises of `blake_check` hold together** for the final block. -/
theorem final_step : Air.Step (memOf finalCells) (lift up ⟨1, 200, 20⟩) (lift up ⟨2, 201, 20⟩) :=
  blake_check lifts_up final_row final_rounds (dom_of _ _ _)

end VMAgreement.Rows.Cases
