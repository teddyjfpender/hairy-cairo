import HairyCairoSpec.Opt.Embed
import HairyCairoSpec.Refine.RcSegment
import HairyCairoSpec.Trust.Contracts

/-! # Builtin segments that many Starknet calls share

The proof system gives one fact about a **whole** builtin segment, from its base to the public stop
pointer. A contract call gets a pointer into the middle and returns another one. This file states what
the Starknet operating system (OS) does with these pointers, as the conditions O1 to O6 of
`docs/spec/02-trust-base.md`, and proves the fact about the part of each call from them.

**O1 to O6 are hypotheses. Nothing here proves them for a deployed OS.** They were written from OS
source. A historical program-hash comparison is recorded in `docs/spec/os-assumptions.md`.
No independent expert has reviewed these hypotheses.

* `OsChain` is about range checks. `OsChain.call_segment` gives the `RcSegment` of every call, and
  `OsChain.no_wrap` the step that the advances do not go round the field.
* `OsSegmentChain` is about any other builtin. The conditions differ. The OS uses the same pointer as the
  contracts for its own hashes (O4), the check of an advance divides by the size of an instance (O3), and
  the cells of that check lie in the **range-check** segment (O5). So the argument needs O1, O5 and O6 of
  `OsChain`. It needs no order of the first and last pointer, because it proves that order, and nothing in
  the place of O6, because a segment of hashes does not check itself.

Both speak about one memory. For an outer run, bind `base` and `stop` to public input.
For a task they delimit the assigned subinterval. See `Trust.OsTasks` for the conditional
transfer, which still requires binding of the actual endpoints.

Nested calls need no other shape. The OS starts a called contract only after the caller has returned
its pointers, because it executes the system calls of a contract after the contract. -/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-! ## What the OS does -/

/-- Where the entry convention of a call puts one builtin pointer. -/
structure Ports where
  /-- The cell of the argument, read at the first step. -/
  given : CellRef
  /-- The cell of the returned pointer, read at the last step. -/
  back : CellRef

/-- One call of a contract. A class without a builtin has no port for it. -/
structure OsCall where
  /-- Registers at the first step. -/
  start : Registers
  /-- Registers after the return. -/
  stop : Registers
  /-- The range-check pointer. -/
  range : Option Ports
  /-- The pointers of the other builtins. -/
  segment : Kind → Option Ports

/-- The pointers of the range-check segment in one run of the OS. -/
structure OsRange where
  /-- First cell of the assigned interval. -/
  base : Felt
  /-- Stop of the assigned interval. -/
  stop : Felt
  /-- The pointer that `main` of the OS receives, `B`. -/
  received : Felt
  /-- The pointer that `main` of the OS returns, `E`. -/
  returned : Felt
  /-- Where the part of the contracts starts, `T` (`reserved_range_checks_end`). -/
  split : Felt
  /-- The pointer of the OS before call `i`. After the last call it is `before n`. -/
  before : Nat → Felt
  /-- The pointer that the OS takes from call `i`. -/
  after : Nat → Felt
  /-- Address of the cell `c_i` that `validate_builtin` compares the advance with. -/
  cell : Nat → Nat

/-- The pointers of another builtin segment in one run of the OS. -/
structure OsSegment where
  /-- First cell of the assigned interval. -/
  base : Felt
  /-- Stop of the assigned interval. -/
  stop : Felt
  /-- The pointer that `main` of the OS receives. -/
  received : Felt
  /-- The pointer that `main` of the OS returns. -/
  returned : Felt
  /-- The pointer of the OS before call `i`. After the last call and the last own use it is `before n`. -/
  before : Nat → Felt
  /-- The pointer that the OS takes from call `i`. -/
  after : Nat → Felt
  /-- Address of the cell with the number of instances of call `i`, in the range-check segment. -/
  cell : Nat → Nat
  /-- Instances that code of the OS uses itself just before call `i`. `own n` counts those after the
  last call. -/
  own : Nat → Nat

/-- **The range-check segment of an OS run with `n` calls.** The first two fields are the fact that the
proof system gives. The fields `O1` to `O6` are the conditions on the OS. **They are assumptions.** -/
structure OsChain (mem : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange) : Prop where
  /-- The stop of the assigned interval is an address. -/
  whole_address : r.stop.val < 2 ^ 64
  /-- Proof system: every cell of the whole segment is range-checked. -/
  whole_values : ∀ a, r.base.val ≤ a → a < r.stop.val → ∀ v, mem a = some v → v.val < 2 ^ 128
  /-- The OS starts with the base of the segment. -/
  O1_received : r.received = r.base
  /-- The OS returns the stop of the assigned interval. -/
  O1_returned : r.returned = r.stop
  /-- The runner or the bootloader checks that the OS did not move the pointer backwards. -/
  O1_order : r.received.val ≤ r.returned.val
  /-- The cells of the callee's entry convention are the ones that the OS writes and reads. -/
  O2_cells : ∀ i, i < n → ∀ c, (call i).range = some c →
    c.given.read mem (call i).start = some (r.before i) ∧ c.back.read mem (call i).stop = some (r.after i)
  /-- After every call the OS asserts, in the field, that the advance equals its cell `c_i`. -/
  O3_checked : ∀ i, i < n → mem (r.cell i) = some (r.after i - r.before i)
  /-- The first call gets the start of the part of the contracts. -/
  O4_first : r.before 0 = r.split
  /-- The pointer that a call returned is the one of the next call. -/
  O4_next : ∀ i, i < n → r.before (i + 1) = r.after i
  /-- The pointer after the last call is the one that the OS returns. -/
  O4_last : r.returned = r.before n
  /-- The net advance from `B` to `T` is small. This does not describe intermediate writes. -/
  O5_forward : ∃ k, k < 2 ^ 64 ∧ r.split = r.received + Felt.ofNat' k
  /-- The address of each count is in the OS prefix. -/
  O5_cells : ∀ i, i < n → r.received.val ≤ r.cell i ∧ r.cell i < r.split.val
  /-- The OS asserts that the first and the last pointer differ. -/
  O6_moved : r.received ≠ r.returned
  /-- The OS asserts that the first cell equals the length of the part of the contracts. -/
  O6_first : mem r.received.val = some (r.returned - r.split)
  /-- The number of calls. A proved run has far fewer steps than this. -/
  calls : n ≤ 2 ^ 64

/-- **The segment of another builtin in the same run.** `whole` is the fact that the proof system gives,
for each whole prefix from the base, and `base_address` bounds the starting address. The other fields
are conditions on the OS. **They are assumptions.** -/
structure OsSegmentChain (F : AirFns) (K : Kind) (mem : Memory) (n : Nat) (call : Nat → OsCall)
    (r : OsRange) (s : OsSegment) : Prop where
  /-- The base is an address. -/
  base_address : s.base.val < 2 ^ 64
  /-- Proof system: every whole instance from the base to the stop pointer is good. -/
  whole : ∀ c, s.base.val + c * K.width ≤ s.stop.val → AirContract F K mem s.base c
  /-- The OS starts with the base of the segment. -/
  O1_received : s.received = s.base
  /-- The OS returns the stop of the assigned interval. -/
  O1_returned : s.returned = s.stop
  /-- The cells of the callee's entry convention are the ones that the OS writes and reads. -/
  O2_cells : ∀ i, i < n → ∀ c, (call i).segment K = some c →
    c.given.read mem (call i).start = some (s.before i) ∧ c.back.read mem (call i).stop = some (s.after i)
  /-- After every call the OS asserts, in the field, that the advance is its cell times the size of an
  instance. -/
  O3_counted : ∀ i, i < n → ∃ c, mem (s.cell i) = some c ∧ s.after i - s.before i = c * Felt.ofNat' K.width
  /-- Before the first call the OS uses whole instances itself. -/
  O4_first : s.before 0 = s.received + Felt.ofNat' (s.own 0 * K.width)
  /-- Between two calls the OS uses whole instances itself. -/
  O4_next : ∀ i, i < n → s.before (i + 1) = s.after i + Felt.ofNat' (s.own (i + 1) * K.width)
  /-- The pointer after the last use is the one that the OS returns. -/
  O4_last : s.returned = s.before n
  /-- The OS uses fewer than `2^64` instances of its own in each gap, including both ends. -/
  O4_short : ∀ i, i ≤ n → s.own i < 2 ^ 64
  /-- The cells of the check lie in the part of the **range-check** segment that only code of the OS
  advances. -/
  O5_cells : ∀ i, i < n → r.received.val ≤ s.cell i ∧ s.cell i < r.split.val

/-! ## Sums in the field -/

/-- The sum of the first `i` advances. -/
def total (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => total d i + d i

theorem total_mono {d : Nat → Nat} {i j : Nat} (h : i ≤ j) : total d i ≤ total d j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem total_le {d : Nat → Nat} {D n : Nat} (h : ∀ i, i < n → d i ≤ D) : ∀ i, i ≤ n → total d i ≤ i * D
  | 0, _ => by simp [total]
  | i + 1, le => by
    have := total_le h i (by omega)
    have := h i le
    simp only [total, Nat.add_mul, Nat.one_mul]
    omega

private theorem felt_sub {a b c : Felt} (h : a - b = c) : a = b + c := by
  subst h; grind

/-- A pointer that moves by `d 0`, `d 1`, ... in the field is at the start plus the sum. -/
theorem walk {x : Nat → Felt} {d : Nat → Nat} {b n : Nat} (first : x 0 = Felt.ofNat' b)
    (next : ∀ i, i < n → x (i + 1) = x i + Felt.ofNat' (d i)) : ∀ i, i ≤ n → x i = Felt.ofNat' (b + total d i)
  | 0, _ => first
  | i + 1, le => by
    rw [next i le, walk first next i (by omega), ← Felt.ofNat'_add]
    simp only [total, Nat.add_assoc]

/-! ## Range checks -/

namespace OsChain

variable {mem : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange}

/-- **Step 1.** `B ≤ T ≤ E` and `B < E` as numbers. This uses the checked cell at `B` and no other. -/
theorem split_le (h : OsChain mem n call r) :
    r.base.val ≤ r.split.val ∧ r.split.val ≤ r.stop.val ∧ r.base.val < r.stop.val := by
  have order := h.O1_order
  have moved : r.received.val ≠ r.returned.val := fun e => h.O6_moved (Fin.ext e)
  have first := h.O6_first
  obtain ⟨k, small, forward⟩ := h.O5_forward
  rw [h.O1_received, h.O1_returned] at order moved
  rw [h.O1_received, h.O1_returned] at first
  rw [h.O1_received] at forward
  have end64 := h.whole_address
  have strict : r.base.val < r.stop.val := by omega
  have len := h.whole_values _ (Nat.le_refl _) strict _ first
  have big := two_pow_251_lt_PRIME
  have split : r.split.val = r.base.val + k := by
    rw [forward, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]
  have back := congrArg Fin.val (felt_sub (a := r.stop) (b := r.split) rfl)
  rw [Felt.val_add_of_lt (by omega)] at back
  omega

/-- **Step 2.** Every cell in the part of the OS is range-checked. -/
theorem own_cells (h : OsChain mem n call r) {a : Nat} (lo : r.received.val ≤ a) (hi : a < r.split.val)
    {v : Felt} (at_ : mem a = some v) : v.val < 2 ^ 128 := by
  rw [h.O1_received] at lo
  exact h.whole_values a lo (Nat.lt_of_lt_of_le hi h.split_le.2.1) v at_

/-- The advance of call `i`, as a number. -/
def advance (r : OsRange) (i : Nat) : Nat := (r.after i - r.before i).val

/-- Each advance is below `2^128`. -/
theorem advance_lt (h : OsChain mem n call r) {i : Nat} (lt : i < n) : advance r i < 2 ^ 128 :=
  h.own_cells (h.O5_cells i lt).1 (h.O5_cells i lt).2 (h.O3_checked i lt)

/-- **Step 3: the sum of the `c_i` does not go round the prime.** At most `2^64` calls advance by less
than `2^128` each. -/
theorem no_wrap (h : OsChain mem n call r) : r.split.val + total (advance r) n < PRIME := by
  have := total_le (d := advance r) (D := 2 ^ 128) (fun i lt => Nat.le_of_lt (h.advance_lt lt)) n (Nat.le_refl _)
  have := Nat.mul_le_mul_right (2 ^ 128) h.calls
  have := h.split_le
  have := h.whole_address
  have := two_pow_251_lt_PRIME
  omega

/-- The pointer before call `i` is `T` plus the advances so far, as numbers. -/
theorem before_val (h : OsChain mem n call r) {i : Nat} (le : i ≤ n) :
    (r.before i).val = r.split.val + total (advance r) i := by
  have at_ := walk (x := r.before) (d := advance r) (b := r.split.val) (n := n)
    (by rw [h.O4_first, Felt.ofNat'_val]) (fun i lt => by
      rw [h.O4_next i lt, advance, Felt.ofNat'_val]
      exact felt_sub rfl) i le
  have := total_mono (d := advance r) le
  have := h.no_wrap
  rw [at_, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- **Step 4.** `T ≤ P_i ≤ Q_i ≤ E < 2^64` for every call. -/
theorem order (h : OsChain mem n call r) {i : Nat} (lt : i < n) :
    r.split.val ≤ (r.before i).val ∧ (r.before i).val ≤ (r.after i).val ∧ (r.after i).val ≤ r.stop.val := by
  have a := h.before_val (Nat.le_of_lt lt)
  have b := h.before_val (i := i + 1) lt
  have c := h.before_val (Nat.le_refl n)
  rw [h.O4_next i lt] at b
  rw [← h.O4_last, h.O1_returned] at c
  have : total (advance r) (i + 1) ≤ total (advance r) n := total_mono lt
  have : total (advance r) i ≤ total (advance r) (i + 1) := total_mono (Nat.le_succ i)
  omega

/-- **Every call of the chain has a good range-check segment**: `P_i ≤ Q_i < 2^64`, and every cell of
`[P_i, Q_i)` is below `2^128`. -/
theorem call_segment (h : OsChain mem n call r) {i : Nat} (lt : i < n) :
    RcSegment mem (r.before i).val (r.after i).val := by
  have := h.order lt
  have := h.split_le
  have := h.whole_address
  exact ⟨by omega, by omega, fun a lo hi => h.whole_values a (by omega) (by omega)⟩

/-- **The same on the cells of the entry convention**, in the form of `V1.RcAir`. The callee reads some
`P` below `2^64`, and with every pointer `Q` in its return slot, `[P, Q)` is good. -/
theorem call_cells (h : OsChain mem n call r) {i : Nat} (lt : i < n) {c : Ports}
    (port : (call i).range = some c) : ∃ P : Felt, c.given.read mem (call i).start = some P ∧ P.val < 2 ^ 64 ∧
      ∀ Q : Felt, c.back.read mem (call i).stop = some Q → RcSegment mem P.val Q.val := by
  obtain ⟨given, back⟩ := h.O2_cells i lt c port
  have good := h.call_segment lt
  refine ⟨_, given, Nat.lt_of_le_of_lt good.le good.bound, fun Q at_ => ?_⟩
  cases back.symm.trans at_
  exact good

end OsChain

/-! ## The other builtins -/

namespace OsSegmentChain

variable {F : AirFns} {K : Kind} {mem : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange} {s : OsSegment}

/-- The number of instances of call `i`: the value of its cell. -/
def count (mem : Memory) (s : OsSegment) (i : Nat) : Nat := ((mem (s.cell i)).getD 0).val

/-- Instances between the pointers before call `i` and before the next one. -/
def used (mem : Memory) (s : OsSegment) (i : Nat) : Nat := count mem s i + s.own (i + 1)

/-- The position of the pointer before call `i`, in instances from the base. -/
def place (mem : Memory) (s : OsSegment) (i : Nat) : Nat := s.own 0 + total (used mem s) i

theorem Kind.width_le (K : Kind) : 0 < K.width ∧ K.width ≤ 7 := by cases K <;> decide

/-- Each number of instances is below `2^128`. This is where the chain of range checks is needed. -/
theorem count_lt (range : OsChain mem n call r) (h : OsSegmentChain F K mem n call r s) {i : Nat} (lt : i < n) :
    count mem s i < 2 ^ 128 := by
  obtain ⟨c, at_, _⟩ := h.O3_counted i lt
  simp only [count, at_, Option.getD_some]
  exact range.own_cells (h.O5_cells i lt).1 (h.O5_cells i lt).2 at_

/-- The pointer that call `i` returned is its number of whole instances further. -/
theorem after_eq (h : OsSegmentChain F K mem n call r s) {i : Nat} (lt : i < n) :
    s.after i = s.before i + Felt.ofNat' (count mem s i * K.width) := by
  obtain ⟨c, at_, adv⟩ := h.O3_counted i lt
  simp only [count, at_, Option.getD_some, ← Felt.mul_ofNat']
  exact felt_sub adv

/-- **Alignment.** The pointer before call `i` is a whole number of instances from the base. -/
theorem before_eq (h : OsSegmentChain F K mem n call r s) {i : Nat} (le : i ≤ n) :
    s.before i = Felt.ofNat' (s.base.val + place mem s i * K.width) := by
  have at_ := walk (x := s.before) (d := fun i => used mem s i * K.width) (b := s.base.val + s.own 0 * K.width) (n := n)
    (by rw [h.O4_first, h.O1_received, Felt.ofNat'_add, Felt.ofNat'_val]) (fun i lt => by
      rw [h.O4_next i lt, h.after_eq lt, Felt.add_assoc', ← Felt.ofNat'_add, used, Nat.add_mul]) i le
  have scale : ∀ i, total (fun i => used mem s i * K.width) i = total (used mem s) i * K.width := by
    intro i
    induction i with
    | zero => simp [total]
    | succ i ih => simp only [total, ih, Nat.add_mul]
  rw [at_, scale, place, Nat.add_mul, Nat.add_assoc]

-- The OS and a simple bootloader can supply the count bounds by different checks.
private theorem bounded (h : OsSegmentChain F K mem n call r s) (short : n ≤ 2 ^ 64)
    (counts : ∀ i, i < n → count mem s i < 2 ^ 128) :
    s.base.val + place mem s n * K.width < PRIME := by
  have sum := total_le (d := used mem s) (D := 2 ^ 129)
    (fun i lt => by
      have := counts i lt
      have := h.O4_short (i + 1) lt
      simp only [used]; omega) n (Nat.le_refl _)
  have := Nat.mul_le_mul_right (2 ^ 129) short
  have := h.O4_short 0 (Nat.zero_le _)
  have := h.base_address
  have wide := Nat.mul_le_mul_left (place mem s n) (Kind.width_le K).2
  have := two_pow_251_lt_PRIME
  simp only [place] at wide ⊢
  omega

/-- **The instances of all calls and of the OS do not go round the prime.** -/
theorem no_wrap (range : OsChain mem n call r) (h : OsSegmentChain F K mem n call r s) :
    s.base.val + place mem s n * K.width < PRIME :=
  bounded h range.calls (fun _ lt => count_lt range h lt)

private theorem ordered (h : OsSegmentChain F K mem n call r s)
    (room : s.base.val + place mem s n * K.width < PRIME) {i : Nat} (lt : i < n) :
    (s.before i).val = s.base.val + place mem s i * K.width ∧
      (s.after i).val = s.base.val + (place mem s i + count mem s i) * K.width ∧ (s.after i).val ≤ s.stop.val := by
  have last := congrArg Fin.val (h.before_eq (Nat.le_refl n))
  rw [← h.O4_last, h.O1_returned, Felt.val_ofNat', Nat.mod_eq_of_lt room] at last
  have here : place mem s i + count mem s i ≤ place mem s n := by
    have := total_mono (d := used mem s) (i := i + 1) lt
    simp only [total, used] at this
    simp only [place]
    omega
  have scaled := Nat.mul_le_mul_right K.width here
  have low := Nat.mul_le_mul_right K.width (Nat.le_add_right (place mem s i) (count mem s i))
  have P := h.before_eq (Nat.le_of_lt lt)
  have Q := h.after_eq lt
  rw [P, ← Felt.ofNat'_add, Nat.add_assoc, ← Nat.add_mul] at Q
  have p := congrArg Fin.val P
  have q := congrArg Fin.val Q
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at p q
  exact ⟨p, q, by omega⟩

/-- **Order.** As numbers, the pointers of call `i` are whole instances from the base, `P_i ≤ Q_i`, and
`Q_i` is at most the stop pointer. The condition on the OS says nothing about this order. -/
theorem order (range : OsChain mem n call r) (h : OsSegmentChain F K mem n call r s) {i : Nat} (lt : i < n) :
    (s.before i).val = s.base.val + place mem s i * K.width ∧
      (s.after i).val = s.base.val + (place mem s i + count mem s i) * K.width ∧ (s.after i).val ≤ s.stop.val :=
  ordered h (no_wrap range h) lt

private theorem chain_chain (w : Nat) (b : Felt) (k j : Nat) : Chain w (Chain w b k) j = Chain w b (k + j) := by
  simp only [Chain, Felt.add_assoc', ← Felt.ofNat'_add, Nat.add_mul]

/-- The whole-instance premise for a task inside a larger segment. The surrounding program
needs a checked prefix for its counts and a bound on its stop to give the task a small base. -/
theorem task_segment (h : OsSegmentChain F K mem n call r s)
    (checked : RcSegment mem r.received.val r.split.val) (short : n ≤ 2 ^ 64)
    (stop : s.stop.val < 2 ^ 64) {i : Nat} (lt : i < n) :
    (s.before i).val < 2 ^ 64 ∧
    ∀ c, (s.before i).val + c * K.width ≤ (s.after i).val → AirContract F K mem (s.before i) c := by
  have small : ∀ j, j < n → count mem s j < 2 ^ 128 := by
    intro j hj
    obtain ⟨v, at_, _⟩ := h.O3_counted j hj
    simp only [count, at_, Option.getD_some]
    exact checked.valid _ (h.O5_cells j hj).1 (h.O5_cells j hj).2 _ at_
  obtain ⟨p, q, le⟩ := ordered h (bounded h short small) lt
  rw [Nat.add_mul] at q
  refine ⟨by omega, ?_⟩
  intro c fits j hj
  have start : s.before i = Chain K.width s.base (place mem s i) := by
    rw [h.before_eq (Nat.le_of_lt lt), Chain, Felt.ofNat'_add, Felt.ofNat'_val]
  rw [start, chain_chain]
  exact h.whole (place mem s i + c) (by rw [Nat.add_mul]; omega) _ (by omega)

/-- **Every call of the chain has a good segment of this builtin.** If the pointers of call `i` are `c`
instances apart, those instances are good. -/
theorem call_segment (range : OsChain mem n call r) (h : OsSegmentChain F K mem n call r s) {i : Nat} (lt : i < n)
    (c : Nat) (small : c * K.width < PRIME) (apart : s.after i = Chain K.width (s.before i) c) :
    AirContract F K mem (s.before i) c := by
  obtain ⟨p, q, le⟩ := order range h lt
  have room : (place mem s i + count mem s i) * K.width < PRIME := by have := s.stop.isLt; omega
  have same : c = count mem s i := by
    have e : Felt.ofNat' (c * K.width) = Felt.ofNat' (count mem s i * K.width) := by
      have := apart.symm.trans (h.after_eq lt)
      simp only [Chain] at this
      grind
    have e := congrArg Fin.val e
    rw [Nat.add_mul] at room
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)] at e
    exact Nat.eq_of_mul_eq_mul_right (Kind.width_le K).1 e
  subst same
  have start : s.before i = Chain K.width s.base (place mem s i) := by
    rw [h.before_eq (Nat.le_of_lt lt), Chain, Felt.ofNat'_add, Felt.ofNat'_val]
  intro j lt'
  rw [start, chain_chain]
  exact h.whole _ (q ▸ le) _ (by omega)

/-- **The same on the cells of the entry convention.** -/
theorem call_cells (range : OsChain mem n call r) (h : OsSegmentChain F K mem n call r s) {i : Nat} (lt : i < n)
    {c : Ports} (port : (call i).segment K = some c) {P Q : Felt} (given : c.given.read mem (call i).start = some P)
    (back : c.back.read mem (call i).stop = some Q) :
    ∀ k, k * K.width < PRIME → Q = Chain K.width P k → AirContract F K mem P k := by
  obtain ⟨p, q⟩ := h.O2_cells i lt c port
  cases p.symm.trans given
  cases q.symm.trans back
  exact call_segment range h lt

end OsSegmentChain

end HairyCairoSpec.Trust
