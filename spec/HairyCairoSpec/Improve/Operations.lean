import HairyCairoSpec.Improve.Values
import HairyCairoSpec.Opt.Limbs
import HairyCairoSpec.Felt

/-!
# Sierra operations on values

The operations that replaced functions and facts about variables need. Every other declaration
stays an unknown relation (`Others`), so a theorem holds whatever it does. Each operation is stuck
on values of a wrong type. `tools/check_improvement.py` compares some runs with Cairo 2.22.0.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Opt.Limbs (pack)

/-- One more than the largest `u128`. -/
abbrev wordBound : Nat := 2 ^ 128

/-- A value with its contents. -/
inductive Val where
  /-- An integer or a field element, as its canonical representative. -/
  | word (n : Nat)
  /-- A struct without members, or an empty array. -/
  | nil
  /-- A first member or element, and the rest. -/
  | cons (head tail : Val)
  /-- An enum value. -/
  | variant (index : Nat) (value : Val)
  /-- An unchecked claim that `a * b = hi * 2^128 + lo`. -/
  | due (a b hi lo : Nat)
  /-- A builtin cursor, the system pointer or the gas counter. -/
  | token
  /-- `Same.Functions` only: stands in for a value of a wrong type. No typed value contains it. -/
  | junk (count : Nat) (value : Val)
deriving DecidableEq, Repr, Inhabited

/-- A struct or array with these members. -/
def Val.list : List Val → Val
  | [] => .nil
  | x :: xs => .cons x (.list xs)

/-- The first `n` members of a struct that has exactly `n`. -/
def Val.members : Nat → Val → Option (List Val)
  | 0, .nil => some []
  | n + 1, .cons x xs => (xs.members n).map (x :: ·)
  | _, _ => none

/-- A `u256` from its limbs, low limb first. -/
abbrev Val.wide (lo hi : Nat) : Val := .cons (.word lo) (.cons (.word hi) .nil)

/-- The limbs of a well-typed `u256`. -/
def Val.limbs : Val → Option (Nat × Nat)
  | .cons (.word lo) (.cons (.word hi) .nil) =>
    if lo < wordBound ∧ hi < wordBound then some (lo, hi) else none
  | _ => none

theorem Val.limbs_iff {v : Val} {lo hi : Nat} :
    v.limbs = some (lo, hi) ↔ v = .wide lo hi ∧ lo < wordBound ∧ hi < wordBound := by
  constructor
  · intro h
    unfold limbs at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, ‹_›⟩
      · cases h
    · cases h
  · rintro ⟨rfl, h⟩; simp [limbs, h]

/-- The operations with a fixed meaning. -/
inductive Op where
  /-- `store_temp`, `rename`, `unwrap_non_zero`, and conversions that keep the number, such as
  `u128_to_felt252` and `upcast`. -/
  | keep
  /-- `store_local`, with the slot first. -/
  | store
  /-- `dup`. -/
  | dup
  /-- `drop`. -/
  | drop
  /-- `jump`, `branch_align`. -/
  | nothing
  /-- `const_as_immediate`, `u128_const`. -/
  | const (v : Val)
  /-- `struct_construct` with this many members. -/
  | build (n : Nat)
  /-- `struct_deconstruct` with this many members. -/
  | split (n : Nat)
  /-- `struct_deconstruct` of a `u256`. -/
  | limbs
  /-- `enum_init`. -/
  | init (index : Nat)
  /-- `enum_match_v2` on an enum with this many variants. -/
  | pick (n : Nat)
  /-- `bool_not_impl`. -/
  | not
  /-- `u128_guarantee_mul`. -/
  | mulClaim
  /-- `u128_mul_guarantee_verify`. -/
  | mulCheck
  /-- `u128_overflowing_add`. -/
  | addOver
  /-- `u128_overflowing_sub`. -/
  | subOver
  /-- `u8_overflowing_add` and the same for the other words of `bits` bits, below 128. -/
  | addWord (bits : Nat)
  /-- `u8_overflowing_sub` and the same for the other words of `bits` bits, below 128. -/
  | subWord (bits : Nat)
  /-- `u128_is_zero`. -/
  | isZero
  /-- `u256_is_zero`. -/
  | wideZero
  /-- `u256_safe_divmod`. -/
  | wideDiv
  /-- `u128_safe_divmod` and the same for shorter words, `bounded_int_div_rem`. -/
  | divRem
  /-- `bitwise` and the same for shorter words. -/
  | bits
  /-- `felt252_add`, `bounded_int_add`. -/
  | feltAdd
  /-- `felt252_mul`, `bounded_int_mul`. -/
  | feltMul
  /-- `u128s_from_felt252`. -/
  | feltSplit
  /-- `withdraw_gas`, `withdraw_gas_all`. -/
  | withdraw
  /-- `redeposit_gas`. -/
  | refund
deriving DecidableEq, Repr

/-- The result of the reference prover: the branch and its results. -/
def Op.run : Op → List Val → Option (Nat × List Val)
  | .keep, [x] => some (0, [x])
  | .store, [_, x] => some (0, [x])
  | .dup, [x] => some (0, [x, x])
  | .drop, [_] => some (0, [])
  | .nothing, [] => some (0, [])
  | .const v, [] => some (0, [v])
  | .build n, xs => if xs.length = n then some (0, [.list xs]) else none
  | .split n, [x] => (x.members n).map (0, ·)
  | .limbs, [x] => x.limbs.map fun l => (0, [.word l.1, .word l.2])
  | .init i, [x] => some (0, [.variant i x])
  | .pick n, [.variant i x] => if i < n then some (i, [x]) else none
  | .not, [.variant 0 x] => some (0, [.variant 1 x])
  | .not, [.variant 1 x] => some (0, [.variant 0 x])
  | .mulClaim, [.word a, .word b] => if a < wordBound ∧ b < wordBound then
      some (0, [.word (a * b / wordBound), .word (a * b % wordBound),
        .due a b (a * b / wordBound) (a * b % wordBound)]) else none
  | .mulCheck, [rc, .due a b hi lo] =>
    if a * b = hi * wordBound + lo ∧ lo < wordBound then some (0, [rc]) else none
  | .addOver, [rc, .word a, .word b] => if a < wordBound ∧ b < wordBound then
      some (if a + b < wordBound then 0 else 1, [rc, .word ((a + b) % wordBound)]) else none
  | .subOver, [rc, .word a, .word b] => if a < wordBound ∧ b < wordBound then
      some (if a < b then 1 else 0, [rc, .word ((wordBound + a - b) % wordBound)]) else none
  | .addWord w, [rc, .word a, .word b] => if a < 2 ^ w ∧ b < 2 ^ w then
      some (if a + b < 2 ^ w then 0 else 1, [rc, .word ((a + b) % 2 ^ w)]) else none
  | .subWord w, [rc, .word a, .word b] => if a < 2 ^ w ∧ b < 2 ^ w then
      some (if a < b then 1 else 0, [rc, .word ((2 ^ w + a - b) % 2 ^ w)]) else none
  | .isZero, [.word a] => if a < wordBound then
      some (if a = 0 then (0, []) else (1, [.word a])) else none
  | .wideZero, [x] => x.limbs.map fun l => if l = (0, 0) then (0, []) else (1, [x])
  | .wideDiv, [rc, n, d] => do
    let (n0, n1) ← n.limbs
    let (d0, d1) ← d.limbs
    let q := pack n0 n1 / pack d0 d1
    let r := pack n0 n1 % pack d0 d1
    let q0 := q % wordBound
    if pack d0 d1 = 0 then none else
      some (0, [rc, .wide q0 (q / wordBound), .wide (r % wordBound) (r / wordBound),
        .due q0 d0 (q0 * d0 / wordBound) (q0 * d0 % wordBound)])
  | .divRem, [rc, .word a, .word d] =>
    if d = 0 then none else some (0, [rc, .word (a / d), .word (a % d)])
  | .bits, [bw, .word a, .word b] => if a < wordBound ∧ b < wordBound then
      some (0, [bw, .word (a &&& b), .word (a ^^^ b), .word (a ||| b)]) else none
  | .feltAdd, [.word a, .word b] => some (0, [.word ((a + b) % PRIME)])
  | .feltMul, [.word a, .word b] => some (0, [.word (a * b % PRIME)])
  | .feltSplit, [rc, .word a] => if a < PRIME then
      some (if a < wordBound then (0, [rc, .word a])
        else (1, [rc, .word (a / wordBound), .word (a % wordBound)])) else none
  | _, _ => none

/-- What some prover can have accepted. The two products of a multiplication are free until the
claim is checked, and so are the quotient and the remainder of a division. -/
def Op.accept : Op → List Val → Nat → List Val → Prop
  | .mulClaim, vs, b, outs => ∃ x y hi lo, vs = [.word x, .word y] ∧ x < wordBound ∧ y < wordBound ∧
      b = 0 ∧ outs = [.word hi, .word lo, .due x y hi lo]
  | .wideDiv, vs, b, outs => ∃ rc n0 n1 d0 d1 q0 q1 r0 r1 hi lo,
      vs = [rc, .wide n0 n1, .wide d0 d1] ∧ n0 < wordBound ∧ n1 < wordBound ∧ d0 < wordBound ∧
      d1 < wordBound ∧ q0 < wordBound ∧ q1 < wordBound ∧ r0 < wordBound ∧ r1 < wordBound ∧
      pack r0 r1 < pack d0 d1 ∧ b = 0 ∧
      outs = [rc, .wide q0 q1, .wide r0 r1, .due q0 d0 hi lo] ∧
      (q0 * d0 = hi * wordBound + lo ∧ lo < wordBound →
        pack n0 n1 = pack q0 q1 * pack d0 d1 + pack r0 r1)
  | op, vs, b, outs => op.run vs = some (b, outs)

private theorem split_word (n : Nat) : n % wordBound + wordBound * (n / wordBound) = n := by
  have := Nat.div_add_mod n wordBound; omega

theorem Op.run_accept {op : Op} {vs : List Val} {b : Nat} {outs : List Val}
    (h : op.run vs = some (b, outs)) : op.accept vs b outs := by
  unfold accept
  split
  · unfold run at h
    split at h <;> first | contradiction | skip
    split at h
    · cases h; exact ⟨_, _, _, _, rfl, by omega, by omega, rfl, rfl⟩
    · cases h
  · unfold run at h
    split at h <;> first | contradiction | skip
    rename_i rc n d _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n0, n1⟩, hn, ⟨d0, d1⟩, hd, h⟩ := h
    obtain ⟨rfl, a0, a1⟩ := Val.limbs_iff.mp hn
    obtain ⟨rfl, b0, b1⟩ := Val.limbs_iff.mp hd
    simp only at h
    split at h
    · cases h
    · rename_i pos
      cases h
      have total : pack n0 n1 < wordBound * wordBound := by unfold pack wordBound at *; omega
      have divisor : pack d0 d1 < wordBound * wordBound := by unfold pack wordBound at *; omega
      have lt := Nat.mod_lt (pack n0 n1) (Nat.pos_of_ne_zero pos)
      have le : pack n0 n1 / pack d0 d1 ≤ pack n0 n1 := Nat.div_le_self _ _
      refine ⟨rc, n0, n1, d0, d1, _, _, _, _, _, _, rfl, a0, a1, b0, b1,
        Nat.mod_lt _ (by decide), Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ (by decide),
        Nat.div_lt_of_lt_mul (by omega), ?_, rfl, rfl, fun _ => ?_⟩
      · rw [show pack _ _ = _ from split_word _]; exact lt
      · rw [show pack (pack n0 n1 / _ % wordBound) _ = _ from split_word _,
          show pack (pack n0 n1 % _ % wordBound) _ = _ from split_word _]
        exact (Nat.div_add_mod' ..).symm
  · exact h

/-- The operation as an action. -/
def Op.act : Op → Act Val
  | .withdraw => .withdraw
  | .refund => .refund
  | op => .pure op.accept op.run Op.run_accept

/-! ## Models -/

/-- How the verifier read a declaration. -/
inductive Decl where
  /-- An operation of this file. -/
  | known (op : Op)
  /-- A system call, with the number of results on each branch. -/
  | syscall (widths : List Nat)
  /-- A function of its operands, such as a hash. They fix the branch and its results. The first
  `cursors` operands are builtin cursors that come back first on every branch. -/
  | function (cursors : Nat)
  /-- A function that has `results` results for all operands of its types. For other operands they are
  `Val.nil`. So one program may run it although the other has not. -/
  | total (cursors results : Nat)
  /-- `felt252_dict_squash`, which also returns gas that earlier accesses paid for. -/
  | squash
  /-- Any other operation. It neither reads nor changes the gas counter. -/
  | other
deriving DecidableEq, Repr

/-- The meanings of the declarations that the verifier does not interpret. A theorem quantifies
over them. -/
structure Others where
  /-- What a prover can have accepted. -/
  accept : Nat → List Val → Nat → List Val → Prop
  /-- What the reference prover does. -/
  run : Nat → List Val → Option (Nat × List Val)
  /-- Honest results are accepted. -/
  sound : ∀ {lib vs b outs}, run lib vs = some (b, outs) → accept lib vs b outs
  /-- The branch and the results of a declaration that is a function, after its cursors. -/
  apply : Nat → List Val → Option (Nat × List Val)
  /-- What a squash of these operands returns. The log of accesses is part of the dictionary, so
  the operands fix the number of repeated accesses. -/
  earned : Nat → List Val → Nat
  /-- What a system call sends. -/
  request : Nat → List Val → Option (Felt × List (List Felt))
  /-- How it reads the reply. -/
  reply : Nat → List Val → Answer → Option (Nat × List Val)

/-- Readable replies have the shape that the declaration gives them. -/
def Others.Shaped (o : Others) (decl : Nat → Option Decl) : Prop :=
  ∀ lib widths, decl lib = some (.syscall widths) → ∀ vs a, (o.request lib vs).isSome →
    a ≠ .garbled → ∃ b outs, o.reply lib vs a = some (b, outs) ∧ widths[b]? = some outs.length

/-- The results of a function, with its cursors. -/
def Others.call (o : Others) (lib cursors : Nat) (vs : List Val) : Option (Nat × List Val) :=
  (o.apply lib (vs.drop cursors)).map fun r => (r.1, vs.take cursors ++ r.2)

/-- Exactly `n` values. -/
def fit (n : Nat) (ys : Option (List Val)) : List Val :=
  match ys with
  | some ys => if ys.length = n then ys else .replicate n .nil
  | none => .replicate n .nil

theorem fit_length (n : Nat) (ys : Option (List Val)) : (fit n ys).length = n := by
  unfold fit; split
  · split
    · assumption
    · exact List.length_replicate
  · exact List.length_replicate

/-- Every function has one branch and `n` results. -/
def Others.full (o : Others) (n : Nat) : Others :=
  { o with apply := fun lib vs => some (0, fit n ((o.apply lib vs).map (·.2))) }

/-- The meaning of each declaration. An undeclared one is stuck. -/
def model (o : Others) (decl : Nat → Option Decl) : Model Val := fun lib =>
  match decl lib with
  | some (.known op) => some op.act
  | some (.syscall _) => some (.ask (o.request lib) (o.reply lib))
  | some (.function n) =>
    some (.pure (fun vs b outs => o.call lib n vs = some (b, outs)) (o.call lib n) id)
  | some (.total k n) =>
    some (.pure (fun vs b outs => (o.full n).call lib k vs = some (b, outs)) ((o.full n).call lib k) id)
  | some .squash => some (.earn (o.accept lib) (o.run lib) o.sound (o.earned lib))
  | some .other => some (.pure (o.accept lib) (o.run lib) o.sound)
  | none => none

end HairyCairoSpec.Improve
