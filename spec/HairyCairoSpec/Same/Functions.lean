import HairyCairoSpec.Improve.Alike

/-!
# Operations that are functions

Most libfuncs neither ask the host nor leave the prover a choice: their operands fix the branch and
the results. Here each of them is a function on *all* values, so one program may run it although
the other one has not, and equal operands give equal results. `Fun` lists the functions that the
checker looks into. All others are uninterpreted.

On values of the right types each `Fun` is what Cairo does. On other values, which no run meets, it is
chosen so that its laws hold without exceptions. For example, taking a struct apart and building it again
gives the same value for all values, because `join` and `apart` are inverse to each other.
-/

namespace HairyCairoSpec.Same

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Improve

/-! ## Structs -/

/-- `Val.junk k y` followed by empty values, for a `y` that is no struct of `n` members. -/
def spare (n : Nat) (y : Val) (rest : List Val) : Bool :=
  (y.members n).isNone && rest.all (· = .nil)

/-- The members of a struct with `n + 1` members. -/
def apart (n : Nat) (x : Val) : List Val :=
  match x.members (n + 1) with
  | none => .junk 0 x :: .replicate n .nil
  | some (.junk k y :: rest) => if spare (n + 1) y rest then .junk (k + 1) y :: rest else .junk k y :: rest
  | some vs => vs

/-- The struct with these members. -/
def join (n : Nat) (vs : List Val) : Val :=
  match vs with
  | .junk k y :: rest => if spare (n + 1) y rest then
      match k with
      | 0 => y
      | k + 1 => .list (.junk k y :: rest)
    else .list vs
  | vs => .list vs

theorem members_of_list : ∀ vs : List Val, (Val.list vs).members vs.length = some vs
  | [] => rfl
  | v :: vs => by simp [Val.list, Val.members, members_of_list vs]

theorem apart_length (n : Nat) (x : Val) : (apart n x).length = n + 1 := by
  unfold apart
  split
  · simp
  · rename_i h
    have := (Val.members_list h).2
    split <;> simpa using this
  · rename_i h; exact (Val.members_list h).2

theorem join_apart (n : Nat) (x : Val) : join n (apart n x) = x := by
  unfold apart
  split
  · rename_i h; simp [join, spare, h]
  · rename_i k y rest h
    obtain ⟨rfl, _⟩ := Val.members_list h
    split
    · rename_i s; simp [join, s]
    · rename_i s; simp [join, s]
  · rename_i vs no h
    obtain ⟨rfl, _⟩ := Val.members_list h
    unfold join
    split
    · exact (no _ _ _ rfl).elim
    · rfl

theorem apart_join {n : Nat} {vs : List Val} (len : vs.length = n + 1) : apart n (join n vs) = vs := by
  unfold join
  split
  · rename_i k y rest
    split
    · rename_i s
      have s' := s
      simp only [spare, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, decide_eq_true_eq] at s'
      split
      · simp only [apart, s'.1, List.cons.injEq, true_and]
        exact (List.eq_replicate_iff.mpr ⟨by simpa using len, s'.2⟩).symm
      · rename_i k
        have : (Val.list (.junk k y :: rest)).members (n + 1) = some (.junk k y :: rest) := by
          rw [← show (Val.junk k y :: rest).length = n + 1 by simpa using len]; exact members_of_list _
        simp only [apart, this, s, ite_true]
    · rename_i s
      have : (Val.list (.junk k y :: rest)).members (n + 1) = some (.junk k y :: rest) := by
        rw [← len]; exact members_of_list _
      simp only [apart, this, s]; rfl
  · rename_i no
    have : (Val.list vs).members (n + 1) = some vs := by rw [← len]; exact members_of_list _
    unfold apart
    rw [this]
    split
    · rename_i h; cases h
    · rename_i h; cases h; exact (no _ _ _ rfl).elim
    · rename_i h; cases h; rfl

/-! ## Enums -/

/-- A variant with an index below `n`. -/
def Val.inside (n : Nat) : Val → Bool
  | .variant i _ => i < n
  | _ => false

/-- The index and the value of a variant of an enum with `n + 1` variants. -/
def opened (n : Nat) (x : Val) : Nat × Val :=
  match x with
  | .variant 0 (.junk k y) => (0, .junk (if Val.inside (n + 1) y then k else k + 1) y)
  | .variant i v => if i < n + 1 then (i, v) else (0, .junk 0 x)
  | x => (0, .junk 0 x)

/-- A variant. -/
def closed (n i : Nat) (v : Val) : Val :=
  match i, v with
  | 0, .junk k y => if Val.inside (n + 1) y then .variant 0 (.junk k y) else
      match k with
      | 0 => y
      | k + 1 => .variant 0 (.junk k y)
  | i, v => .variant i v

theorem opened_lt (n : Nat) (x : Val) : (opened n x).1 < n + 1 := by
  unfold opened; split
  · exact Nat.succ_pos _
  · split <;> simp_all
  · exact Nat.succ_pos _

theorem closed_opened (n : Nat) (x : Val) : closed n (opened n x).1 (opened n x).2 = x := by
  unfold opened
  split
  · rename_i k y
    by_cases h : Val.inside (n + 1) y = true <;> simp [closed, h]
  · rename_i i v no
    split
    · unfold closed
      split
      · rename_i a b; exact (no _ _ a b).elim
      · rfl
    · rename_i h; simp [closed, Val.inside, h]
  · rename_i no1 no2
    have : Val.inside (n + 1) x = false := by
      cases x <;> first | rfl | exact (no2 _ _ rfl).elim
    simp [closed, this]

theorem opened_closed {n i : Nat} (lt : i < n + 1) (v : Val) : opened n (closed n i v) = (i, v) := by
  unfold closed
  split
  · rename_i k y
    split
    · rename_i h; simp [opened, h]
    · rename_i h
      split
      · unfold opened
        split
        · simp [Val.inside] at h
        · rename_i i _ _
          simp only [Val.inside, decide_eq_true_eq] at h
          simp [h]
        · rfl
      · simp [opened, h]
  · rename_i no
    unfold opened
    split
    · rename_i eq; cases eq; exact (no _ _ rfl rfl).elim
    · rename_i eq; cases eq; simp [lt]
    · rename_i no2; exact (no2 _ _ rfl).elim

/-! ## The functions -/

/-- Base addresses are below this number. -/
abbrev baseBound : Nat := 2 ^ 251 - 256

/-- A function that the checker looks into. -/
inductive Fun where
  /-- `store_temp` and conversions that keep the number. -/
  | keep
  /-- `store_local`, with the slot first. -/
  | second
  /-- `dup`. -/
  | copy
  /-- `drop`, `jump`. -/
  | nothing
  /-- A constant. -/
  | const (v : Val)
  /-- `struct_construct` with this many members. -/
  | build (n : Nat)
  /-- `struct_deconstruct` with this many members. -/
  | split (n : Nat)
  /-- `enum_init` of an enum with `n + 1` variants. -/
  | init (n i : Nat)
  /-- `enum_match` of an enum with `n + 1` variants. -/
  | pick (n : Nat)
  /-- `bool_not_impl`. -/
  | not
  /-- `u128_eq`. Branch 1 is for equal operands. -/
  | equal
  /-- `u128_is_zero`, `felt252_is_zero`. Branch 0 is for zero. -/
  | isZero
  /-- `u256_is_zero`. -/
  | wideZero
  /-- `felt252_add`. -/
  | add
  /-- `felt252_sub`. -/
  | sub
  /-- `felt252_mul`. -/
  | mul
  /-- `storage_base_address_from_felt252`. -/
  | base
  /-- `u8_try_from_felt252`, `contract_address_try_from_felt252`: branch 0 keeps a number below the
  bound, branch 1 is for all others. -/
  | below (bound : Nat)
  /-- `bounded_int_constrain`: branch 0 for a number below the bound, branch 1 for all others. Both
  keep it. -/
  | constrain (bound : Nat)
  /-- `bounded_int_trim_min`, and `bounded_int_trim_max` below zero: branch 0 for this number, branch 1
  keeps all others. -/
  | trim (v : Val)
  /-- `bounded_int_trim_max` for numbers below the bound: branch 0 for the last one, branch 1 keeps all
  others. It asks what `u8_overflowing_add` asks for a sum with 1. -/
  | trimLast (bound : Nat)
  /-- `u8_overflowing_sub` and so on, for numbers below the bound. Branch 1 is for a negative
  difference, which wraps around. -/
  | overSub (bound : Nat)
  /-- `u8_overflowing_add` and so on. Branch 1 is for a sum that is not below the bound. -/
  | overAdd (bound : Nat)
  /-- Quotient and remainder of natural numbers. -/
  | divide
  /-- `array_append`. An array is the list of its elements, like a struct. -/
  | append
  /-- `array_len`. -/
  | length
  /-- `array_pop_front`: branch 0 gives the other elements and the first one, branch 1 is for an empty
  array. `back` is for the versions that give the empty array back. -/
  | front (back : Bool)
  /-- `enum_from_bounded_int` for an enum with `n + 1` variants without values. -/
  | tag (n : Nat)
  /-- `u128s_from_felt252`: branch 0 for a number below 2^128, branch 1 with the high and the low part. -/
  | halves
  /-- The number of the variant of a `bool`. -/
  | which
deriving DecidableEq, Repr

/-- The number of results on each branch. -/
def Fun.widths : Fun → List Nat
  | .keep | .second | .const _ | .build _ | .init _ _ | .not | .add | .sub | .mul | .base | .append
  | .length | .which | .tag _ => [1]
  | .copy => [2]
  | .nothing => [0]
  | .split n => [n]
  | .pick n => .replicate (n + 1) 1
  | .equal => [0, 0]
  | .isZero | .wideZero => [0, 1]
  | .below _ => [1, 0]
  | .trim _ | .trimLast _ => [0, 1]
  | .constrain _ | .overSub _ | .overAdd _ => [1, 1]
  | .divide => [2]
  | .halves => [1, 2]
  | .front back => [2, if back then 1 else 0]

/-- The sum of field elements. -/
def plus : Val → Val → Val
  | .word 0, y => y
  | x, .word 0 => x
  | .word a, .word b => .word ((a + b) % PRIME)
  | _, _ => .nil

/-- The product of field elements. -/
def times : Val → Val → Val
  | .word 1, y => y
  | x, .word 1 => x
  | .word a, .word b => .word (a * b % PRIME)
  | _, _ => .nil

/-- The difference of field elements. -/
def minus (x y : Val) : Val :=
  if x = y then .word 0 else if y = .word 0 then x else
    match x, y with
    | .word a, .word b => if a < PRIME ∧ b < PRIME then .word ((a + PRIME - b) % PRIME) else .nil
    | _, _ => .nil

/-- The order of numbers. Among other values only zero is below anything. -/
def smaller : Val → Val → Bool
  | .word a, .word b => a < b
  | x, y => x = .word 0 ∧ y ≠ .word 0

/-- An array with one more element at its end. -/
def snoc : Val → Val → Val
  | .cons x xs, y => .cons x (snoc xs y)
  | _, y => .cons y .nil

/-- The number of elements of an array. -/
def count : Val → Nat
  | .cons _ xs => count xs + 1
  | _ => 0

/-- What a function does, before `fitted`. -/
def Fun.raw : Fun → List Val → Nat × List Val
  | .keep, [x] => (0, [x])
  | .second, [_, x] => (0, [x])
  | .copy, [x] => (0, [x, x])
  | .const v, _ => (0, [v])
  | .build 0, _ => (0, [.nil])
  | .build (n + 1), vs => (0, [join n vs])
  | .split (n + 1), [x] => (0, apart n x)
  | .init n i, [x] => (0, [closed n i x])
  | .pick n, [x] => ((opened n x).1, [(opened n x).2])
  | .not, [x] => (0, [closed 1 (1 - (opened 1 x).1) (opened 1 x).2])
  | .equal, [x, y] => (if x = y then 1 else 0, [])
  | .isZero, [x] => if x = .word 0 then (0, []) else (1, [x])
  | .wideZero, [x] => if x = .wide 0 0 then (0, []) else (1, [x])
  | .add, [x, y] => (0, [plus x y])
  | .sub, [x, y] => (0, [minus x y])
  | .mul, [x, y] => (0, [times x y])
  | .base, [.word a] => (0, [.word (a % baseBound)])
  | .below n, [x] => if smaller x (.word n) then (0, [x]) else (1, [])
  | .constrain n, [x] => (if smaller x (.word n) then 0 else 1, [x])
  | .trim v, [x] => if x = v then (0, []) else (1, [x])
  | .trimLast n, [x] => if smaller (plus x (.word 1)) (.word n) then (1, [x]) else (0, [])
  | .overSub n, [x, y] => if smaller x y then (1, [plus (minus x y) (.word n)]) else (0, [minus x y])
  | .overAdd n, [x, y] =>
    if smaller (plus x y) (.word n) then (0, [plus x y]) else (1, [minus (plus x y) (.word n)])
  | .append, [x, y] => (0, [snoc x y])
  | .length, [x] => (0, [.word (count x % PRIME)])
  | .front back, [x] => match x with
    | .cons a xs => (0, [xs, a])
    | _ => (1, if back then [x] else [])
  | .tag n, [.word i] => (0, [closed n i .nil])
  | .which, [x] => (0, [.word (opened 1 x).1])
  | .halves, [x] => if smaller x (.word (2 ^ 128)) then (0, [x]) else match x with
    | .word a => (1, [.word (a / 2 ^ 128), .word (a % 2 ^ 128)])
    | _ => (1, [.nil, .nil])
  | .divide, [.word a, .word b] => (0, [.word (a / b), .word (a % b)])
  | _, _ => (0, [])

theorem smaller_one (x : Val) : smaller x (.word 1) = decide (x = .word 0) := by
  cases x <;> simp [smaller]

theorem zero_smaller (x : Val) : smaller (.word 0) x = !decide (x = .word 0) := by
  cases x <;> simp [smaller, Nat.pos_iff_ne_zero]

theorem smaller_zero (x : Val) : smaller x (.word 0) = false := by
  cases x <;> simp [smaller]

theorem smaller_self (x : Val) : smaller x x = false := by
  cases x <;> simp [smaller]

theorem snoc_cons (x y : Val) : ∃ a xs, snoc x y = .cons a xs := by
  cases x <;> exact ⟨_, _, rfl⟩

theorem count_snoc (x y : Val) : count (snoc x y) = count x + 1 := by
  fun_induction Same.snoc x y with
  | case1 x xs y ih => simp [count, ih]
  | case2 x y h => cases x <;> first | rfl | exact (h _ _ rfl).elim

/-- A branch that exists, with its number of results. -/
def fitted (widths : List Nat) (r : Nat × List Val) : Nat × List Val :=
  if widths[r.1]? = some r.2.length then r else (0, .replicate (widths.headD 0) .nil)

theorem fitted_fits {widths : List Nat} (some_ : widths ≠ []) (r : Nat × List Val) :
    widths[(fitted widths r).1]? = some (fitted widths r).2.length := by
  unfold fitted; split
  · assumption
  · cases widths with
    | nil => exact (some_ rfl).elim
    | cons a as => simp

/-- A function by its number, or one with a known meaning. -/
inductive Fn where
  /-- Not interpreted, with the number of results on each branch. -/
  | lib (id : Nat) (widths : List Nat)
  /-- Not interpreted, but it always takes its first branch. -/
  | sole (id : Nat) (widths : List Nat)
  /-- Interpreted. -/
  | fn (f : Fun)
deriving DecidableEq, Repr

/-- The number of results on each branch. -/
def Fn.widths : Fn → List Nat
  | .lib _ ws | .sole _ ws => ws
  | .fn f => f.widths

/-! ## Declarations -/

/-- How the verifier read a declaration. The first `cursors` operands are builtin cursors, which
carry no value. They come back first. -/
inductive Decl where
  /-- A function of the operands after the first `hidden` ones. Most functions see no cursor. One that
  reads the state sees the system pointer, although this comes back as it was. -/
  | sure (cursors : Nat) (f : Fn) (hidden : Nat := cursors)
  /-- Any other operation that neither reads nor changes the gas counter. A prover may have a choice,
  and it may fail to have a result. -/
  | other (cursors : Nat)
  /-- A system call, with the number of results on each branch. -/
  | syscall (widths : List Nat)
  /-- `withdraw_gas`, `withdraw_gas_all`. -/
  | withdraw
  /-- `redeposit_gas`. -/
  | refund
  /-- `felt252_dict_squash`, which also returns gas that earlier accesses paid for. -/
  | squash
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
  /-- The branch and the results of a function. -/
  apply : Nat → List Val → Nat × List Val
  /-- What a squash of these operands returns. -/
  earned : Nat → List Val → Nat
  /-- What a system call sends. -/
  request : Nat → List Val → Option (Felt × List (List Felt))
  /-- How it reads the reply. -/
  reply : Nat → List Val → Answer → Option (Nat × List Val)

/-- Readable replies have the shape that the declaration gives them. -/
def Others.Shaped (o : Others) (decl : Nat → Option Decl) : Prop :=
  ∀ lib widths, decl lib = some (.syscall widths) → ∀ vs a, (o.request lib vs).isSome →
    a ≠ .garbled → ∃ b outs, o.reply lib vs a = some (b, outs) ∧ widths[b]? = some outs.length

/-- The branch and the results. -/
def Fn.run (o : Others) : Fn → List Val → Nat × List Val
  | .lib i ws, vs => fitted ws (o.apply i vs)
  | .sole i ws, vs => fitted ws (0, (o.apply i vs).2)
  | .fn f, vs => fitted f.widths (f.raw vs)

theorem Fn.run_fits (o : Others) {f : Fn} (h : f.widths ≠ []) (vs : List Val) :
    f.widths[(f.run o vs).1]? = some (f.run o vs).2.length := by
  cases f <;> exact fitted_fits h _

theorem Fn.run_sole (o : Others) (i : Nat) (ws : List Nat) (vs : List Val) :
    ((Fn.sole i ws).run o vs).1 = 0 := by
  simp only [Fn.run, fitted]; split <;> rfl

/-- A function with its cursors. -/
def Fn.call (o : Others) (cursors hidden : Nat) (f : Fn) (vs : List Val) : Nat × List Val :=
  let r := f.run o (vs.drop hidden)
  (r.1, vs.take cursors ++ r.2)

/-- The meaning of each declaration. An undeclared one is stuck. -/
def model (o : Others) (decl : Nat → Option Decl) : Model Val := fun lib =>
  match decl lib with
  | some (.sure k f h) =>
    some (.pure (fun vs b outs => f.call o k h vs = (b, outs)) (fun vs => some (f.call o k h vs))
      Option.some.inj)
  | some (.other k) =>
    some (.pure (fun vs b outs => ∃ ys, outs = vs.take k ++ ys ∧ o.accept lib (vs.drop k) b ys)
      (fun vs => (o.run lib (vs.drop k)).map fun r => (r.1, vs.take k ++ r.2))
      fun h => by
        obtain ⟨⟨b, ys⟩, r, e⟩ := Option.map_eq_some_iff.mp h
        cases e; exact ⟨ys, rfl, o.sound r⟩)
  | some (.syscall _) => some (.ask (o.request lib) (o.reply lib))
  | some .withdraw => some .withdraw
  | some .refund => some .refund
  | some .squash => some (.earn (o.accept lib) (o.run lib) o.sound (o.earned lib))
  | none => none

end HairyCairoSpec.Same
