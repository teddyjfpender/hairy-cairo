import HairyCairoSpec.Refine.AutomaticInterval
import HairyCairoSpec.Refine.ContentsRules
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Sierra.Libfuncs.Bounded
import HairyCairoSpec.Sierra.Libfuncs.Double
import HairyCairoSpec.Sierra.Libfuncs.FieldCast
import HairyCairoSpec.Sierra.Libfuncs.FromFelt
import HairyCairoSpec.Sierra.Libfuncs.Narrow
import HairyCairoSpec.Sierra.Libfuncs.Overflow
import HairyCairoSpec.Sierra.Libfuncs.QuadDiv
import HairyCairoSpec.Sierra.Libfuncs.Storage
import HairyCairoSpec.Sierra.Libfuncs.Words

/-! # Scalar operations as functions on integers

`Calc sem` describes one operation whose operands hold no pointer into memory: a
function `run` on integers, the declared ranges of the operands and of the
results of each branch, and a proof that

* operands in their ranges meet the precondition,
* whatever the relation allows is the branch and the results of `run`, and
* the results lie in **their** declared ranges.

The third part is what lets the flow check conclude that a well-typed input never
gets stuck. A builtin pointer in front is not an operand: `run` says how many
cells it moves, so no address enters.

Ranges are parameters. `Refine/ContentsOps.lean` compares them with the declared
types, and a bound is never read from a certificate.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra

/-! ## Operands -/

/-- The integers that a type without pointers holds. -/
structure Lay where
  /-- The range `lo ≤ x < hi` of each cell. -/
  cells : List (Int × Int)
  /-- Some cell is not zero. -/
  nz : Bool := false
  /-- The integers ascend. -/
  sorted : Bool := false
  deriving DecidableEq, Repr

/-- The integers fit the layout. -/
def Lay.Has (l : Lay) (xs : List Int) : Prop :=
  InRanges l.cells xs ∧ (l.nz = true → ∃ x ∈ xs, Felt.ofInt x ≠ 0) ∧ (l.sorted = true → Ascending xs)

/-- The cells of integers. -/
abbrev enc (xs : List Int) : Value := xs.map Felt.ofInt

/-- Several operands and their layouts. -/
def Fits : List Lay → List (List Int) → Prop
  | [], [] => True
  | l :: ls, xs :: xss => l.Has xs ∧ Fits ls xss
  | _, _ => False

/-- One cell of the range `[lo, hi)`. -/
abbrev R (lo hi : Int) : Lay := ⟨[(lo, hi)], false, false⟩

/-- One cell of the range that is not zero. -/
abbrev NZ (lo hi : Int) : Lay := ⟨[(lo, hi)], true, false⟩

/-- An unsigned 128-bit word. -/
abbrev U : Lay := R 0 (2 ^ 128)

/-- Two of them, low limb first. -/
abbrev U2 (nz : Bool) : Lay := ⟨[(0, 2 ^ 128), (0, 2 ^ 128)], nz, false⟩

/-- Four of them. -/
abbrev U4 : Lay := ⟨[(0, 2 ^ 128), (0, 2 ^ 128), (0, 2 ^ 128), (0, 2 ^ 128)], false, false⟩

/-- Two factors and the two halves of their product. -/
abbrev Product : Lay := ⟨[(0, 2 ^ 128), (0, 2 ^ 128), (0, PRIME), (0, PRIME)], false, false⟩

variable {ls : List Lay} {xss : List (List Int)} {lo hi x y : Int} {nz s : Bool}

theorem Fits.nil (h : Fits [] xss) : xss = [] := by
  cases xss with
  | nil => rfl
  | cons => exact h.elim

theorem Fits.cons {l : Lay} (h : Fits (l :: ls) xss) : ∃ xs rest, xss = xs :: rest ∧ l.Has xs ∧ Fits ls rest := by
  cases xss with
  | nil => exact h.elim
  | cons xs rest => exact ⟨xs, rest, rfl, h⟩

/-- An operand of one cell. -/
theorem Fits.one (h : Fits (⟨[(lo, hi)], nz, s⟩ :: ls) xss) :
    ∃ x rest, xss = [x] :: rest ∧ lo ≤ x ∧ x < hi ∧ (nz = true → Felt.ofInt x ≠ 0) ∧ Fits ls rest := by
  obtain ⟨xs, rest, rfl, ⟨r, z, -⟩, tail⟩ := h.cons
  match xs, r with
  | [x], r =>
    refine ⟨x, rest, rfl, r.1.1, r.1.2, fun e => ?_, tail⟩
    obtain ⟨y, mem, ne⟩ := z e
    exact List.mem_singleton.mp mem ▸ ne

/-- An operand of two cells. -/
theorem Fits.two {lo' hi' : Int} (h : Fits (⟨[(lo, hi), (lo', hi')], nz, s⟩ :: ls) xss) :
    ∃ x y rest, xss = [x, y] :: rest ∧ (lo ≤ x ∧ x < hi) ∧ (lo' ≤ y ∧ y < hi') ∧
      (nz = true → Felt.ofInt x ≠ 0 ∨ Felt.ofInt y ≠ 0) ∧ (s = true → x ≤ y) ∧ Fits ls rest := by
  obtain ⟨xs, rest, rfl, ⟨r, z, a⟩, tail⟩ := h.cons
  match xs, r with
  | [x, y], r =>
    refine ⟨x, y, rest, rfl, r.1, r.2.1, fun e => ?_, fun e => (a e).1, tail⟩
    obtain ⟨w, mem, ne⟩ := z e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl ne
    · exact .inr ne

theorem Fits.cell (l : lo ≤ x) (r : x < hi) (z : nz = true → Felt.ofInt x ≠ 0) (rest : Fits ls xss) :
    Fits (⟨[(lo, hi)], nz, s⟩ :: ls) ([x] :: xss) :=
  ⟨⟨⟨⟨l, r⟩, trivial⟩, fun e => ⟨x, List.mem_singleton_self x, z e⟩, fun _ => trivial⟩, rest⟩

/-! ## The operations -/

/-- The operands as the relation sees them, behind a builtin pointer if there is one. -/
def entry (rc : Bool) (p : Felt) (vs : List Value) : List Value := if rc then [p] :: vs else vs

/-- The results, behind the pointer moved by `k` cells. -/
def exit (rc : Bool) (p : Felt) (k : Nat) (vs : List Value) : List Value := if rc then [p + Felt.ofNat' k] :: vs else vs

/-- **A scalar operation as a function on integers.** -/
structure Calc (sem : LibfuncSem) where
  /-- A builtin pointer comes first. -/
  rc : Bool
  /-- The operands. -/
  ins : List Lay
  /-- The results of each branch. -/
  outs : List (List Lay)
  /-- The branch, the cells the pointer moves by, and the results. -/
  run : List (List Int) → Nat × Nat × List (List Int)
  /-- What makes it right. -/
  ok : ∀ xss, Fits ins xss → (∃ ls, outs[(run xss).1]? = some ls ∧ Fits ls (run xss).2.2) ∧
    ∀ p, sem.pre (entry rc p (xss.map enc)) ∧ ∀ b ws, sem.rel b (entry rc p (xss.map enc)) ws →
      b = (run xss).1 ∧ ws = exit rc p (run xss).2.1 ((run xss).2.2.map enc)

/-- For a deterministic relation it is enough that the result is allowed. -/
theorem only {sem : LibfuncSem} (det : sem.Deterministic) {b : Nat} {vs ws : List Value} (pre : sem.pre vs)
    (rel : sem.rel b vs ws) : sem.pre vs ∧ ∀ b' ws', sem.rel b' vs ws' → b' = b ∧ ws' = ws :=
  ⟨pre, fun _ _ h => det _ _ _ _ _ pre h rel⟩

theorem prime_big : (2 : Int) ^ 251 < PRIME := by decide

/-- The representative of an integer below the prime. -/
theorem val_int (l : 0 ≤ x) (r : x < PRIME) : ((Felt.ofInt x).val : Int) = x := by
  rw [Felt.val_ofInt_of_nonneg l r]
  omega

theorem felt_val (x : Felt) : Felt.ofInt x.val = x := by
  rw [Felt.ofInt_natCast]
  exact Fin.ext (WriteOnce.val_small x.isLt)

theorem felt_range (x : Felt) : (0 : Int) ≤ x.val ∧ (x.val : Int) < PRIME :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.isLt⟩

theorem ofInt_zero_iff (l : -(PRIME : Int) < x) (r : x < PRIME) : Felt.ofInt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h := congrArg Fin.val h
    rw [Felt.val_ofInt] at h
    change (x % (PRIME : Int)).toNat = 0 at h
    simp only [PRIME_eq] at *
    omega
  · rintro rfl; rfl

namespace Calc

/-- `felt252` addition, subtraction and multiplication. -/
def felt (f : Felt → Felt → Felt) : Calc (felt252BinOp f) where
  rc := false
  ins := [R 0 PRIME, R 0 PRIME]
  outs := [[R 0 PRIME]]
  run
    | [[x], [y]] => (0, 0, [[((f (Felt.ofInt x) (Felt.ofInt y)).val : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, _, _, _, h⟩ := h.one
    obtain ⟨y, _, rfl, _, _, _, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, .cell (felt_range _).1 (felt_range _).2 (by simp) trivial⟩, fun p => ?_⟩
    refine only (felt252BinOp_det f) ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, ?_⟩
    simp only [exit, List.map_cons, List.map_nil, felt_val, Bool.false_eq_true, ite_false]

/-- One operand, and a field operation with a constant. Division needs a nonzero constant. -/
def feltConst (op : CellOp) (k : Int) (safe : op = .div → Felt.ofInt k ≠ 0) : Calc (feltOpConst op k) where
  rc := false
  ins := [R 0 PRIME]
  outs := [[R 0 PRIME]]
  run
    | [[x]] => (0, 0, [[(((if op = .div then (Felt.div? (Felt.ofInt x) (Felt.ofInt k)).getD 0
        else op.fn (Felt.ofInt x) (Felt.ofInt k)) : Felt).val : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, _, _, _, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, .cell (felt_range _).1 (felt_range _).2 (by simp) trivial⟩, fun p => ?_⟩
    simp only [exit, List.map_cons, List.map_nil, felt_val, Bool.false_eq_true, ite_false, entry]
    unfold feltOpConst
    split
    · next div =>
      refine ⟨⟨_, _, rfl, safe div⟩, fun b ws rel => ?_⟩
      obtain ⟨rfl, q, rfl, eq⟩ := felt252Div_result (safe div) rel
      exact ⟨rfl, by rw [eq]; rfl⟩
    · exact only (LibfuncSem.atConst_det (felt252BinOp_det _) k) ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, rfl⟩

/-- `felt252_div`. -/
def feltDiv : Calc felt252Div where
  rc := false
  ins := [R 0 PRIME, NZ 0 PRIME]
  outs := [[R 0 PRIME]]
  run
    | [[x], [y]] => (0, 0, [[((((Felt.div? (Felt.ofInt x) (Felt.ofInt y)).getD 0) : Felt).val : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, _, _, _, h⟩ := h.one
    obtain ⟨y, _, rfl, _, _, ne, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, .cell (felt_range _).1 (felt_range _).2 (by simp) trivial⟩, fun p => ?_⟩
    simp only [exit, List.map_cons, List.map_nil, felt_val, Bool.false_eq_true, ite_false, entry]
    refine ⟨⟨_, _, rfl, ne rfl⟩, fun b ws rel => ?_⟩
    obtain ⟨rfl, q, rfl, eq⟩ := felt252Div_result (ne rfl) rel
    exact ⟨rfl, by rw [eq]; rfl⟩

/-- `bounded_int_add`, and any sum whose range the result type contains. -/
def add (a b c d e f : Int) (fit : e ≤ a + c ∧ b + d - 1 ≤ f) : Calc (felt252BinOp (· + ·)) where
  rc := false
  ins := [R a b, R c d]
  outs := [[R e f]]
  run
    | [[x], [y]] => (0, 0, [[x + y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, _, _, _, h⟩ := h.one
    obtain ⟨y, _, rfl, _, _, _, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => ?_⟩
    refine only (felt252BinOp_det _) ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, ?_⟩
    simp only [exit, List.map_cons, List.map_nil, TypedFlow.ofInt_add, Bool.false_eq_true, ite_false]

/-- `bounded_int_sub`. -/
def sub (a b c d e f : Int) (fit : e ≤ a - d + 1 ∧ b - c ≤ f) : Calc (felt252BinOp (· - ·)) where
  rc := false
  ins := [R a b, R c d]
  outs := [[R e f]]
  run
    | [[x], [y]] => (0, 0, [[x - y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, _, _, _, h⟩ := h.one
    obtain ⟨y, _, rfl, _, _, _, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => ?_⟩
    refine only (felt252BinOp_det _) ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, ?_⟩
    simp only [exit, List.map_cons, List.map_nil, TypedFlow.ofInt_sub, Bool.false_eq_true, ite_false]

/-- A product lies between the products of the ends. -/
theorem corners {a b c d l h : Int} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (low : l ≤ a * c ∧ l ≤ a * d ∧ l ≤ b * c ∧ l ≤ b * d) (high : a * c ≤ h ∧ a * d ≤ h ∧ b * c ≤ h ∧ b * d ≤ h) :
    l ≤ x * y ∧ x * y ≤ h := by
  -- For a fixed left factor the product lies between its values at the two ends of `y`.
  have line : ∀ z, (min (z * c) (z * d) ≤ z * y) ∧ z * y ≤ max (z * c) (z * d) := by
    intro z
    rcases Int.le_total 0 z with pos | neg
    · have := Int.mul_le_mul_of_nonneg_left hy.1 pos
      have := Int.mul_le_mul_of_nonneg_left hy.2 pos
      omega
    · have := Int.mul_le_mul_of_nonpos_left neg hy.1
      have := Int.mul_le_mul_of_nonpos_left neg hy.2
      omega
  have := line a
  have := line b
  rcases Int.le_total 0 y with pos | neg
  · have := Int.mul_le_mul_of_nonneg_right hx.1 pos
    have := Int.mul_le_mul_of_nonneg_right hx.2 pos
    omega
  · have := Int.mul_le_mul_of_nonpos_right hx.1 neg
    have := Int.mul_le_mul_of_nonpos_right hx.2 neg
    omega

/-- The result range contains the four products of the ends. -/
def Corners (a b c d e f : Int) : Prop :=
  (e ≤ a * c ∧ e ≤ a * (d - 1) ∧ e ≤ (b - 1) * c ∧ e ≤ (b - 1) * (d - 1)) ∧
    a * c ≤ f - 1 ∧ a * (d - 1) ≤ f - 1 ∧ (b - 1) * c ≤ f - 1 ∧ (b - 1) * (d - 1) ≤ f - 1

instance {a b c d e f : Int} : Decidable (Corners a b c d e f) := by unfold Corners; infer_instance

theorem Corners.fits {a b c d e f : Int} (h : Corners a b c d e f) (hx : a ≤ x ∧ x < b) (hy : c ≤ y ∧ y < d) :
    e ≤ x * y ∧ x * y < f := by
  have := corners (x := x) (y := y) (b := b - 1) (d := d - 1) (by omega) (by omega) h.1 h.2
  omega

/-- `bounded_int_mul`. -/
def mul (a b c d e f : Int) (fit : Corners a b c d e f) : Calc (felt252BinOp (· * ·)) where
  rc := false
  ins := [R a b, R c d]
  outs := [[R e f]]
  run
    | [[x], [y]] => (0, 0, [[x * y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have := fit.fits ⟨l, r⟩ ⟨l', r'⟩
    refine ⟨⟨_, rfl, .cell this.1 this.2 (by simp) trivial⟩, fun p => ?_⟩
    refine only (felt252BinOp_det _) ⟨_, _, rfl⟩ ⟨rfl, _, _, rfl, ?_⟩
    simp only [exit, List.map_cons, List.map_nil, TypedFlow.ofInt_mul, Bool.false_eq_true, ite_false]

/-- `uN_wide_mul`. -/
def wideMul (L : Nat) (e : Int) (fit : L ≤ 2 ^ 64 ∧ (L : Int) * L ≤ e) : Calc (uintWideMul L) where
  rc := false
  ins := [R 0 L, R 0 L]
  outs := [[R 0 e]]
  run
    | [[x], [y]] => (0, 0, [[x * y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have low := Int.mul_nonneg l l'
    have high : x * y < (L : Int) * L := Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt r') l)
      (Int.mul_lt_mul_of_pos_right r (by omega))
    have cap : (L : Int) * L ≤ 2 ^ 64 * 2 ^ 64 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have small : x * y < PRIME := by have := prime_big; omega
    have vx := val_int l (by have := prime_big; omega)
    have vy := val_int l' (by have := prime_big; omega)
    have vz := val_int low small
    refine ⟨⟨_, rfl, .cell low (by omega) (by simp) trivial⟩, fun p => ?_⟩
    refine only (uintWideMul_det L) ⟨_, _, rfl, by omega, by omega⟩ ⟨rfl, _, _, _, rfl, rfl, ?_⟩
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, vx, vy]
    exact vz

/-- `iN_wide_mul`. -/
def signedMul (a b e f : Int) (fit : (-(2 ^ 128) ≤ a ∧ b ≤ 2 ^ 128) ∧ Corners a b a b e f) : Calc intWideMul where
  rc := false
  ins := [R a b, R a b]
  outs := [[R e f]]
  run
    | [[x], [y]] => (0, 0, [[x * y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have := fit.2.fits ⟨l, r⟩ ⟨l', r'⟩
    refine ⟨⟨_, rfl, .cell this.1 this.2 (by simp) trivial⟩, fun p => ⟨⟨_, _, rfl⟩, ?_⟩⟩
    rintro b' ws ⟨rfl, _, _, e, rfl⟩
    cases e
    rw [asInt_ofInt (by omega) (by omega), asInt_ofInt (by omega) (by omega)]
    exact ⟨rfl, rfl⟩

/-- Zero tests. The other branch has the value at its `NonZero` type. -/
def isZero (a b c d : Int) (fit : c ≤ a ∧ b ≤ d) : Calc felt252IsZero where
  rc := false
  ins := [R a b]
  outs := [[], [NZ c d]]
  run
    | [[x]] => if Felt.ofInt x = 0 then (0, 0, []) else (1, 0, [[x]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    simp only
    split
    · next z => exact ⟨⟨_, rfl, trivial⟩, fun p => only felt252IsZero_det ⟨_, rfl⟩ ⟨_, rfl, .inl ⟨rfl, z, rfl⟩⟩⟩
    · next z =>
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (fun _ => z) trivial⟩,
        fun p => only felt252IsZero_det ⟨_, rfl⟩ ⟨_, rfl, .inr ⟨rfl, z, rfl⟩⟩⟩

/-- `u256_is_zero`. -/
def pairIsZero : Calc doubleIsZero where
  rc := false
  ins := [U2 false]
  outs := [[], [U2 true]]
  run
    | [[x, y]] => if Felt.ofInt x = 0 ∧ Felt.ofInt y = 0 then (0, 0, []) else (1, 0, [[x, y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, y, _, rfl, hx, hy, _, _, h⟩ := h.two
    cases h.nil
    simp only
    split
    · next z =>
      refine ⟨⟨_, rfl, trivial⟩, fun p => only doubleIsZero_det ⟨_, _, rfl⟩ (.inl ⟨rfl, ?_, rfl⟩)⟩
      simp [entry, z]
    · next z =>
      refine ⟨⟨_, rfl, ⟨⟨hx, hy, trivial⟩, fun _ => ?_, by simp⟩, trivial⟩,
        fun p => only doubleIsZero_det ⟨_, _, rfl⟩ (.inr ⟨rfl, ?_, rfl⟩)⟩
      · by_cases e : Felt.ofInt x = 0
        · exact ⟨y, by simp, fun e' => z ⟨e, e'⟩⟩
        · exact ⟨x, by simp, e⟩
      · simpa [entry] using z

/-- `uN_overflowing_add`. -/
def uadd (L : Nat) (fit : L ≤ 2 ^ 128) : Calc (uintOverflowingAdd L) where
  rc := true
  ins := [R 0 L, R 0 L]
  outs := [[R 0 L], [R 0 L]]
  run
    | [[x], [y]] => if x + y < L then (0, 1, [[x + y]]) else (1, 1, [[x + y - L]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int l (by omega)
    have vy := val_int l' (by omega)
    simp only
    split
    · have vz := val_int (x := x + y) (by omega) (by omega)
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (uintOverflowingAdd_det L)
        ⟨p, _, _, rfl, by omega, by omega⟩ ⟨p, _, _, _, rfl, rfl, .inl ⟨rfl, by omega, by omega⟩⟩⟩
    · have vz := val_int (x := x + y - L) (by omega) (by omega)
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (uintOverflowingAdd_det L)
        ⟨p, _, _, rfl, by omega, by omega⟩ ⟨p, _, _, _, rfl, rfl, .inr ⟨rfl, by omega, by omega⟩⟩⟩

/-- `uN_overflowing_sub`. -/
def usub (L : Nat) (fit : L ≤ 2 ^ 128) : Calc (uintOverflowingSub L) where
  rc := true
  ins := [R 0 L, R 0 L]
  outs := [[R 0 L], [R 0 L]]
  run
    | [[x], [y]] => if y ≤ x then (0, 1, [[x - y]]) else (1, 1, [[x + L - y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int l (by omega)
    have vy := val_int l' (by omega)
    simp only
    split
    · have vz := val_int (x := x - y) (by omega) (by omega)
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (uintOverflowingSub_det L)
        ⟨p, _, _, rfl, by omega, by omega⟩ ⟨p, _, _, _, rfl, rfl, .inl ⟨rfl, by omega, by omega⟩⟩⟩
    · have vz := val_int (x := x + L - y) (by omega) (by omega)
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (uintOverflowingSub_det L)
        ⟨p, _, _, rfl, by omega, by omega⟩ ⟨p, _, _, _, rfl, rfl, .inr ⟨rfl, by omega, by omega⟩⟩⟩

/-- Equality of two values of one range. -/
def eq (a b : Int) (fit : b - a ≤ PRIME) : Calc uintEq where
  rc := false
  ins := [R a b, R a b]
  outs := [[], []]
  run
    | [[x], [y]] => if x = y then (1, 0, []) else (0, 0, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    simp only
    split
    · next e => exact ⟨⟨_, rfl, trivial⟩, fun p => only uintEq_det ⟨_, _, rfl⟩ ⟨_, _, rfl, rfl, .inr ⟨rfl, by rw [e]⟩⟩⟩
    · next e =>
      exact ⟨⟨_, rfl, trivial⟩, fun p => only uintEq_det ⟨_, _, rfl⟩
        ⟨_, _, rfl, rfl, .inl ⟨rfl, fun same => e (ofInt_inj fit ⟨l, r⟩ ⟨l', r'⟩ same)⟩⟩⟩

/-- What a division may return: the ranges contain every quotient and remainder. -/
def Quotients (a b c d e f g h : Int) : Prop :=
  (0 ≤ a ∧ b ≤ PRIME ∧ 0 ≤ c ∧ d ≤ PRIME) ∧ (e ≤ 0 ∨ e ≤ a / (d - 1)) ∧ (b - 1) / max 1 c < f ∧ g ≤ 0 ∧ d - 1 ≤ h

instance {a b c d e f g h : Int} : Decidable (Quotients a b c d e f g h) := by unfold Quotients; infer_instance

theorem Quotients.fits {a b c d e f g h : Int} (q : Quotients a b c d e f g h) (hx : a ≤ x ∧ x < b)
    (hy : c ≤ y ∧ y < d) (pos : 0 < y) : (e ≤ x / y ∧ x / y < f) ∧ g ≤ x % y ∧ x % y < h := by
  obtain ⟨⟨a0, _, c0, _⟩, low, high, g0, h0⟩ := q
  have x0 : 0 ≤ x := Int.le_trans a0 hx.1
  have rem := Int.emod_nonneg x (Int.ne_of_gt pos)
  have small := Int.emod_lt_of_pos x pos
  have q0 := Int.ediv_nonneg x0 (Int.le_of_lt pos)
  refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
  · rcases low with low | low
    · omega
    · have one : a / (d - 1) ≤ x / (d - 1) := Int.ediv_le_ediv (by omega) hx.1
      have two : x / (d - 1) ≤ x / y := by
        apply (Int.le_ediv_iff_mul_le pos).mpr
        have := Int.ediv_mul_le x (b := d - 1) (by omega)
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (Int.ediv_nonneg x0 (by omega))) this
      omega
  · have m : max 1 c ≤ y := by omega
    have : x / y ≤ (b - 1) / max 1 c := by
      apply (Int.le_ediv_iff_mul_le (by omega)).mpr
      have := Int.ediv_mul_le x (b := y) (Int.ne_of_gt pos)
      have := Int.mul_le_mul_of_nonneg_left m q0
      omega
    omega

/-- The quotient and the remainder as cells. -/
theorem quotient_cells (hx : 0 ≤ x ∧ x < PRIME) (hy : 0 < y ∧ y < PRIME) :
    (Felt.ofInt (x / y)).val = (Felt.ofInt x).val / (Felt.ofInt y).val ∧
      (Felt.ofInt (x % y)).val = (Felt.ofInt x).val % (Felt.ofInt y).val := by
  have vx := val_int hx.1 hx.2
  have vy := val_int (Int.le_of_lt hy.1) hy.2
  have q0 := Int.ediv_nonneg hx.1 (Int.le_of_lt hy.1)
  have q1 := Int.ediv_le_self y hx.1
  have r0 := Int.emod_nonneg x (Int.ne_of_gt hy.1)
  have r1 := Int.emod_lt_of_pos x hy.1
  constructor <;> apply Int.ofNat_inj.mp
  · rw [Int.natCast_ediv, vx, vy, val_int q0 (by omega)]
  · rw [Int.natCast_emod, vx, vy, val_int r0 (by omega)]

private theorem positive (l : 0 ≤ y) (ne : Felt.ofInt y ≠ 0) : 0 < y := by
  rcases Int.lt_or_eq_of_le l with h | rfl
  · exact h
  · exact absurd rfl ne

private def divide (x y : Int) (uses : Nat) : Nat × Nat × List (List Int) := (0, uses, [[x / y], [x % y]])

/-- Division with a divisor that is not zero, and three range checks. -/
def divmod (N D : Nat) (a b c d e f g h : Int) (fit : Quotients a b c d e f g h ∧ b ≤ N ∧ d ≤ D) :
    Calc (rangedDivmod N D) where
  rc := true
  ins := [R a b, NZ c d]
  outs := [[R e f, R g h]]
  run
    | [[x], [y]] => divide x y 3
    | _ => (0, 0, [])
  ok xss good := by
    obtain ⟨x, _, rfl, l, r, _, good⟩ := good.one
    obtain ⟨y, _, rfl, l', r', ne, good⟩ := good.one
    cases good.nil
    obtain ⟨fit, _, _⟩ := fit
    have pos := positive (Int.le_trans fit.1.2.2.1 l') (ne rfl)
    have bounds := fit.fits ⟨l, r⟩ ⟨l', r'⟩ pos
    obtain ⟨⟨_, _, _, _⟩, _⟩ := fit
    have cells := quotient_cells (x := x) (y := y) (by omega) (by omega)
    have vx := val_int (x := x) (by omega) (by omega)
    have vy := val_int (x := y) (by omega) (by omega)
    refine ⟨⟨_, rfl, .cell bounds.1.1 bounds.1.2 (by simp) (.cell bounds.2.1 bounds.2.2 (by simp) trivial)⟩, fun p => ?_⟩
    exact only (rangedDivmod_det N D) ⟨p, _, _, rfl, by omega, by omega, by omega⟩
      ⟨rfl, p, _, _, _, _, rfl, rfl, cells.1, cells.2⟩

/-- The same with four range checks. -/
def wideDivmod (N D : Nat) (a b c d e f g h : Int) (fit : Quotients a b c d e f g h ∧ b ≤ N ∧ d ≤ D) :
    Calc (fourCheckDivmod N D) where
  rc := true
  ins := [R a b, NZ c d]
  outs := [[R e f, R g h]]
  run
    | [[x], [y]] => divide x y 4
    | _ => (0, 0, [])
  ok xss good := by
    obtain ⟨x, _, rfl, l, r, _, good⟩ := good.one
    obtain ⟨y, _, rfl, l', r', ne, good⟩ := good.one
    cases good.nil
    obtain ⟨fit, _, _⟩ := fit
    have pos := positive (Int.le_trans fit.1.2.2.1 l') (ne rfl)
    have bounds := fit.fits ⟨l, r⟩ ⟨l', r'⟩ pos
    obtain ⟨⟨_, _, _, _⟩, _⟩ := fit
    have cells := quotient_cells (x := x) (y := y) (by omega) (by omega)
    have vx := val_int (x := x) (by omega) (by omega)
    have vy := val_int (x := y) (by omega) (by omega)
    refine ⟨⟨_, rfl, .cell bounds.1.1 bounds.1.2 (by simp) (.cell bounds.2.1 bounds.2.2 (by simp) trivial)⟩, fun p => ?_⟩
    exact only (fourCheckDivmod_det N D) ⟨p, _, _, rfl, by omega, by omega, by omega⟩
      ⟨rfl, p, _, _, _, _, rfl, rfl, cells.1, cells.2⟩

/-- Division by the only value `d` of the divisor type. -/
def divconst (N d : Nat) (a b e f g h : Int) (fit : Quotients a b d (d + 1) e f g h ∧ b ≤ N ∧ 0 < d) :
    Calc (constantDivmod N d) where
  rc := true
  ins := [R a b, NZ d (d + 1)]
  outs := [[R e f, R g h]]
  run
    | [[x], [y]] => divide x y 3
    | _ => (0, 0, [])
  ok xss good := by
    obtain ⟨x, _, rfl, l, r, _, good⟩ := good.one
    obtain ⟨y, _, rfl, l', r', ne, good⟩ := good.one
    cases good.nil
    obtain ⟨fit, _, _⟩ := fit
    have pos : 0 < y := by omega
    have bounds := fit.fits ⟨l, r⟩ ⟨l', r'⟩ pos
    obtain ⟨⟨_, _, _, _⟩, _⟩ := fit
    have cells := quotient_cells (x := x) (y := y) (by omega) (by omega)
    have vx := val_int (x := x) (by omega) (by omega)
    have vy := val_int (x := y) (by omega) (by omega)
    refine ⟨⟨_, rfl, .cell bounds.1.1 bounds.1.2 (by simp) (.cell bounds.2.1 bounds.2.2 (by simp) trivial)⟩, fun p => ?_⟩
    exact only (constantDivmod_det N d) ⟨p, _, _, rfl, by omega, by omega, by omega⟩
      ⟨rfl, p, _, _, _, _, rfl, rfl, cells.1, cells.2⟩

/-- Remove one end of a range. -/
def trim (t a b c d : Int) (fit : (c ≤ a ∨ (t = a ∧ c = a + 1)) ∧ (b ≤ d ∨ (t = d ∧ b = d + 1))) :
    Calc (boundedTrim t) where
  rc := false
  ins := [R a b]
  outs := [[], [R c d]]
  run
    | [[x]] => if Felt.ofInt x = Felt.ofInt t then (0, 0, []) else (1, 0, [[x]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    simp only
    split
    · next e => exact ⟨⟨_, rfl, trivial⟩, fun p => only (boundedTrim_det t) ⟨_, rfl⟩ ⟨_, rfl, .inl ⟨rfl, e, rfl⟩⟩⟩
    · next e =>
      have : x ≠ t := fun h => e (by rw [h])
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩,
        fun p => only (boundedTrim_det t) ⟨_, rfl⟩ ⟨_, rfl, .inr ⟨rfl, e, rfl⟩⟩⟩

/-- The same integer at a wider type, or its residue as a `felt252`. A result that is not zero needs a
range without zero, or an operand that is not zero. -/
def convert (nz nz' : Bool) (a b c d : Int) (fit : ((c ≤ a ∧ b ≤ d) ∨ (c = 0 ∧ d = PRIME)) ∧
    (nz' = true → nz = true ∨ (-(PRIME : Int) < a ∧ b ≤ PRIME ∧ (0 < a ∨ b ≤ 0)))) : Calc passthrough where
  rc := false
  ins := [⟨[(a, b)], nz, false⟩]
  outs := [[⟨[(c, d)], nz', false⟩]]
  run
    | [[x]] => (0, 0, [[if c ≤ a ∧ b ≤ d then x else ((Felt.ofInt x).val : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, ne, h⟩ := h.one
    cases h.nil
    have same : Felt.ofInt (if c ≤ a ∧ b ≤ d then x else ((Felt.ofInt x).val : Int)) = Felt.ofInt x := by
      split
      · rfl
      · exact felt_val _
    refine ⟨⟨_, rfl, .cell ?_ ?_ ?_ trivial⟩, fun p => only passthrough_det trivial ⟨rfl, ?_⟩⟩
    · split
      · omega
      · have := felt_range (Felt.ofInt x)
        omega
    · split
      · omega
      · have := felt_range (Felt.ofInt x)
        omega
    · intro z
      rw [same]
      rcases fit.2 z with z | z
      · exact ne z
      · rw [Ne, ofInt_zero_iff (by omega) (by omega)]
        omega
    · simp only [exit, entry, List.map_cons, List.map_nil, same, Bool.false_eq_true, ite_false]

/-- Unsigned `downcast`. -/
def downcast (F T : Nat) (a b c d : Int) (fit : (0 ≤ a ∧ b ≤ F ∧ F ≤ 2 ^ 128) ∧ c ≤ 0 ∧ T ≤ d) :
    Calc (Sierra.downcast F T) where
  rc := true
  ins := [R a b]
  outs := [[R c d], []]
  run
    | [[x]] => if x < T then (0, 1, [[x]]) else (1, 1, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int (x := x) (by omega) (by omega)
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (downcast_det F T)
        ⟨p, _, rfl, by omega⟩ ⟨p, _, rfl, .inl ⟨rfl, by omega, rfl⟩⟩⟩
    · exact ⟨⟨_, rfl, trivial⟩, fun p => only (downcast_det F T) ⟨p, _, rfl, by omega⟩
        ⟨p, _, rfl, .inr ⟨rfl, by omega, rfl⟩⟩⟩

/-- `downcast` between ranges with one positive lower end. -/
def downcastPositive (lower F T : Nat) (a b c d : Int) (fit : (lower ≤ a ∧ b ≤ F ∧ F ≤ 2 ^ 128) ∧ c ≤ lower ∧ T ≤ d) :
    Calc (positiveCast lower F T) where
  rc := true
  ins := [R a b]
  outs := [[R c d], []]
  run
    | [[x]] => if x < T then (0, 1, [[x]]) else (1, 1, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int (x := x) (by omega) (by omega)
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (positiveCast_det lower F T)
        ⟨p, _, rfl, by omega, by omega⟩ ⟨p, _, rfl, by omega, .inl ⟨rfl, by omega, rfl⟩⟩⟩
    · exact ⟨⟨_, rfl, trivial⟩, fun p => only (positiveCast_det lower F T) ⟨p, _, rfl, by omega, by omega⟩
        ⟨p, _, rfl, by omega, .inr ⟨rfl, by omega, rfl⟩⟩⟩

/-- Signed `downcast` with a check at each end. -/
def downcastSigned (e f a b c d : Int) (fit : (-(2 ^ 128) ≤ a ∧ b ≤ 2 ^ 128) ∧ c ≤ e ∧ f ≤ d) :
    Calc (downcastBoth e f) where
  rc := true
  ins := [R a b]
  outs := [[R c d], []]
  run
    | [[x]] => if e ≤ x ∧ x < f then (0, 2, [[x]]) else (1, 1, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have pre : machineInteger (Felt.ofInt x) := by unfold machineInteger; omega
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (downcastBoth_det e f)
        ⟨p, _, rfl, pre⟩ ⟨p, _, rfl, .inl ⟨rfl, by omega, by omega, rfl⟩⟩⟩
    · exact ⟨⟨_, rfl, trivial⟩, fun p => only (downcastBoth_det e f) ⟨p, _, rfl, pre⟩
        ⟨p, _, rfl, .inr ⟨rfl, by omega, rfl⟩⟩⟩

/-- Signed `downcast` to a type from zero on that contains every positive operand. -/
def downcastSign (limit a b c d : Int) (fit : (-(2 ^ 128) ≤ a ∧ b ≤ 2 ^ 128 ∧ b ≤ limit) ∧ c ≤ 0 ∧ b ≤ d) :
    Calc (downcastNonnegative limit) where
  rc := true
  ins := [R a b]
  outs := [[R c d], []]
  run
    | [[x]] => if 0 ≤ x then (0, 1, [[x]]) else (1, 1, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have pre : machineInteger (Felt.ofInt x) := by unfold machineInteger; omega
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (downcastNonnegative_det limit)
        ⟨p, _, rfl, pre, by omega⟩ ⟨p, _, rfl, .inl ⟨rfl, by omega, by omega, rfl⟩⟩⟩
    · exact ⟨⟨_, rfl, trivial⟩, fun p => only (downcastNonnegative_det limit) ⟨p, _, rfl, pre, by omega⟩
        ⟨p, _, rfl, .inr ⟨rfl, by omega, rfl⟩⟩⟩

/-- `bounded_int_constrain`: the same integer, below the bound or from it on. -/
def constrain (bound a b c d e f : Int) (nz : Bool)
    (fit : (-(2 ^ 128) ≤ a ∧ b ≤ 2 ^ 128) ∧ (c ≤ a ∧ bound ≤ d) ∧ e ≤ bound ∧ b ≤ f) : Calc (constrainInt bound) where
  rc := true
  ins := [⟨[(a, b)], nz, false⟩]
  outs := [[⟨[(c, d)], nz, false⟩], [⟨[(e, f)], nz, false⟩]]
  run
    | [[x]] => if x < bound then (0, 1, [[x]]) else (1, 1, [[x]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, ne, h⟩ := h.one
    cases h.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have pre : machineInteger (Felt.ofInt x) := by unfold machineInteger; omega
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) ne trivial⟩, fun p => only (constrainInt_det bound)
        ⟨p, _, rfl, pre⟩ ⟨p, _, rfl, rfl, .inl ⟨rfl, by omega⟩⟩⟩
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) ne trivial⟩, fun p => only (constrainInt_det bound)
        ⟨p, _, rfl, pre⟩ ⟨p, _, rfl, rfl, .inr ⟨rfl, by omega⟩⟩⟩

/-- `iN_overflowing_add_impl` and `iN_overflowing_sub_impl`. -/
def signed (minus : Bool) (h : Int) (fit : 0 < h ∧ h ≤ 2 ^ 127) : Calc (signedOverflow minus h) where
  rc := true
  ins := [R (-h) h, R (-h) h]
  outs := [[R (-h) h], [R (-h) h], [R (-h) h]]
  run
    | [[x], [y]] =>
      let z := if minus then x - y else x + y
      if z < -h then (1, 1, [[z + 2 * h]]) else if h ≤ z then (2, 1, [[z - 2 * h]]) else (0, signedChecks h, [[z]])
    | _ => (0, 0, [])
  ok xss good := by
    obtain ⟨x, _, rfl, l, r, _, good⟩ := good.one
    obtain ⟨y, _, rfl, l', r', _, good⟩ := good.one
    cases good.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have vy := asInt_ofInt (n := y) (by omega) (by omega)
    have vz : signedOp minus (Felt.ofInt x) (Felt.ofInt y) = if minus then x - y else x + y := by
      unfold signedOp; rw [vx, vy]
    have bounds : -(2 * h) ≤ (if minus then x - y else x + y) ∧ (if minus then x - y else x + y) < 2 * h := by
      split <;> omega
    have pre : ∀ p, (signedOverflow minus h).pre (entry true p [[Felt.ofInt x], [Felt.ofInt y]]) := fun p =>
      ⟨p, _, _, rfl, by omega, by omega, by omega, by omega⟩
    simp only
    generalize (if minus then x - y else x + y) = z at vz bounds ⊢
    split
    · refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (signedOverflow_det minus h fit.1) (pre p)
        ⟨p, _, _, rfl, ?_⟩⟩
      rw [vz]
      exact .inr (.inl ⟨rfl, by omega, rfl⟩)
    · split
      · refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩,
          fun p => only (signedOverflow_det minus h fit.1) (pre p) ⟨p, _, _, rfl, ?_⟩⟩
        rw [vz]
        exact .inr (.inr ⟨rfl, by omega, rfl⟩)
      · refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩,
          fun p => only (signedOverflow_det minus h fit.1) (pre p) ⟨p, _, _, rfl, ?_⟩⟩
        rw [vz]
        exact .inl ⟨rfl, by omega, by omega, rfl⟩

/-- `iN_diff`: the difference as an unsigned integer, or wrapped once. -/
def diff (L : Nat) (a b : Int) (fit : (-(2 ^ 128) ≤ a ∧ b ≤ 2 ^ 128) ∧ b - a ≤ L) : Calc (intDiff L) where
  rc := true
  ins := [R a b, R a b]
  outs := [[R 0 L], [R 0 L]]
  run
    | [[x], [y]] => if y ≤ x then (0, 1, [[x - y]]) else (1, 1, [[x - y + L]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have vy := asInt_ofInt (n := y) (by omega) (by omega)
    have pre : ∀ p, (intDiff L).pre (entry true p [[Felt.ofInt x], [Felt.ofInt y]]) := fun p =>
      ⟨p, _, _, rfl, by unfold Near; omega⟩
    simp only
    split
    · refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (intDiff_det L) (pre p)
        ⟨p, _, _, rfl, ?_⟩⟩
      rw [vx, vy]
      exact .inl ⟨rfl, by omega, rfl⟩
    · refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only (intDiff_det L) (pre p)
        ⟨p, _, _, rfl, ?_⟩⟩
      rw [vx, vy]
      exact .inr ⟨rfl, by omega, rfl⟩

/-- `u128s_from_felt252`: one word, or the high and the low one. -/
def words : Calc uint128sFromFelt where
  rc := true
  ins := [R 0 PRIME]
  outs := [[U], [U, U]]
  run
    | [[x]] => if x < 2 ^ 128 then (0, 1, [[x]]) else (1, 3, [[x / 2 ^ 128], [x % 2 ^ 128]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have vx := val_int l r
    simp only
    split
    · exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only uint128sFromFelt_det
        ⟨p, _, rfl⟩ ⟨p, _, rfl, .inl ⟨rfl, rfl, by omega⟩⟩⟩
    · have top : x < 2 ^ 252 := by rw [PRIME_eq] at r; omega
      have big := prime_big
      have vh := val_int (x := x / 2 ^ 128) (by omega) (by omega)
      have vl := val_int (x := x % 2 ^ 128) (by omega) (by omega)
      exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) (.cell (by omega) (by omega) (by simp) trivial)⟩,
        fun p => only uint128sFromFelt_det ⟨p, _, rfl⟩
          ⟨p, _, rfl, .inr ⟨rfl, _, _, rfl, by omega, by omega, by omega⟩⟩⟩

private theorem shifted {v len shift : Nat} (h : v < len) :
    -(shift : Int) ≤ (v : Int) - shift ∧ (v : Int) - shift < (len : Int) - shift := by omega

/-- `*_try_from_felt252`: the integer of the range `[-shift, len - shift)` that the cell encodes. -/
def interval (shift len s f : Nat) : Calc (intoInterval shift len s f) where
  rc := true
  ins := [R 0 PRIME]
  outs := [[R (-shift) (len - shift)], []]
  run
    | [[x]] =>
      let v := (Felt.ofInt x + Felt.ofInt shift).val
      if v < len then (0, s, [[(v : Int) - shift]]) else (1, f, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    simp only
    split
    · next small =>
      refine ⟨⟨_, rfl, .cell (shifted small).1 (shifted small).2 (by simp) trivial⟩, fun p => only (intoInterval_det shift len s f)
        ⟨p, _, rfl⟩ ⟨p, _, rfl, .inl ⟨rfl, ?_, small⟩⟩⟩
      have back : Felt.ofInt (((Felt.ofInt x + Felt.ofInt shift).val : Int) - shift) = Felt.ofInt x := by
        rw [TypedFlow.ofInt_sub, felt_val, ← TypedFlow.ofInt_add, ← TypedFlow.ofInt_sub, Int.add_sub_cancel]
      simp only [exit, List.map_cons, List.map_nil, ite_true, back]
    · next large =>
      exact ⟨⟨_, rfl, trivial⟩, fun p => only (intoInterval_det shift len s f) ⟨p, _, rfl⟩
        ⟨p, _, rfl, .inr ⟨rfl, rfl, Nat.le_of_not_lt large⟩⟩⟩

/-- `downcast` from `felt252` to a small signed or unsigned range. -/
def fromField (a b : Int) (fit : b - a ≤ PRIME) : Calc (fieldDowncast a b) where
  rc := true
  ins := [R 0 PRIME]
  outs := [[R a b], []]
  run
    | [[x]] =>
      let v := a + (((Felt.ofInt x).val : Int) - a) % PRIME
      if v < b then (0, 2, [[v]]) else (1, 3, [])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have vx := val_int l r
    have pos : (0 : Int) < PRIME := by decide
    have low := Int.emod_nonneg (((Felt.ofInt x).val : Int) - a) (Int.ne_of_gt pos)
    have back : Felt.ofInt (a + (((Felt.ofInt x).val : Int) - a) % PRIME) = Felt.ofInt x := by
      apply Fin.ext
      rw [Felt.val_ofInt, vx]
      rw [Felt.val_ofInt]
      congr 1
      rw [Int.add_emod_emod]
      congr 1
      omega
    simp only
    split
    · next small =>
      refine ⟨⟨_, rfl, .cell (by omega) small (by simp) trivial⟩, fun p => only (fieldDowncast_det a b)
        ⟨p, _, rfl⟩ ⟨p, _, rfl, .inl ⟨rfl, ?_, _, by omega, small, back.symm⟩⟩⟩
      simp only [exit, List.map_cons, List.map_nil, ite_true, back]
    · next large =>
      refine ⟨⟨_, rfl, trivial⟩, fun p => only (fieldDowncast_det a b) ⟨p, _, rfl⟩
        ⟨p, _, rfl, .inr ⟨rfl, rfl, ?_⟩⟩⟩
      rintro ⟨i, li, ri, e⟩
      rw [e] at large
      have e' : a + (((Felt.ofInt i).val : Int) - a) % PRIME = i := by
        rw [Felt.val_ofInt]
        simp only [PRIME_eq] at *
        omega
      omega

private theorem floorRoot (x : Nat) : FloorRoot x (Nat.sqrt x) := ⟨Nat.sqrt_le x, Nat.lt_succ_sqrt x⟩

/-- `uN_sqrt`. -/
def sqrt (a b : Int) (m : Nat) (fit : 0 ≤ a ∧ b ≤ 2 ^ 128 ∧ b ≤ (m : Int) * m ∧ m ≤ 2 ^ 128) : Calc uintSqrt where
  rc := true
  ins := [R a b]
  outs := [[R 0 m]]
  run
    | [[x]] => (0, 4, [[(Nat.sqrt x.toNat : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int (x := x) (by omega) (by omega)
    have root := floorRoot x.toNat
    have small : Nat.sqrt x.toNat < m := Nat.lt_of_not_ge fun ge => by
      have := Nat.mul_self_le_mul_self ge
      have := root.1
      have : ((m * m : Nat) : Int) ≤ x.toNat := Int.ofNat_le.mpr (by omega)
      rw [Int.natCast_mul] at this
      omega
    have vr := val_int (x := (Nat.sqrt x.toNat : Int)) (by omega) (by omega)
    refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only uintSqrt_det
      ⟨p, _, rfl, by omega⟩ ⟨rfl, p, _, _, rfl, rfl, ?_⟩⟩
    rwa [show (Felt.ofInt x).val = x.toNat by omega, show (Felt.ofInt (Nat.sqrt x.toNat : Int)).val = Nat.sqrt x.toNat by omega]

/-- `u256_sqrt`. -/
def pairSqrt : Calc doubleRoot where
  rc := true
  ins := [U2 false]
  outs := [[U]]
  run
    | [[x, y]] => (0, 7, [[(Nat.sqrt (x + y * 2 ^ 128).toNat : Int)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, y, _, rfl, hx, hy, _, _, h⟩ := h.two
    cases h.nil
    have big := prime_big
    have vx := val_int hx.1 (by omega)
    have vy := val_int hy.1 (by omega)
    have root := floorRoot (x + y * 2 ^ 128).toNat
    have small : Nat.sqrt (x + y * 2 ^ 128).toNat < 2 ^ 128 := Nat.lt_of_not_ge fun ge => by
      have := Nat.mul_self_le_mul_self ge
      have := root.1
      omega
    have vr := val_int (x := (Nat.sqrt (x + y * 2 ^ 128).toNat : Int)) (by omega) (by omega)
    refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only doubleRoot_det
      ⟨p, _, _, rfl, by omega, by omega⟩ ⟨rfl, p, _, _, _, rfl, rfl, by omega, ?_⟩⟩
    have wide : wideValue (Felt.ofInt x) (Felt.ofInt y) = (x + y * 2 ^ 128).toNat := by unfold wideValue; omega
    rw [wide, Int.ofNat_inj.mp vr]
    exact root

/-! ## Products and the tokens that check them -/

/-- A product of two words. -/
theorem product_range (hx : 0 ≤ x ∧ x < 2 ^ 128) (hy : 0 ≤ y ∧ y < 2 ^ 128) : 0 ≤ x * y ∧ x * y < 2 ^ 128 * 2 ^ 128 :=
  ⟨Int.mul_nonneg hx.1 hy.1, Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hy.2) hx.1)
    (Int.mul_lt_mul_of_pos_right hx.2 (by decide))⟩

/-- The token of a product: the factors, and the two halves. -/
def token (x y : Int) : List Int := [x, y, x * y / 2 ^ 128, x * y % 2 ^ 128]

theorem token_ok (hx : 0 ≤ x ∧ x < 2 ^ 128) (hy : 0 ≤ y ∧ y < 2 ^ 128) :
    MulOK (Felt.ofInt x) (Felt.ofInt y) (Felt.ofInt (x * y / 2 ^ 128)) (Felt.ofInt (x * y % 2 ^ 128)) := by
  have big := prime_big
  have range := product_range hx hy
  have vx := val_int hx.1 (by omega)
  have vy := val_int hy.1 (by omega)
  have vh := val_int (x := x * y / 2 ^ 128) (by omega) (by omega)
  have vl := val_int (x := x * y % 2 ^ 128) (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, vx, vy]
  omega

theorem token_has (hx : 0 ≤ x ∧ x < 2 ^ 128) (hy : 0 ≤ y ∧ y < 2 ^ 128) : Product.Has (token x y) := by
  have big := prime_big
  have range := product_range hx hy
  exact ⟨⟨hx, hy, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, by simp, by simp⟩

/-- `u128_guarantee_mul`, whose token is checked by the statements that follow it. -/
def mulGuarantee : Calc guaranteedMul where
  rc := false
  ins := [U, U]
  outs := [[U, U, Product]]
  run
    | [[x], [y]] => (0, 0, [[x * y / 2 ^ 128], [x * y % 2 ^ 128], token x y])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have range := product_range ⟨l, r⟩ ⟨l', r'⟩
    have vx := val_int l (by omega)
    have vy := val_int l' (by omega)
    exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) (.cell (by omega) (by omega) (by simp)
      ⟨token_has ⟨l, r⟩ ⟨l', r'⟩, trivial⟩)⟩, fun p => only guaranteedMul_det ⟨_, _, rfl, by omega, by omega⟩
      ⟨rfl, _, _, _, _, rfl, rfl, token_ok ⟨l, r⟩ ⟨l', r'⟩⟩⟩

private theorem has_product {xs : List Int} (h : Product.Has xs) : ∃ a b hi lo, xs = [a, b, hi, lo] ∧
    (0 ≤ a ∧ a < 2 ^ 128) ∧ (0 ≤ b ∧ b < 2 ^ 128) := by
  match xs, h.1 with
  | [a, b, hi, lo], r => exact ⟨a, b, hi, lo, rfl, r.1, r.2.1⟩

/-- `u128_mul_guarantee_verify`. -/
def mulVerify : Calc verifyMul where
  rc := true
  ins := [Product]
  outs := [[]]
  run _ := (0, 9, [])
  ok xss h := by
    obtain ⟨xs, _, rfl, one, h⟩ := h.cons
    cases h.nil
    obtain ⟨a, b, hi, lo, rfl, ha, hb⟩ := has_product one
    have big := prime_big
    have va := val_int ha.1 (by omega)
    have vb := val_int hb.1 (by omega)
    refine ⟨⟨_, rfl, trivial⟩, fun p => ⟨⟨_, _, _, _, _, rfl, by omega, by omega⟩, ?_⟩⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, e, rfl, _⟩
    cases e
    exact ⟨rfl, rfl⟩

/-- `u128_to_u32_guarantees`, whose tokens are checked by the statements that follow it. -/
def wordGuarantees : Calc guaranteedWords where
  rc := false
  ins := [U]
  outs := [[R 0 (2 ^ 32), R 0 (2 ^ 32), R 0 (2 ^ 32), R 0 (2 ^ 32)]]
  run
    | [[x]] => (0, 0, [[x % 2 ^ 32], [x / 2 ^ 32 % 2 ^ 32], [x / 2 ^ 64 % 2 ^ 32], [x / 2 ^ 96]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have big := prime_big
    have vx := val_int l (by omega)
    have v0 := val_int (x := x % 2 ^ 32) (by omega) (by omega)
    have v1 := val_int (x := x / 2 ^ 32 % 2 ^ 32) (by omega) (by omega)
    have v2 := val_int (x := x / 2 ^ 64 % 2 ^ 32) (by omega) (by omega)
    have v3 := val_int (x := x / 2 ^ 96) (by omega) (by omega)
    exact ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) (.cell (by omega) (by omega) (by simp)
      (.cell (by omega) (by omega) (by simp) (.cell (by omega) (by omega) (by simp) trivial)))⟩,
      fun p => only guaranteedWords_det ⟨_, rfl, by omega⟩ ⟨rfl, _, _, _, _, _, rfl, rfl, by omega, by omega, by omega,
        by omega, by omega⟩⟩

/-- `bounded_int_guarantee_verify` for `u32`. -/
def wordVerify (a b : Int) : Calc verifyU32 where
  rc := true
  ins := [R a b]
  outs := [[]]
  run _ := (0, 2, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    refine ⟨⟨_, rfl, trivial⟩, fun p => ⟨⟨_, _, rfl⟩, ?_⟩⟩
    rintro _ _ ⟨rfl, _, _, e, rfl, _⟩
    cases e
    exact ⟨rfl, rfl⟩

private theorem nonzero_pair (hx : 0 ≤ x) (hy : 0 ≤ y) (ne : Felt.ofInt x ≠ 0 ∨ Felt.ofInt y ≠ 0) :
    0 < x + y * 2 ^ 128 := by
  rcases ne with ne | ne
  · have := positive hx ne; omega
  · have := positive hy ne; omega

/-- `u256_safe_divmod`, whose token is checked by the statements that follow it. -/
def pairDivmod : Calc guaranteedDoubleDiv where
  rc := true
  ins := [U2 false, U2 true]
  outs := [[U2 false, U2 false, Product]]
  run
    | [[x, y], [d, e]] =>
      let q := (x + y * 2 ^ 128) / (d + e * 2 ^ 128)
      let r := (x + y * 2 ^ 128) % (d + e * 2 ^ 128)
      (0, 6, [[q % 2 ^ 128, q / 2 ^ 128], [r % 2 ^ 128, r / 2 ^ 128], token (q % 2 ^ 128) d])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, y, _, rfl, hx, hy, _, _, h⟩ := h.two
    obtain ⟨d, e, _, rfl, hd, he, ne, _, h⟩ := h.two
    cases h.nil
    have big := prime_big
    have pos := nonzero_pair hd.1 he.1 (ne rfl)
    simp only
    generalize hN : x + y * 2 ^ 128 = N
    generalize hD : d + e * 2 ^ 128 = D
    rw [hD] at pos
    have q0 := Int.ediv_nonneg (a := N) (b := D) (by omega) (by omega)
    have q1 := Int.ediv_le_self (a := N) D (by omega)
    have r0 := Int.emod_nonneg N (Int.ne_of_gt pos)
    have r1 := Int.emod_lt_of_pos N pos
    have vx := val_int hx.1 (by omega)
    have vy := val_int hy.1 (by omega)
    have vd := val_int hd.1 (by omega)
    have ve := val_int he.1 (by omega)
    have wn : ((wideValue (Felt.ofInt x) (Felt.ofInt y) : Nat) : Int) = N := by unfold wideValue; omega
    have wd : ((wideValue (Felt.ofInt d) (Felt.ofInt e) : Nat) : Int) = D := by unfold wideValue; omega
    generalize hq : N / D = q at *
    generalize hr : N % D = r at *
    have v0 := val_int (x := q % 2 ^ 128) (by omega) (by omega)
    have v1 := val_int (x := q / 2 ^ 128) (by omega) (by omega)
    have v2 := val_int (x := r % 2 ^ 128) (by omega) (by omega)
    have v3 := val_int (x := r / 2 ^ 128) (by omega) (by omega)
    have small : 0 ≤ q % 2 ^ 128 ∧ q % 2 ^ 128 < 2 ^ 128 := by omega
    refine ⟨⟨_, rfl, ⟨⟨small, ⟨by omega, by omega⟩, trivial⟩, by simp, by simp⟩,
      ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, by simp, by simp⟩, token_has small hd, trivial⟩,
      fun p => only guaranteedDoubleDiv_det ⟨p, _, _, _, _, rfl, by omega, by omega, by omega, by omega, by omega⟩
        ⟨rfl, p, _, _, _, _, _, _, _, _, _, _, rfl, rfl, token_ok small hd,
          by omega, by omega, by omega, by omega, ?_, ?_⟩⟩
    · apply Int.ofNat_inj.mp
      rw [Int.natCast_ediv, wn, wd, hq]
      unfold wideValue
      omega
    · apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, wn, wd, hr]
      unfold wideValue
      omega

/-! ## Integer ranges and addresses -/

/-- Four values from a group of four. -/
private theorem four_of (h : Fits (U4 :: ls) xss) : ∃ x y z w rest, xss = [x, y, z, w] :: rest ∧
    (0 ≤ x ∧ x < 2 ^ 128) ∧ (0 ≤ y ∧ y < 2 ^ 128) ∧ (0 ≤ z ∧ z < 2 ^ 128) ∧ (0 ≤ w ∧ w < 2 ^ 128) ∧ Fits ls rest := by
  obtain ⟨xs, rest, rfl, ⟨r, _, _⟩, tail⟩ := h.cons
  match xs, r with
  | [x, y, z, w], r => exact ⟨x, y, z, w, rest, rfl, r.1, r.2.1, r.2.2.1, r.2.2.2.1, tail⟩

/-- The base of the limbs. -/
private abbrev k : Int := 2 ^ 128

/-- `u512_safe_divmod_by_u256`, whose five tokens are checked by the statements that follow it. -/
def quadDivmod : Calc guaranteedQuadDiv where
  rc := true
  ins := [U4, U2 true]
  outs := [[U4, U2 false, Product, Product, Product, Product, Product]]
  run
    | [[x, y, z, w], [d, e]] =>
      let n := x + y * k + z * (k * k) + w * (k * k * k)
      let q := n / (d + e * k)
      let r := n % (d + e * k)
      let (a, b, c) := (q % k, q / k % k, q / k / k % k)
      (0, 12, [[a, b, c, q / k / k / k], [r % k, r / k], token a d, token a e, token b d, token b e, token c d])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, y, z, w, _, rfl, hx, hy, hz, hw, h⟩ := four_of h
    obtain ⟨d, e, _, rfl, hd, he, ne, _, h⟩ := h.two
    cases h.nil
    have big := prime_big
    have pos := nonzero_pair hd.1 he.1 (ne rfl)
    simp only [k]
    generalize hN : x + y * 2 ^ 128 + z * (2 ^ 128 * 2 ^ 128) + w * (2 ^ 128 * 2 ^ 128 * 2 ^ 128) = N
    generalize hD : d + e * 2 ^ 128 = D
    rw [hD] at pos
    have q0 := Int.ediv_nonneg (a := N) (b := D) (by omega) (by omega)
    have q1 := Int.ediv_le_self (a := N) D (by omega)
    have r0 := Int.emod_nonneg N (Int.ne_of_gt pos)
    have r1 := Int.emod_lt_of_pos N pos
    have vx := val_int hx.1 (by omega)
    have vy := val_int hy.1 (by omega)
    have vz := val_int hz.1 (by omega)
    have vw := val_int hw.1 (by omega)
    have vd := val_int hd.1 (by omega)
    have ve := val_int he.1 (by omega)
    have wn : ((quadValue (Felt.ofInt x) (Felt.ofInt y) (Felt.ofInt z) (Felt.ofInt w) : Nat) : Int) = N := by
      simp only [quadValue]; omega
    have wd : ((wideValue (Felt.ofInt d) (Felt.ofInt e) : Nat) : Int) = D := by unfold wideValue; omega
    generalize hq : N / D = q at *
    generalize hr : N % D = r at *
    have sa : 0 ≤ q % 2 ^ 128 ∧ q % 2 ^ 128 < 2 ^ 128 := by omega
    have sb : 0 ≤ q / 2 ^ 128 % 2 ^ 128 ∧ q / 2 ^ 128 % 2 ^ 128 < 2 ^ 128 := by omega
    have sc : 0 ≤ q / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 ∧ q / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 < 2 ^ 128 := by omega
    have sv : 0 ≤ q / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 ∧ q / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 < 2 ^ 128 := by omega
    have sum : q % 2 ^ 128 + q / 2 ^ 128 % 2 ^ 128 * 2 ^ 128 + q / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 * (2 ^ 128 * 2 ^ 128) +
        q / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 * (2 ^ 128 * 2 ^ 128 * 2 ^ 128) = q := by omega
    have s0 : 0 ≤ r % 2 ^ 128 ∧ r % 2 ^ 128 < 2 ^ 128 := by omega
    have s1 : 0 ≤ r / 2 ^ 128 ∧ r / 2 ^ 128 < 2 ^ 128 := by omega
    have rsum : r % 2 ^ 128 + r / 2 ^ 128 * 2 ^ 128 = r := by omega
    generalize q % 2 ^ 128 = a at *
    generalize q / 2 ^ 128 % 2 ^ 128 = b at *
    generalize q / 2 ^ 128 / 2 ^ 128 % 2 ^ 128 = c at *
    generalize q / 2 ^ 128 / 2 ^ 128 / 2 ^ 128 = v at *
    generalize r % 2 ^ 128 = f at *
    generalize r / 2 ^ 128 = g at *
    have va := val_int sa.1 (by omega)
    have vb := val_int sb.1 (by omega)
    have vc := val_int sc.1 (by omega)
    have vv := val_int sv.1 (by omega)
    have vf := val_int s0.1 (by omega)
    have vg := val_int s1.1 (by omega)
    refine ⟨⟨_, rfl, ⟨⟨sa, sb, sc, sv, trivial⟩, by simp, by simp⟩, ⟨⟨s0, s1, trivial⟩, by simp, by simp⟩,
      token_has sa hd, token_has sa he, token_has sb hd, token_has sb he, token_has sc hd, trivial⟩,
      fun p => only guaranteedQuadDiv_det
        ⟨p, _, _, _, _, _, _, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        ⟨rfl, p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl,
          ⟨token_ok sa hd, token_ok sb hd, token_ok sa he, token_ok sb he, token_ok sc hd⟩,
          by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩⟩
    · apply Int.ofNat_inj.mp
      rw [Int.natCast_ediv, wn, wd, hq]
      simp only [quadValue]
      omega
    · apply Int.ofNat_inj.mp
      rw [Int.natCast_emod, wn, wd, hr]
      unfold wideValue
      omega

/-- `int_range_try_new`: the range, or an empty one at the end. -/
def rangeNew (a b : Int) (fit : -(2 ^ 127) ≤ a ∧ b ≤ 2 ^ 127 ∨ 0 ≤ a ∧ b ≤ 2 ^ 128) : Calc intRangeTryNew where
  rc := true
  ins := [R a b, R a b]
  outs := [[⟨[(a, b), (a, b)], false, true⟩], [⟨[(a, b), (a, b)], false, true⟩]]
  run
    | [[x], [y]] => if x ≤ y then (0, 1, [[x, y]]) else (1, 1, [[y, y]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    obtain ⟨y, _, rfl, l', r', _, h⟩ := h.one
    cases h.nil
    have vx := asInt_ofInt (n := x) (by omega) (by omega)
    have vy := asInt_ofInt (n := y) (by omega) (by omega)
    have pre : ∀ p, intRangeTryNew.pre (entry true p [[Felt.ofInt x], [Felt.ofInt y]]) := fun p =>
      ⟨p, _, _, rfl, by unfold Near; omega⟩
    simp only
    split
    · next le =>
      refine ⟨⟨_, rfl, ⟨⟨⟨l, r⟩, ⟨l', r'⟩, trivial⟩, by simp, fun _ => ⟨le, trivial⟩⟩, trivial⟩,
        fun p => only intRangeTryNew_det (pre p) ⟨p, _, _, rfl, .inl ⟨rfl, by omega, rfl⟩⟩⟩
    · refine ⟨⟨_, rfl, ⟨⟨⟨l', r'⟩, ⟨l', r'⟩, trivial⟩, by simp, fun _ => ⟨Int.le_refl _, trivial⟩⟩, trivial⟩,
        fun p => only intRangeTryNew_det (pre p) ⟨p, _, _, rfl, .inr ⟨rfl, by omega, rfl⟩⟩⟩

private theorem pop_det : intRangePop.Deterministic := by
  rintro _ _ _ _ _ _ ⟨x, y, rfl, left⟩ ⟨a, b, eq, right⟩
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rcases left with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    rcases right with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | contradiction

/-- `int_range_pop_front`. The order of the two ends keeps the next one in range. -/
def rangePop (a b : Int) (fit : b - a ≤ PRIME) : Calc intRangePop where
  rc := false
  ins := [⟨[(a, b), (a, b)], false, true⟩]
  outs := [[], [⟨[(a, b), (a, b)], false, true⟩, R a b]]
  run
    | [[x, y]] => if x = y then (0, 0, []) else (1, 0, [[x + 1, y], [x]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, y, _, rfl, hx, hy, _, le, h⟩ := h.two
    cases h.nil
    have le := le rfl
    simp only
    split
    · next e => exact ⟨⟨_, rfl, trivial⟩, fun p => only pop_det ⟨_, _, rfl⟩ ⟨_, _, rfl, .inl ⟨rfl, by rw [e], rfl⟩⟩⟩
    · next ne =>
      refine ⟨⟨_, rfl, ⟨⟨⟨by omega, by omega⟩, hy, trivial⟩, by simp, fun _ => ⟨by omega, trivial⟩⟩,
        .cell hx.1 hx.2 (by simp) trivial⟩, fun p => only pop_det ⟨_, _, rfl⟩
          ⟨_, _, rfl, .inr ⟨rfl, fun e => ne (ofInt_inj fit hx hy e), ?_⟩⟩⟩
      simp only [exit, List.map_cons, List.map_nil, TypedFlow.ofInt_add, Bool.false_eq_true, ite_false]
      rfl

/-- `storage_base_address_from_felt252`. -/
def storage : Calc storageBase where
  rc := true
  ins := [R 0 PRIME]
  outs := [[R 0 (2 ^ 251 - 256)]]
  run
    | [[x]] => (0, 3, [[x % (2 ^ 251 - 256)]])
    | _ => (0, 0, [])
  ok xss h := by
    obtain ⟨x, _, rfl, l, r, _, h⟩ := h.one
    cases h.nil
    have vx := val_int l r
    refine ⟨⟨_, rfl, .cell (by omega) (by omega) (by simp) trivial⟩, fun p => only storageBase_det
      ⟨p, _, rfl⟩ ⟨rfl, p, _, rfl, ?_⟩⟩
    have same : x % (2 ^ 251 - 256) = (((Felt.ofInt x).val % storageBound : Nat) : Int) := by
      unfold storageBound
      omega
    simp only [exit, List.map_cons, List.map_nil, ite_true, same, Felt.ofInt_natCast]

end Calc

end HairyCairoSpec.Refine.Contents
