import HairyCairoSpec.Improve.Operations
import HairyCairoSpec.Sierra.Libfuncs.Enum

/-!
# Values as cells

The theorems about CASM speak of cells: a value is a list of field elements, an array is two
pointers and the gas counter is a number in a variable. `Improve.Values` speaks of contents. A
`Shape` says how to read the cells of one type as a value.

Pointers stay what they are. A box, an array or a dictionary is read as its own cells
(`Shape.cells`, `Shape.array`, `Shape.box`), and only `Shape.content` follows it, for what a host or
a caller sees. So an operation on arrays needs no translation: it is an unknown operation of
`Improve.Others` whose meaning is the relation of raw Sierra in the memory of the run.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.Sierra (Value Heap longSelector)

/-- How the cells of a type are read. -/
inductive Shape where
  /-- One number. Well-typed ones are below the limit, if there is one. -/
  | word (limit : Option Nat)
  /-- The unchecked claim of a 128-bit multiplication. -/
  | due
  /-- Cells that are kept as they are, such as a dictionary or a curve point. -/
  | cells (n : Nat)
  /-- The two pointers of an array or span with elements of this size. -/
  | array (n : Nat)
  /-- A pointer to this many cells. -/
  | box (n : Nat)
  /-- The system pointer. It is kept, because it says where a reply is. -/
  | system
  /-- The gas counter. It is read as a token, and its number is the wallet. -/
  | gas
  /-- The pointer to the prices of the builtins. -/
  | prices
  /-- A builtin cursor or a local without a value. The cells are forgotten. -/
  | blank (n : Nat)
  /-- Members in order. -/
  | struct (members : List Shape)
  /-- A selector, padding, and the payload of one variant at the end. -/
  | enum (variants : List Shape)
deriving Repr, Inhabited

namespace Shape

mutual
/-- Equality of shapes. -/
def beq : Shape → Shape → Bool
  | .word a, .word b => a == b
  | .due, .due | .system, .system | .gas, .gas | .prices, .prices => true
  | .cells a, .cells b | .array a, .array b | .box a, .box b | .blank a, .blank b => a == b
  | .struct xs, .struct ys | .enum xs, .enum ys => beqs xs ys
  | _, _ => false
/-- Equality of lists of shapes. -/
def beqs : List Shape → List Shape → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqs xs ys
  | _, _ => false
end

instance : BEq Shape := ⟨beq⟩

mutual
/-- Number of cells. -/
def size : Shape → Nat
  | .word _ | .box _ | .system | .gas | .prices => 1
  | .due => 4
  | .array _ => 2
  | .cells n | .blank n => n
  | .struct xs => total xs
  | .enum xs => 1 + widest xs
/-- Cells of all members. -/
def total : List Shape → Nat
  | [] => 0
  | x :: xs => x.size + total xs
/-- Cells of the widest variant. -/
def widest : List Shape → Nat
  | [] => 0
  | x :: xs => max x.size (widest xs)
end

/-- The selector cell of variant `k` of `n`. -/
def selector (n k : Nat) : Felt := Felt.ofInt (if n ≤ 2 then (k : Int) else longSelector n k)

/-- The variant that a selector names, or `n` for none. -/
def chosen (n : Nat) (c : Felt) : Nat := (List.range n).find? (selector n · == c) |>.getD n

/-- Kept cells. -/
def kept (v : Value) : Val := .list (v.map (.word ·.val))

mutual
/-- The value in the cells `v`. Cells of a wrong number or selector have some reading, which no
claim uses (`Fits`). -/
def read : Shape → Value → Val
  | .word _, v => match v with
    | [c] => .word c.val
    | _ => .token
  | .due, v => match v with
    | [a, b, hi, lo] => .due a.val b.val hi.val lo.val
    | _ => .token
  | .cells _, v | .array _, v | .box _, v | .system, v => kept v
  | .gas, _ | .prices, _ | .blank _, _ => .token
  | .struct xs, v => .list (readAll xs v)
  | .enum xs, v => match v with
    | [] => .token
    | c :: inner => readVariant xs (chosen xs.length c) (chosen xs.length c) inner
/-- The members, one after another. -/
def readAll : List Shape → Value → List Val
  | [], _ => []
  | x :: xs, v => x.read (v.take x.size) :: readAll xs (v.drop x.size)
/-- Variant `i`, which is the `k`th of the rest. The payload is at the end. -/
def readVariant : List Shape → Nat → Nat → Value → Val
  | [], _, _, _ => .token
  | x :: _, i, 0, v => .variant i (x.read (v.drop (v.length - x.size)))
  | _ :: xs, i, k + 1, v => readVariant xs i k v
end

mutual
/-- The cells are a value of the type: their number, the limits of numbers and the selectors are
right. Pointers and what they point to are not checked. -/
def Fits : Shape → Value → Prop
  | .word none, v => v.length = 1
  | .word (some n), v => ∃ c, v = [c] ∧ c.val < n
  | .gas, v => ∃ c, v = [c] ∧ c.val < 2 ^ 128
  | .due, v => v.length = 4
  | .cells n, v | .blank n, v => v.length = n
  | .array _, v => v.length = 2
  | .box _, v | .system, v | .prices, v => v.length = 1
  | .struct xs, v => FitsAll xs v
  | .enum xs, v => ∃ c inner, v = c :: inner ∧ inner.length = widest xs ∧
      FitsVariant xs (chosen xs.length c) inner
/-- Every member fits. -/
def FitsAll : List Shape → Value → Prop
  | [], v => v = []
  | x :: xs, v => x.Fits (v.take x.size) ∧ FitsAll xs (v.drop x.size)
/-- Variant `k` exists, and its payload fits. -/
def FitsVariant : List Shape → Nat → Value → Prop
  | [], _, _ => False
  | x :: _, 0, v => x.Fits (v.drop (v.length - x.size))
  | _ :: xs, k + 1, v => FitsVariant xs k v
end

mutual
/-- `Fits` as a test. -/
def fits : Shape → Value → Bool
  | .word none, v => v.length == 1
  | .word (some n), v => match v with
    | [c] => c.val < n
    | _ => false
  | .gas, v => match v with
    | [c] => c.val < 2 ^ 128
    | _ => false
  | .due, v => v.length == 4
  | .cells n, v | .blank n, v => v.length == n
  | .array _, v => v.length == 2
  | .box _, v | .system, v | .prices, v => v.length == 1
  | .struct xs, v => fitsAll xs v
  | .enum xs, v => match v with
    | [] => false
    | c :: inner => inner.length == widest xs && fitsVariant xs (chosen xs.length c) inner
/-- `FitsAll` as a test. -/
def fitsAll : List Shape → Value → Bool
  | [], v => v.isEmpty
  | x :: xs, v => x.fits (v.take x.size) && fitsAll xs (v.drop x.size)
/-- `FitsVariant` as a test. -/
def fitsVariant : List Shape → Nat → Value → Bool
  | [], _, _ => false
  | x :: _, 0, v => x.fits (v.drop (v.length - x.size))
  | _ :: xs, k + 1, v => fitsVariant xs k v
end

mutual
theorem fits_iff : ∀ (s : Shape) (v : Value), s.fits v = true ↔ s.Fits v
  | .word none, v | .due, v | .cells _, v | .blank _, v | .array _, v | .box _, v | .system, v
  | .prices, v => by simp [fits, Fits]
  | .word (some n), v | .gas, v => by
    unfold fits Fits
    split
    · simp
    · rename_i no
      exact ⟨nofun, fun ⟨c, h, _⟩ => (no c h).elim⟩
  | .struct xs, v => by simpa [fits, Fits] using fitsAll_iff xs v
  | .enum xs, [] => by simp [fits, Fits]
  | .enum xs, c :: inner => by
    simp only [fits, Fits, Bool.and_eq_true, beq_iff_eq, fitsVariant_iff xs _ inner,
      List.cons.injEq]
    constructor
    · rintro ⟨a, b⟩; exact ⟨c, inner, ⟨rfl, rfl⟩, a, b⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, a, b⟩; exact ⟨a, b⟩
theorem fitsAll_iff : ∀ (xs : List Shape) (v : Value), fitsAll xs v = true ↔ FitsAll xs v
  | [], v => by simp [fitsAll, FitsAll]
  | x :: xs, v => by
    simp only [fitsAll, FitsAll, Bool.and_eq_true, fits_iff x, fitsAll_iff xs]
theorem fitsVariant_iff : ∀ (xs : List Shape) (k : Nat) (v : Value),
    fitsVariant xs k v = true ↔ FitsVariant xs k v
  | [], _, _ => by simp [fitsVariant, FitsVariant]
  | x :: _, 0, v => by simp only [fitsVariant, FitsVariant, fits_iff x]
  | _ :: xs, k + 1, v => by simp only [fitsVariant, FitsVariant, fitsVariant_iff xs]
end

mutual
/-- No gas counter and no pointer to the prices is inside. -/
def closed : Shape → Bool
  | .gas | .prices => false
  | .struct xs | .enum xs => closedAll xs
  | _ => true
/-- The same for several shapes. -/
def closedAll : List Shape → Bool
  | [] => true
  | x :: xs => x.closed && closedAll xs
end

/-- The numbers in a value, in order. Tokens have none. -/
def _root_.HairyCairoSpec.Improve.Val.numbers : Val → List Nat
  | .word n => [n]
  | .nil | .token => []
  | .cons x xs => x.numbers ++ xs.numbers
  | .variant i x => i :: x.numbers
  | .junk _ x => x.numbers
  | .due a b hi lo => [a, b, hi, lo]

/-- The cells from `a` to `b`. A cell without a value counts as zero. -/
def between (H : Heap) (a b : Nat) : List Felt :=
  (List.range (b - a)).map fun i => (H (a + i)).getD 0

/-- The cells of an array from `a` to `b`. Pointers are field elements, and here the length is their difference in the field. For
`a ≤ b` these are the cells of `between`. For `b < a` the difference wraps round, and the array is not empty. -/
def span (H : Heap) (a b : Nat) : List Felt :=
  (List.range ((b + PRIME - a) % PRIME)).map fun i => (H (a + i)).getD 0

theorem span_eq_between {H : Heap} {a b : Nat} (le : a ≤ b) (small : b < PRIME) : span H a b = between H a b := by
  unfold span between
  rw [show b + PRIME - a = b - a + PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

mutual
/-- What somebody outside sees of a value: numbers, the index of a variant, the elements of an
array and the inside of a box. One pointer is followed, so a pointer inside an element stays a
number. -/
def content (H : Heap) : Shape → Val → List Felt
  | .gas, _ | .prices, _ | .blank _, _ | .system, _ => []
  | .array _, x => match x.numbers with
    | [a, b] => span H a b
    | _ => []
  | .box n, x => match x.numbers with
    | [a] => between H a (a + n)
    | _ => []
  | .word _, x | .due, x | .cells _, x => x.numbers.map Felt.ofNat'
  | .struct xs, x => contentAll H xs x
  | .enum xs, x => match x with
    | .variant i y => Felt.ofNat' i :: contentVariant H xs i y
    | _ => []
/-- Members in order. -/
def contentAll (H : Heap) : List Shape → Val → List Felt
  | s :: xs, .cons x rest => content H s x ++ contentAll H xs rest
  | _, _ => []
/-- The payload of variant `i`. -/
def contentVariant (H : Heap) : List Shape → Nat → Val → List Felt
  | [], _, _ => []
  | s :: _, 0, x => content H s x
  | _ :: xs, i + 1, x => contentVariant H xs i x
end

end Shape

/-- Read values one by one. -/
def readings (ss : List Shape) (vs : List Value) : List Val := List.zipWith Shape.read ss vs

/-- As many values as shapes, and each fits. -/
def AllFit (ss : List Shape) (vs : List Value) : Prop :=
  ss.length = vs.length ∧ ∀ p ∈ ss.zip vs, p.1.Fits p.2

instance (ss : List Shape) (vs : List Value) : Decidable (AllFit ss vs) :=
  decidable_of_iff (ss.length = vs.length ∧ ∀ p ∈ ss.zip vs, p.1.fits p.2 = true)
    (and_congr_right fun _ => forall₂_congr fun p _ => p.1.fits_iff p.2)

/-- The number in the gas counter among these values, or zero without one. -/
def gasIn (ss : List Shape) (vs : List Value) : Nat :=
  ((ss.zip vs).findSome? fun p => match p with
    | (.gas, [c]) => some c.val
    | _ => none).getD 0

end HairyCairoSpec.Improve
