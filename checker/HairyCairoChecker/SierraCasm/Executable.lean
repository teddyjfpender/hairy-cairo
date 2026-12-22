import HairyCairoChecker.Registry

/-! # Executable witnesses for differential Sierra tests

For the supported fragment, compute a branch and concrete output cells.
A successful local step carries proofs of the *existing registry* precondition
and relation. Unsupported shapes never get an arbitrary default result. This
is independent of reading or executing CASM. The surrounding test interpreter
handles variable consumption, calls and the observable return layout separately.

The chosen array address is only a witness to the pointer relation. Array
contents for the differential tests are kept by the test interpreter. The
local `arrayAppend` relation itself makes no statement about contents.
-/

namespace HairyCairoChecker.Executable

open HairyCairoSpec HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value

/-- One concrete, well-typed step of a relational Sierra libfunc. -/
structure Witness (sem : LibfuncSem) (args : List Value) where
  /-- Selected branch, indexed from zero. -/
  branch : Nat
  /-- Sierra result variables in branch order, each a list of cells. -/
  outputs : List Value
  /-- The input satisfies this libfunc's semantic precondition. -/
  typed : sem.pre args
  /-- The computed outputs and branch satisfy its specified relation. -/
  valid : sem.rel branch args outputs

private def cell (n : Nat) : Option { x : Felt // x.val = n } :=
  if h : n < PRIME then some ⟨⟨n, h⟩, rfl⟩ else none

private def add (n : Nat) : (vs : List Value) → Option (Witness (uintOverflowingAdd n) vs)
  | [[p], [a], [b]] => do
    if h : a.val < n ∧ b.val < n then
      if small : a.val + b.val < n then
        let x ← cell (a.val + b.val)
        return ⟨0, [[p + 1], [x.val]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, x.val, rfl, rfl, .inl ⟨rfl, small, x.property⟩⟩⟩
      else
        let x ← cell (a.val + b.val - n)
        return ⟨1, [[p + 1], [x.val]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, x.val, rfl, rfl, .inr ⟨rfl, Nat.le_of_not_lt small, x.property⟩⟩⟩
    else none
  | _ => none

private def subtract (n : Nat) : (vs : List Value) → Option (Witness (uintOverflowingSub n) vs)
  | [[p], [a], [b]] => do
    if h : a.val < n ∧ b.val < n then
      if small : a.val < b.val then
        let x ← cell (a.val + n - b.val)
        return ⟨1, [[p + 1], [x.val]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, x.val, rfl, rfl, .inr ⟨rfl, small, x.property⟩⟩⟩
      else
        let x ← cell (a.val - b.val)
        return ⟨0, [[p + 1], [x.val]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, x.val, rfl, rfl, .inl ⟨rfl, Nat.le_of_not_lt small, x.property⟩⟩⟩
    else none
  | _ => none

private def narrow (shift n uses : Nat) :
    (vs : List Value) → Option (Witness (intoInterval shift n uses 3) vs)
  | [[p], [x]] =>
    if h : (x + Felt.ofInt shift).val < n then
      some ⟨0, [[p + Felt.ofNat' uses], [x]], ⟨p, x, rfl⟩, ⟨p, x, rfl, .inl ⟨rfl, rfl, h⟩⟩⟩
    else
      some ⟨1, [[p + Felt.ofNat' 3]], ⟨p, x, rfl⟩,
        ⟨p, x, rfl, .inr ⟨rfl, rfl, Nat.le_of_not_lt h⟩⟩⟩
  | _ => none

private def split128 : (vs : List Value) → Option (Witness uint128sFromFelt vs)
  | [[p], [x]] =>
    if small : x.val < 2 ^ 128 then
      some ⟨0, [[p + Felt.ofNat' 1], [x]], ⟨p, x, rfl⟩, ⟨p, x, rfl, .inl ⟨rfl, rfl, small⟩⟩⟩
    else
      let hi := Felt.ofNat' (x.val / 2 ^ 128)
      let lo := Felt.ofNat' (x.val % 2 ^ 128)
      if h : hi.val ≠ 0 ∧ lo.val < 2 ^ 128 ∧ x.val = hi.val * 2 ^ 128 + lo.val then
        some ⟨1, [[p + Felt.ofNat' 3], [hi], [lo]], ⟨p, x, rfl⟩,
          ⟨p, x, rfl, .inr ⟨rfl, hi, lo, rfl, h⟩⟩⟩
      else none
  | _ => none

private def div128 : (vs : List Value) → Option (Witness uint128Divmod vs)
  | [[p], [a], [b]] => do
    if h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ 0 < b.val then
      let q ← cell (a.val / b.val)
      let r ← cell (a.val % b.val)
      return ⟨0, [[p + Felt.ofNat' 4], [q.val], [r.val]], ⟨p, a, b, rfl, h⟩,
        ⟨rfl, p, a, b, q.val, r.val, rfl, rfl, q.property, r.property⟩⟩
    else none
  | _ => none

-- Quotient and remainder never exceed the dividend.
private def quot (a b : Felt) : Felt :=
  ⟨a.val / b.val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt⟩

private def rest (a b : Felt) : Felt :=
  ⟨a.val % b.val, Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt⟩

private def divSmall (n d : Nat) : (vs : List Value) → Option (Witness (rangedDivmod n d) vs)
  | [[p], [a], [b]] =>
    if h : a.val < n ∧ b.val < d ∧ 0 < b.val then
      some ⟨0, [[p + 3], [quot a b], [rest a b]], ⟨p, a, b, rfl, h⟩,
        ⟨rfl, p, a, b, quot a b, rest a b, rfl, rfl, rfl, rfl⟩⟩
    else none
  | _ => none

private def divConstant (n d : Nat) : (vs : List Value) → Option (Witness (constantDivmod n d) vs)
  | [[p], [a], [b]] =>
    if h : a.val < n ∧ b.val = d ∧ 0 < d then
      some ⟨0, [[p + 3], [quot a b], [rest a b]], ⟨p, a, b, rfl, h⟩,
        ⟨rfl, p, a, b, quot a b, rest a b, rfl, rfl, rfl, rfl⟩⟩
    else none
  | _ => none

private def divFour (n d : Nat) : (vs : List Value) → Option (Witness (fourCheckDivmod n d) vs)
  | [[p], [a], [b]] =>
    if h : a.val < n ∧ b.val < d ∧ 0 < b.val then
      some ⟨0, [[p + Felt.ofNat' 4], [quot a b], [rest a b]], ⟨p, a, b, rfl, h⟩,
        ⟨rfl, p, a, b, quot a b, rest a b, rfl, rfl, rfl, rfl⟩⟩
    else none
  | _ => none

private def reserve : (vs : List Value) → Option (Witness gasReserveCreate vs)
  | [[p], [x], [y]] =>
    if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 then
      if enough : y.val ≤ x.val then
        some ⟨0, [[p + 1], [Felt.ofNat' (x.val - y.val)], [y]], ⟨p, x, y, rfl, h⟩,
          ⟨p, x, y, rfl, .inl ⟨rfl, enough, rfl⟩⟩⟩
      else
        some ⟨1, [[p + 1], [x]], ⟨p, x, y, rfl, h⟩,
          ⟨p, x, y, rfl, .inr ⟨rfl, Nat.lt_of_not_ge enough, rfl⟩⟩⟩
    else none
  | _ => none

-- The relation needs distinct abscissae and a sum on the curve.
private def addPoint : (vs : List Value) → Option (Witness Curve.add vs)
  | [[u, v, p], [x, y]] =>
    if h : v * v = Curve.rhs u ∧ y * y = Curve.rhs x ∧ x ≠ u then
      match sum : Curve.secant x y u v with
      | some (a, b) =>
        if on : b * b = Curve.rhs a then
          some ⟨0, [[a, b, p]], ⟨u, v, p, x, y, rfl, h.1, h.2.1⟩,
            ⟨rfl, u, v, p, x, y, a, b, rfl, rfl, h.2.2, sum, on⟩⟩
        else none
      | none => none
    else none
  | _ => none

private def signedDiff (n : Nat) : (vs : List Value) → Option (Witness (intDiff n) vs)
  | [[p], [a], [b]] =>
    let d := asInt a - asInt b
    if h : -(n : Int) < d ∧ d < n then
      if neg : asInt a < asInt b then
        some ⟨1, [[p + 1], [Felt.ofInt (d + n)]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, rfl, .inr ⟨rfl, neg, rfl⟩⟩⟩
      else
        some ⟨0, [[p + 1], [Felt.ofInt d]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, rfl, .inl ⟨rfl, Int.not_lt.mp neg, rfl⟩⟩⟩
    else none
  | _ => none

private def signedArithmetic (sub : Bool) (h : Int) :
    (vs : List Value) → Option (Witness (signedOverflow sub h) vs)
  | [[p], [a], [b]] =>
    if typed : -h ≤ asInt a ∧ asInt a < h ∧ -h ≤ asInt b ∧ asInt b < h then
      let z := signedOp sub a b
      if low : z < -h then
        some ⟨1, [[p + 1], [Felt.ofInt (z + 2*h)]], ⟨p, a, b, rfl, typed⟩,
          ⟨p, a, b, rfl, .inr (.inl ⟨rfl, low, rfl⟩)⟩⟩
      else if ok : z < h then
        some ⟨0, [[p + Felt.ofNat' (signedChecks h)], [Felt.ofInt z]], ⟨p, a, b, rfl, typed⟩,
          ⟨p, a, b, rfl, .inl ⟨rfl, Int.not_lt.mp low, ok, rfl⟩⟩⟩
      else
        some ⟨2, [[p + 1], [Felt.ofInt (z - 2*h)]], ⟨p, a, b, rfl, typed⟩,
          ⟨p, a, b, rfl, .inr (.inr ⟨rfl, Int.not_lt.mp ok, rfl⟩)⟩⟩
    else none
  | _ => none

private def unsignedCast (n m : Nat) : (vs : List Value) → Option (Witness (downcast n m) vs)
  | [[p], [x]] =>
    if h : x.val < n then
      if ok : x.val < m then
        some ⟨0, [[p + 1], [x]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inl ⟨rfl, ok, rfl⟩⟩⟩
      else
        some ⟨1, [[p + 1]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inr ⟨rfl, Nat.le_of_not_lt ok, rfl⟩⟩⟩
    else none
  | _ => none

private def signCast (hi : Int) :
    (vs : List Value) → Option (Witness (downcastNonnegative hi) vs)
  | [[p], [x]] =>
    if h : -(2 ^ 128) ≤ asInt x ∧ asInt x < hi then
      if neg : asInt x < 0 then
        some ⟨1, [[p + 1]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inr ⟨rfl, neg, rfl⟩⟩⟩
      else
        some ⟨0, [[p + 1], [x]], ⟨p, x, rfl, h⟩,
          ⟨p, x, rfl, .inl ⟨rfl, Int.not_lt.mp neg, h.2, rfl⟩⟩⟩
    else none
  | _ => none

private def signedCast (lo hi : Int) :
    (vs : List Value) → Option (Witness (downcastBoth lo hi) vs)
  | [[p], [x]] =>
    if h : -(2 ^ 128) ≤ asInt x then
      if low : asInt x < lo then
        some ⟨1, [[p + 1]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, .inr ⟨rfl, .inl low, rfl⟩⟩⟩
      else if ok : asInt x < hi then
        some ⟨0, [[p + Felt.ofNat' 2], [x]], ⟨p, x, rfl, h⟩,
          ⟨p, x, rfl, .inl ⟨rfl, Int.not_lt.mp low, ok, rfl⟩⟩⟩
      else
        some ⟨1, [[p + 1]], ⟨p, x, rfl, h⟩,
          ⟨p, x, rfl, .inr ⟨rfl, .inr (Int.not_lt.mp ok), rfl⟩⟩⟩
    else none
  | _ => none

private def castFromField (lo hi : Int) :
    (vs : List Value) → Option (Witness (fieldDowncast lo hi) vs)
  | [[p], [x]] =>
    if h : hi - lo ≤ (PRIME : Int) then
      if small : (x + Felt.ofInt (-lo)).val < (hi - lo).toNat then
        some ⟨0, [[p + Felt.ofNat' 2], [x]], ⟨p, x, rfl⟩,
          ⟨p, x, rfl, .inl ⟨rfl, rfl, (represents_iff h).mpr small⟩⟩⟩
      else
        some ⟨1, [[p + Felt.ofNat' 3]], ⟨p, x, rfl⟩,
          ⟨p, x, rfl, .inr ⟨rfl, rfl, fun rep => small ((represents_iff h).mp rep)⟩⟩⟩
    else none
  | _ => none

private def sqrt : (vs : List Value) → Option (Witness uintSqrt vs)
  | [[p], [a]] =>
    let r := Felt.ofNat' (Nat.sqrt a.val)
    if h : a.val < 2 ^ 128 ∧ r.val * r.val ≤ a.val ∧ a.val < (r.val + 1) * (r.val + 1) then
      some ⟨0, [[p + Felt.ofNat' 4], [r]], ⟨p, a, rfl, h.1⟩, ⟨rfl, p, a, r, rfl, rfl, h.2⟩⟩
    else none
  | _ => none

private def wideMul (n : Nat) : (vs : List Value) → Option (Witness (uintWideMul n) vs)
  | [[x], [y]] => do
    if h : x.val < n ∧ y.val < n then
      let z ← cell (x.val * y.val)
      return ⟨0, [[z.val]], ⟨x, y, rfl, h⟩, ⟨rfl, x, y, z.val, rfl, rfl, z.property⟩⟩
    else none
  | _ => none

-- Keep the guarantee's entire payload until the consumer. The producer
-- relation alone does not constrain its high and low limbs.
private def produce : (vs : List Value) → Option (Witness mulWitness vs)
  | [[x], [y]] =>
    let hi := Felt.ofNat' (x.val * y.val / 2 ^ 128)
    let lo := Felt.ofNat' (x.val * y.val % 2 ^ 128)
    if h : x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 then
      some ⟨0, [[hi], [lo], [x, y, hi, lo]], ⟨x, y, rfl, h⟩, ⟨rfl, x, y, hi, lo, rfl, rfl⟩⟩
    else none
  | _ => none

private def consume : (vs : List Value) → Option (Witness verifyMul vs)
  | [[p], [a, b, hi, lo]] =>
    if h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 ∧ lo.val < 2 ^ 128 ∧
        a.val * b.val = hi.val * 2 ^ 128 + lo.val then
      some ⟨0, [[p + Felt.ofNat' 9]], ⟨[p], a, b, hi, lo, rfl, h.1, h.2.1⟩,
        ⟨rfl, p, a, b, hi, lo, rfl, rfl, h.2.2⟩⟩
    else none
  | _ => none

private def quotient : (vs : List Value) → Option (Witness felt252Div vs)
  | [[x], [y]] => do
    let z ← Felt.div? x y
    if h : y ≠ 0 ∧ z * y = x then
      return ⟨0, [[z]], ⟨x, y, rfl, h.1⟩, ⟨rfl, x, y, z, rfl, rfl, h.2⟩⟩
    else none
  | _ => none

private def match2 (n l r : Nat) : (vs : List Value) → Option (Witness (enumMatch2 n l r) vs)
  | [x :: xs] =>
    if h : xs.length = n ∧ x = 0 then
      some ⟨0, [xs.drop (n-l)], ⟨x, xs, rfl, h.1, .inl h.2⟩, ⟨x, xs, rfl, .inl ⟨rfl, h.2, rfl⟩⟩⟩
    else if h' : xs.length = n ∧ x = 1 then
      some ⟨1, [xs.drop (n-r)], ⟨x, xs, rfl, h'.1, .inr h'.2⟩, ⟨x, xs, rfl, .inr ⟨rfl, h'.2, rfl⟩⟩⟩
    else none
  | _ => none

private def asBit (x : Felt) : Option { b : Bool // x = bit b } :=
  if z : x = 0 then some ⟨false, z⟩
  else if o : x = 1 then some ⟨true, o⟩
  else none

private def boolOp (op : BoolOp) : (vs : List Value) → Option (Witness (boolBinary op) vs)
  | [[x], [y]] => do
    let a ← asBit x
    let b ← asBit y
    let h : [[x], [y]] = [[bit a.val], [bit b.val]] := by rw [← a.property, ← b.property]
    return ⟨0, [[bit (op.fn a.val b.val)]], ⟨a.val, b.val, h⟩, ⟨rfl, a.val, b.val, h, rfl⟩⟩
  | _ => none

private def lengthOf (n : Nat) : (vs : List Value) → Option (Witness (arrayLength n) vs)
  | [[a, b]] =>
    if one : n = 1 then by
      subst n
      exact some ⟨0, [[b - a]], ⟨a, b, rfl⟩, ⟨rfl, a, b, rfl, rfl⟩⟩
    else by
      rw [arrayLength, ite_eq_right one]
      let q := (Felt.div? (b - a) (Felt.ofNat' n)).getD 0
      exact if h : q * Felt.ofNat' n = b - a then
        some ⟨0, [[q]], ⟨a, b, rfl⟩, ⟨rfl, a, b, q, rfl, rfl, h⟩⟩
      else none
  | _ => none

private def get (n : Nat) : (vs : List Value) → Option (Witness (arrayGet n) vs)
  | [[p], [a, b], [i]] =>
    let off := i * Felt.ofNat' n
    if h : i.val < 2 ^ 32 then
      if ok : (b - a - (off + 1)).val < 2 ^ 128 then
        some ⟨0, [[p + 1], [a + off]], ⟨p, a, b, i, rfl, h⟩,
          ⟨p, a, b, i, rfl, .inl ⟨rfl, ok, rfl⟩⟩⟩
      else if bad : (off - (b - a)).val < 2 ^ 128 then
        some ⟨1, [[p + 1]], ⟨p, a, b, i, rfl, h⟩,
          ⟨p, a, b, i, rfl, .inr ⟨rfl, bad, rfl⟩⟩⟩
      else none
    else none
  | _ => none

private def slice (n : Nat) : (vs : List Value) → Option (Witness (arraySlice n) vs)
  | [[p], [a, b], [i], [len]] =>
    let stop := (i + len) * Felt.ofNat' n
    if h : i.val < 2 ^ 32 ∧ len.val < 2 ^ 32 then
      if ok : (b - a - stop).val < 2 ^ 128 then
        some ⟨0, [[p + 1], [a + i * Felt.ofNat' n, a + stop]], ⟨p, a, b, i, len, rfl, h⟩,
          ⟨p, a, b, i, len, rfl, .inl ⟨rfl, ok, rfl⟩⟩⟩
      else if bad : (stop - (b - a + 1)).val < 2 ^ 128 then
        some ⟨1, [[p + 1]], ⟨p, a, b, i, len, rfl, h⟩,
          ⟨p, a, b, i, len, rfl, .inr ⟨rfl, bad, rfl⟩⟩⟩
      else none
    else none
  | _ => none

private def box (H : Heap) (p : Felt) (n : Nat) :
    (vs : List Value) → Option (Witness (intoBox n H) vs)
  | [xs] =>
    if h : xs.length = n ∧ H.read p n = some xs ∧ (n ≠ 0 ∨ p = 1) then
      some ⟨0, [[p]], ⟨xs, rfl, h.1⟩, ⟨rfl, xs, p, rfl, rfl, h.2.1,
        fun hn => h.2.2.resolve_left (fun nz => nz hn)⟩⟩
    else none
  | _ => none

private def boxedMatch (H : Heap) (sizes : List Nat) :
    (vs : List Value) → Option (Witness (boxedEnum sizes H) vs)
  | [[p]] => do
    let k ← (List.range sizes.length).find? fun k =>
      H p.val == some (variantTag sizes.length k)
    if h : k < sizes.length ∧ H p.val = some (variantTag sizes.length k) then
      some ⟨k, [[p + Felt.ofNat' (variantOffset sizes k)]],
        ⟨p, rfl, k, h⟩, ⟨p, rfl, h.1, h.2, rfl⟩⟩
    else none
  | _ => none

private def match1 (n : Nat) : (vs : List Value) → Option (Witness (enumMatchOne n) vs)
  | [sel :: xs] =>
    if h : sel = 0 ∧ xs.length = n then
      some ⟨0, [xs], ⟨xs, by rw [h.1], h.2⟩, ⟨rfl, xs, by rw [h.1], h.2, rfl⟩⟩
    else none
  | _ => none

private def matchMany (n : Nat) (sizes : List Nat) :
    (vs : List Value) → Option (Witness (enumMatchN n sizes) vs)
  | [sel :: xs] => do
    let k ← (List.range sizes.length).find? fun k =>
      sel == Felt.ofInt (longSelector sizes.length k)
    if h : xs.length = n ∧ k < sizes.length ∧ sel = Felt.ofInt (longSelector sizes.length k) then
      some ⟨k, [xs.drop (n - sizes.getD k 0)],
        ⟨sel, xs, rfl, h.1, k, h.2⟩, ⟨sel, xs, rfl, h.2.1, h.2.2, rfl⟩⟩
    else none
  | _ => none

-- The existing builtin relation is a record contract. For this differential
-- evaluation require the exact two source operands and the three computed
-- outputs in order. No assumption about an arbitrary heap is introduced.
private def bits (H : Heap) : (vs : List Value) → Option (Witness (builtin .bitwise H) vs)
  | [[p], [x], [y]] =>
    if h : p = p + Felt.ofInt 0 ∧ H p.val = some x ∧ H (p.val + 1) = some y ∧
        H (p.val + 2) = some (Felt.ofNat' (x.val &&& y.val)) ∧
        H (p.val + 3) = some (Felt.ofNat' (x.val ^^^ y.val)) ∧
        H (p.val + 4) = some (Felt.ofNat' (x.val ||| y.val)) then
      some ⟨0, [p + Felt.ofNat' 5] :: singles (bitwiseOutputs [x, y]), ⟨p, [x, y], rfl, rfl⟩,
        ⟨rfl, p, [x, y], bitwiseOutputs [x, y], rfl, rfl,
          rfl, rfl, p, 0, by decide, h.1, ⟨h.2.1, h.2.2.1, trivial⟩,
          ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, trivial⟩⟩⟩
    else none
  | _ => none

private def words : (vs : List Value) → Option (Witness wordWitness vs)
  | [[x]] =>
    let limb := fun (i : Nat) => Felt.ofNat' ((x.val >>> i) % 2 ^ 32)
    let a := limb 0
    let b := limb 32
    let c := limb 64
    let d := limb 96
    let k := Felt.ofInt (2 ^ 32)
    if h : x.val < 2 ^ 128 ∧ x = ((d * k + c) * k + b) * k + a then
      some ⟨0, [[a], [b], [c], [d]], ⟨x, rfl, h.1⟩, ⟨rfl, x, a, b, c, d, rfl, rfl, h.2⟩⟩
    else none
  | _ => none

private def makeRange : (vs : List Value) → Option (Witness intRangeTryNew vs)
  | [[p], [x], [y]] =>
    let d := asInt y - asInt x
    let lim := (2 ^ 128 : Nat)
    if h : -(lim : Int) < d ∧ d < lim then
      if descending : asInt y < asInt x then
        some ⟨1, [[p + 1], [y, y]], ⟨p, x, y, rfl, h⟩, ⟨p, x, y, rfl, .inr ⟨rfl, descending, rfl⟩⟩⟩
      else
        some ⟨0, [[p + 1], [x, y]], ⟨p, x, y, rfl, h⟩,
          ⟨p, x, y, rfl, .inl ⟨rfl, Int.not_lt.mp descending, rfl⟩⟩⟩
    else none
  | _ => none

-- Check all five cells of every intermediate bitwise record. These words
-- grow past 128 bits before the last multiplication removes the shift.
private def reverseRound (H : Heap) (p x : Felt) (n m b : Nat) :
    Option {y : Felt // Reverse.round H p x y n m b} :=
  let y := Reverse.immediate m b
  let a := Felt.ofNat' (x.val &&& y.val)
  let v := Felt.ofNat' (x.val ^^^ y.val)
  let w := Felt.ofNat' (x.val ||| y.val)
  if h : p = p + Felt.ofInt 0 ∧ H p.val = some x ∧ H (p.val + 1) = some y ∧
      H (p.val + 2) = some a ∧ H (p.val + 3) = some v ∧ H (p.val + 4) = some w then
    some ⟨x + a * Felt.ofNat' (2 ^ (n+n) - 1), a, v, w,
      ⟨rfl, rfl, p, 0, by decide, h.1, ⟨h.2.1, h.2.2.1, trivial⟩,
        ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, trivial⟩⟩, rfl⟩
  else none

private def reverseBytes (H : Heap) : (vs : List Value) → Option (Witness (byteReverse H) vs)
  | [[p], [x]] => do
    if h : x.val < 2 ^ 128 then
      let a ← reverseRound H (p + Felt.ofNat' 0) x 8 Reverse.m8 0
      let b ← reverseRound H (p + Felt.ofNat' 5) a.val 16 Reverse.m16 8
      let c ← reverseRound H (p + Felt.ofNat' 10) b.val 32 Reverse.m32 24
      let d ← reverseRound H (p + Felt.ofNat' 15) c.val 64 Reverse.m64 56
      return ⟨0, [[p + Felt.ofNat' 20], [d.val * Felt.ofInt Reverse.inverse]], ⟨p, x, rfl, h⟩,
        ⟨rfl, p, x, a.val, b.val, c.val, d.val, rfl, rfl, a.property, b.property, c.property, d.property⟩⟩
    else none
  | _ => none

/-- Executable fragment of the registry. No user-supplied code, hint or
reference table participates. Box and builtin witnesses check the concrete
heap cells from the test driver's current execution. -/
def step (R : RunContext) (fresh : Felt) :
    (i : Impl) → (vs : List Value) → Option (Witness (i.sem R) vs)
  | .feltBinOp op, [[x], [y]] =>
    some ⟨0, [[op.fn x y]], ⟨x, y, rfl⟩, ⟨rfl, x, y, rfl, rfl⟩⟩
  | .feltOpConst .add c, [[x]] =>
    some ⟨0, [[x + Felt.ofInt c]], ⟨x, Felt.ofInt c, rfl⟩, ⟨rfl, x, Felt.ofInt c, rfl, rfl⟩⟩
  | .feltOpConst .sub c, [[x]] =>
    some ⟨0, [[x - Felt.ofInt c]], ⟨x, Felt.ofInt c, rfl⟩, ⟨rfl, x, Felt.ofInt c, rfl, rfl⟩⟩
  | .feltOpConst .mul c, [[x]] =>
    some ⟨0, [[x * Felt.ofInt c]], ⟨x, Felt.ofInt c, rfl⟩, ⟨rfl, x, Felt.ofInt c, rfl, rfl⟩⟩
  | .feltOpConst .div c, [[x]] => do
    let w ← quotient [[x], [Felt.ofInt c]]
    return ⟨w.branch, w.outputs, w.typed, w.valid⟩
  | .feltDiv, vs => quotient vs
  | .feltIsZero, [[x]] =>
    if h : x = 0 then some ⟨0, [], ⟨x, rfl⟩, ⟨x, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
    else some ⟨1, [[x]], ⟨x, rfl⟩, ⟨x, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
  | .const c, [] => some ⟨0, [[Felt.ofInt c]], rfl, ⟨rfl, rfl, rfl⟩⟩
  | .constCells cs, [] => some ⟨0, [cs.map Felt.ofInt], rfl, ⟨rfl, rfl, rfl⟩⟩
  | .jump, [] => some ⟨0, [], rfl, ⟨rfl, rfl, rfl⟩⟩
  | .branchAlign _, [] => some ⟨0, [], rfl, ⟨rfl, rfl, rfl⟩⟩
  | .passthrough, vs => some ⟨0, vs, trivial, ⟨rfl, rfl⟩⟩
  | .revokeAp, vs => some ⟨0, vs, trivial, ⟨rfl, rfl⟩⟩
  | .dup, [x] => some ⟨0, [x, x], ⟨x, rfl⟩, ⟨rfl, x, rfl, rfl⟩⟩
  | .drop, [x] => some ⟨0, [], ⟨x, rfl⟩, ⟨rfl, ⟨x, rfl⟩, rfl⟩⟩
  | .rename, [x] => some ⟨0, [x], ⟨x, rfl⟩, ⟨rfl, x, rfl, rfl⟩⟩
  | .storeTemp, [x] => some ⟨0, [x], ⟨x, rfl⟩, ⟨rfl, x, rfl, rfl⟩⟩
  | .allocLocal _ n, [] =>
    some ⟨0, [List.replicate n 0], rfl, ⟨rfl, rfl, List.replicate n 0, rfl, List.length_replicate⟩⟩
  | .finalizeLocals _, [] => some ⟨0, [], rfl, ⟨rfl, rfl, rfl⟩⟩
  | .storeLocal, [u, x] =>
    if h : u.length = x.length then some ⟨0, [x], ⟨u, x, rfl, h⟩, ⟨rfl, u, x, rfl, rfl⟩⟩
    else none
  | .arrayNew, [] => some ⟨0, [[fresh, fresh]], rfl, ⟨rfl, rfl, fresh, rfl⟩⟩
  | .arrayAppend, [[a, b], v] =>
    some ⟨0, [[a, b + Felt.ofNat' v.length]], ⟨a, b, v, rfl⟩, ⟨rfl, a, b, v, rfl, rfl⟩⟩
  | .arrayPopFront n consume, [[a, b]] =>
    if h : a = b then some ⟨1, if consume then [] else [[a, b]], ⟨a, b, rfl⟩,
      ⟨a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
    else some ⟨0, [[a + Felt.ofNat' n, b], [a]], ⟨a, b, rfl⟩,
      ⟨a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
  | .arrayPopBack n, [[a, b]] =>
    if h : a = b then some ⟨1, [[a, b]], ⟨a, b, rfl⟩, ⟨a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
    else some ⟨0, [[a, b - Felt.ofNat' n], [b - Felt.ofNat' n]], ⟨a, b, rfl⟩,
      ⟨a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
  | .arrayLen n, vs => lengthOf n vs
  | .arrayGet n, vs => get n vs
  | .arraySlice n, vs => slice n vs
  | .spanFromTuple n, [[p]] =>
    some ⟨0, [[p, p + Felt.ofNat' n]], ⟨p, rfl⟩, ⟨rfl, p, rfl, rfl⟩⟩
  | .tupleFromSpan n, [[a, b]] =>
    if h : b - a = Felt.ofNat' n then some ⟨0, [[a]], ⟨a, b, rfl⟩,
      ⟨a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
    else some ⟨1, [], ⟨a, b, rfl⟩, ⟨a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
  | .intoBox n, vs => box R.heap fresh n vs
  | .localBox _ n, vs => box R.heap fresh n vs
  | .staticBox _ _ cells, [] =>
    if h : R.heap.read fresh cells.length = some (cells.map Felt.ofInt) then
      some ⟨0, [[fresh]], rfl, ⟨rfl, rfl, fresh, rfl, h⟩⟩
    else none
  | .multiPop back n, [[p], [a, b]] =>
    if h : a.val ≤ b.val ∧ b.val < 2 ^ 64 then
      if fit : a.val + n ≤ b.val then
        let ws := if back then [[p + 1], [a, b - Felt.ofInt n], [b - Felt.ofInt n]]
          else [[p + 1], [a + Felt.ofInt n, b], [a]]
        some ⟨0, ws, ⟨p, a, b, rfl, h⟩, ⟨p, a, b, rfl, .inl ⟨rfl, fit, rfl⟩⟩⟩
      else
        some ⟨1, [[p + 1], [a, b]], ⟨p, a, b, rfl, h⟩,
          ⟨p, a, b, rfl, .inr ⟨rfl, Nat.lt_of_not_ge fit, rfl⟩⟩⟩
    else none
  | .unbox n, [[p]] =>
    match h : R.heap.read p n with
    | some xs => some ⟨0, [xs], ⟨p, rfl⟩, ⟨rfl, p, xs, rfl, h, rfl⟩⟩
    | none => none
  | .boxedStruct sizes, [[p]] =>
    some ⟨0, fieldPointers p sizes, ⟨p, rfl⟩, ⟨rfl, p, rfl, rfl⟩⟩
  | .boxedEnum sizes _, vs => boxedMatch R.heap sizes vs
  | .builtin .bitwise, vs => bits R.heap vs
  | .byteReverse, vs => reverseBytes R.heap vs
  | .wordWitness, vs => words vs
  | .verifyU32, [[p], [x]] =>
    if h : x.val < 2 ^ 32 then
      some ⟨0, [[p + Felt.ofNat' 2]], ⟨[p], x, rfl⟩, ⟨rfl, p, x, rfl, rfl, h⟩⟩
    else none
  | .doubleIsZero, [[x, y]] =>
    if h : [[x, y]] = [[0, 0]] then
      some ⟨0, [], ⟨x, y, rfl⟩, .inl ⟨rfl, h, rfl⟩⟩
    else some ⟨1, [[x, y]], ⟨x, y, rfl⟩, .inr ⟨rfl, h, rfl⟩⟩
  | .doubleRoot, [[p], [lo, hi]] =>
    let n := wideValue lo hi
    let r := Felt.ofNat' (Nat.sqrt n)
    if h : lo.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 ∧ r.val < 2 ^ 128 ∧
        r.val * r.val ≤ n ∧ n < (r.val + 1) * (r.val + 1) then
      some ⟨0, [[p + Felt.ofNat' 7], [r]], ⟨p, lo, hi, rfl, h.1, h.2.1⟩,
        ⟨rfl, p, lo, hi, r, rfl, rfl, h.2.2⟩⟩
    else none
  | .intRangeTryNew, vs => makeRange vs
  | .intRangePop, [[x, y]] =>
    if h : x = y then
      some ⟨0, [], ⟨x, y, rfl⟩, ⟨x, y, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
    else
      some ⟨1, [[x + 1, y], [x]], ⟨x, y, rfl⟩, ⟨x, y, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
  | .trim t, [[x]] =>
    if h : x = Felt.ofInt t then
      some ⟨0, [], ⟨x, rfl⟩, ⟨x, rfl, .inl ⟨rfl, h, rfl⟩⟩⟩
    else some ⟨1, [[x]], ⟨x, rfl⟩, ⟨x, rfl, .inr ⟨rfl, h, rfl⟩⟩⟩
  | .constrainInt bound, [[p], [x]] =>
    if h : -(2 ^ 128) ≤ asInt x then
      if lo : asInt x < bound then
        some ⟨0, [[p + 1], [x]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, rfl, .inl ⟨rfl, lo⟩⟩⟩
      else
        some ⟨1, [[p + 1], [x]], ⟨p, x, rfl, h⟩, ⟨p, x, rfl, rfl, .inr ⟨rfl, Int.not_lt.mp lo⟩⟩⟩
    else none
  | .indexEnum n, [[x]] =>
    if h : x.val < n then
      some ⟨0, [[if n ≤ 2 then x else Felt.ofInt (longSelector n x.val)]], ⟨x, rfl, h⟩,
        ⟨rfl, x, rfl, rfl⟩⟩
    else none
  | .withdrawGas k, [[p], [g]] => do
    if bound : g.val < 2 ^ 128 then
      if enough : k ≤ g.val then
        let rest ← cell (g.val - k)
        return ⟨0, [[p + 1], [rest.val]], ⟨p, g, rfl, bound⟩,
          ⟨p, g, rest.val, rfl, rfl, .inl ⟨rfl, enough, rest.property⟩⟩⟩
      else
        return ⟨1, [[p + 1], [g]], ⟨p, g, rfl, bound⟩,
          ⟨p, g, g, rfl, rfl, .inr ⟨rfl, Nat.lt_of_not_ge enough, rfl⟩⟩⟩
    else none
  | .redepositGas k, [[g]] =>
    if g.val + k < 2 ^ 128 then
      some ⟨0, [[g + Felt.ofNat' k]], ⟨[g], rfl⟩, ⟨rfl, g, rfl, rfl⟩⟩
    else none
  | .storageBase, [[p], [x]] =>
    some ⟨0, [[p + Felt.ofNat' 3], [Felt.ofNat' (x.val % storageBound)]],
      ⟨p, x, rfl⟩, ⟨rfl, p, x, rfl, rfl⟩⟩
  | .ecNeg, [[x, y]] =>
    some ⟨0, [[x, 0 - y]], ⟨x, y, rfl⟩, ⟨rfl, x, y, rfl, rfl⟩⟩
  | .ecIsZero, [[x, y]] =>
    if h : y = 0 then
      if hx : x = 0 then
        some ⟨0, [], ⟨x, y, rfl, fun _ => hx⟩, .inl ⟨rfl, by rw [hx, h], rfl⟩⟩
      else none
    else
      some ⟨1, [[x, y]], ⟨x, y, rfl, fun hy => False.elim (h hy)⟩,
        .inr ⟨rfl, by simp [h], rfl⟩⟩
  | .ecTryNew, [[x], [y]] =>
    if h : y * y = Curve.rhs x then
      some ⟨0, [[x, y]], ⟨x, y, rfl⟩, ⟨x, y, rfl, .inl ⟨rfl, rfl, h⟩⟩⟩
    else some ⟨1, [], ⟨x, y, rfl⟩, ⟨x, y, rfl, .inr ⟨rfl, rfl, h⟩⟩⟩
  | .structConstruct, vs => some ⟨0, [vs.flatten], trivial, ⟨rfl, rfl⟩⟩
  | .structDeconstruct sizes, [x] =>
    if h : x.length = sizes.sum then
      some ⟨0, splitBy sizes x, ⟨x, rfl, h⟩, ⟨rfl, x, rfl, rfl⟩⟩
    else none
  | .enumInit s n, [x] =>
    some ⟨0, [Felt.ofInt s :: (List.replicate n 0 ++ x)], ⟨x, rfl⟩, ⟨rfl, x, rfl, rfl⟩⟩
  | .enumMatch n l r, vs => match2 n l r vs
  | .enumMatchOne n, vs => match1 n vs
  | .enumMatchN n sizes _, vs => matchMany n sizes vs
  | .enumV2 true (a :: rest) _, vs => boxedMatch R.heap (a :: rest) vs
  | .enumV2 false [a] _, vs => match1 a vs
  | .enumV2 false [l, r] _, vs => match2 (max l r) l r vs
  | .enumV2 false (a :: b :: c :: rest) _, vs =>
    matchMany ((a :: b :: c :: rest).foldl max 0) (a :: b :: c :: rest) vs
  | .eq, [[x], [y]] =>
    if h : x = y then some ⟨1, [], ⟨x, y, rfl⟩, ⟨x, y, rfl, rfl, .inr ⟨rfl, h⟩⟩⟩
    else some ⟨0, [], ⟨x, y, rfl⟩, ⟨x, y, rfl, rfl, .inl ⟨rfl, h⟩⟩⟩
  | .boolBinary op, vs => boolOp op vs
  | .boolNot, [[x]] => do
    let a ← asBit x
    let h : [[x]] = [[bit a.val]] := by rw [← a.property]
    return ⟨0, [[bit (!a.val)]], ⟨a.val, h⟩, ⟨rfl, a.val, h, rfl⟩⟩
  | .u128Add, vs => add (2 ^ 128) vs
  | .smallAdd n, vs => add n vs
  | .sub n, vs => subtract n vs
  | .wideMul n, vs => wideMul n vs
  | .narrowInterval shift n, vs => narrow shift n (narrowUses n) vs
  | .wideInterval n, vs => narrow 0 n 3 vs
  | .intDiff n, vs => signedDiff n vs
  | .intWideMul, [[x], [y]] =>
    some ⟨0, [[Felt.ofInt (asInt x * asInt y)]], ⟨x, y, rfl⟩, ⟨rfl, x, y, rfl, rfl⟩⟩
  | .signedOverflow sub h _, vs => signedArithmetic sub h vs
  | .downcast n m, vs => unsignedCast n m vs
  | .downcastNonnegative hi, vs => signCast hi vs
  | .downcastBoth lo hi, vs => signedCast lo hi vs
  | .fieldDowncast lo hi, vs => castFromField lo hi vs
  | .divmod n, vs => divSmall n n vs
  | .boundedDiv n d, vs => divSmall n d vs
  | .constantDiv n d, vs => divConstant n d vs
  | .wideDiv n d _ _, vs => divFour n d vs
  | .gasReserveCreate, vs => reserve vs
  | .ecAdd, vs => addPoint vs
  | .uint128sFromFelt, vs => split128 vs
  | .uint128Divmod, vs => div128 vs
  | .uintSqrt, vs => sqrt vs
  | .mulWitness, vs => produce vs
  | .verifyMul, vs => consume vs
  | _, _ => none

private theorem transported {α β : Type} (same : α = β) {h : Option α = Option β} {x : Option α} :
    (cast h x).isSome = x.isSome := by
  subst same
  rfl

/-- The length evaluator divides in the field, so it answers every descriptor. -/
theorem length_total (R : RunContext) (fresh : Felt) {n : Nat} (pos : 0 < n) (small : n < PRIME)
    (a b : Felt) : (step R fresh (.arrayLen n) [[a, b]]).isSome := by
  change (lengthOf n [[a, b]]).isSome
  unfold lengthOf
  split
  · next one => subst one; rfl
  · next wide =>
    have nz : Felt.ofNat' n ≠ 0 := by
      intro zero
      have eq := congrArg Fin.val zero
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt small, show (0 : Felt).val = 0 by rfl] at eq
      omega
    obtain ⟨i, inverse⟩ := CairoPrime.inverse_complete nz
    have found : Felt.div? (b - a) (Felt.ofNat' n) = some ((b - a) * i) := by
      rw [Felt.div?, inverse, Option.map_some]
    have exact := (CairoPrime.div_iff nz).mpr found
    simp only [found, Option.getD_some, exact, ↓reduceDIte, eq_mpr_eq_cast, cast_cast]
    rw [transported (by rw [arrayLength, ite_eq_right wide])]
    rfl

/-- Curve addition answers every pair of points whose secant sum exists on the curve. -/
theorem add_total (R : RunContext) (fresh : Felt) {u v p x y a b : Felt} (left : Curve.On u v)
    (right : Curve.On x y) (apart : x ≠ u) (sum : Curve.secant x y u v = some (a, b))
    (on : Curve.On a b) : (step R fresh .ecAdd [[u, v, p], [x, y]]).isSome := by
  change (addPoint [[u, v, p], [x, y]]).isSome
  unfold Curve.On at left right on
  unfold addPoint
  dsimp only
  split
  · split
    · next found =>
      cases sum.symm.trans found
      split
      · rfl
      · next off => exact absurd on off
    · next missing => cases sum.symm.trans missing
  · next bad => exact absurd ⟨left, right, apart⟩ bad

/-- A table match answers every selector of one of its variants. -/
theorem table_total (R : RunContext) (fresh : Felt) {n k : Nat} {sizes : List Nat}
    (table : List Int) {x : Felt} {v : Value} (len : v.length = n) (small : k < sizes.length)
    (tag : x = Felt.ofInt (longSelector sizes.length k)) :
    (step R fresh (.enumMatchN n sizes table) [x :: v]).isSome := by
  change (matchMany n sizes [x :: v]).isSome
  unfold matchMany
  dsimp only
  cases found : (List.range sizes.length).find? fun k =>
      x == Felt.ofInt (longSelector sizes.length k) with
  | none =>
    have no := List.find?_eq_none.mp found k (List.mem_range.mpr small)
    exact absurd (beq_iff_eq.mpr tag) no
  | some j =>
    have hit := List.find?_some (p := fun k => x == Felt.ofInt (longSelector sizes.length k)) found
    have ok : v.length = n ∧ j < sizes.length ∧ x = Felt.ofInt (longSelector sizes.length j) :=
      ⟨len, List.mem_range.mp (List.mem_of_find?_eq_some found), beq_iff_eq.mp hit⟩
    change Option.isSome (dite _ (fun _ => some _) (fun _ => none)) = true
    rw [dite_eq_left_of_eq_true (eq_true ok)]
    rfl

/-- A boxed match answers every stored selector of one of its variants. -/
theorem boxed_total (R : RunContext) (fresh : Felt) {k : Nat} {sizes : List Nat} (table : List Int)
    {p : Felt} (small : k < sizes.length)
    (tag : R.heap p.val = some (variantTag sizes.length k)) :
    (step R fresh (.boxedEnum sizes table) [[p]]).isSome := by
  change (boxedMatch R.heap sizes [[p]]).isSome
  unfold boxedMatch
  dsimp only
  cases found : (List.range sizes.length).find? fun k =>
      R.heap p.val == some (variantTag sizes.length k) with
  | none =>
    have no := List.find?_eq_none.mp found k (List.mem_range.mpr small)
    exact absurd (beq_iff_eq.mpr tag) no
  | some j =>
    have hit := List.find?_some (p := fun k => R.heap p.val == some (variantTag sizes.length k)) found
    have ok : j < sizes.length ∧ R.heap p.val = some (variantTag sizes.length j) :=
      ⟨List.mem_range.mp (List.mem_of_find?_eq_some found), beq_iff_eq.mp hit⟩
    change Option.isSome (dite _ (fun _ => some _) (fun _ => none)) = true
    rw [dite_eq_left_of_eq_true (eq_true ok)]
    rfl

/-- Forgetting the proof fields produces an ordinary evaluator. -/
def run (R : RunContext) (fresh : Felt) (i : Impl) (vs : List Value) :
    Option (Nat × List Value) :=
  (step R fresh i vs).map (fun s => (s.branch, s.outputs))

/-- There is no successful result on an input outside the implementation's
precondition, or with outputs violating its Sierra relation. -/
theorem run_sound {R : RunContext} {fresh : Felt} {i : Impl} {vs ys : List Value} {b : Nat}
    (h : run R fresh i vs = some (b, ys)) :
    (i.sem R).pre vs ∧ (i.sem R).rel b vs ys := by
  obtain ⟨w, _, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨w.typed, w.valid⟩

end HairyCairoChecker.Executable
