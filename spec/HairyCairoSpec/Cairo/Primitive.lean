import HairyCairoSpec.Cairo.Wide
import HairyCairoSpec.Math.Inverse
import HairyCairoSpec.Refine.Quotient

/-!
# The corelib operations of the core

Each operation has one signature (`Prim.sig`), one meaning (`Prim.row`) and the names of the
corelib items it stands for (`Prim.upstream`). Operands are evaluated before the operation runs.
An operation is pure: it gives a value, panics with exact data, or is stuck. An upstream function
that loops or can withdraw gas is therefore never an operation; it needs a core body.

`Prim.sound` proves that an operation on operands of its signature is never stuck and returns a
value of its result type. `tools/check_cairo_semantics.py` resolves each upstream name in the
pinned 2.22.0 corelib and compares the integer rows with the pinned compiler. Trusted
specification; see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- The felt of a short string literal of at most 31 ASCII characters. -/
def short (s : String) : Felt := Fin.ofNat _ (s.toList.foldl (fun n c => n * 256 + c.toNat) 0)

/-! ## Operations -/

/-- Checked ring operations. -/
inductive Ar where
  /-- `+`. -/
  | add
  /-- `-`. -/
  | sub
  /-- `*`. -/
  | mul
  deriving DecidableEq, Repr

/-- Order tests. Equality is `Prim.eq`. -/
inductive Cmp where
  /-- `<`. -/
  | lt
  /-- `<=`. -/
  | le
  /-- `>`. -/
  | gt
  /-- `>=`. -/
  | ge
  deriving DecidableEq, Repr

/-- Eager operations on `bool`. `&&` and `||` are control flow and use `Expr.mat`. -/
inductive BoolOp where
  /-- `&`. -/
  | and
  /-- `|`. -/
  | or
  /-- `^`. -/
  | xor
  deriving DecidableEq, Repr

/-- Operations on `u256` and `u512`, and square roots. -/
inductive WideOp where
  /-- `+`, `-` and `*` on `u256`. -/
  | ar (o : Ar)
  /-- `/` on `u256`. -/
  | div
  /-- `%` on `u256`. -/
  | rem
  /-- `DivRem::div_rem` on `u256`. -/
  | divRem
  /-- `u512_safe_div_rem_by_u256`. -/
  | divRemLong
  /-- `overflowing_add`, `overflowing_sub` and `overflowing_mul` on `u256`. -/
  | overflowing (o : Ar)
  /-- `wrapping_add`, `wrapping_sub` and `wrapping_mul` on `u256`. -/
  | wrapping (o : Ar)
  /-- `&`, `|` and `^` on `u256`. -/
  | bit (o : BoolOp)
  /-- `<`, `<=`, `>` and `>=` on `u256`. -/
  | cmp (c : Cmp)
  /-- `into` from an unsigned integer to `u256`. -/
  | into (t : IntTy)
  /-- `try_into` from `u256` to an unsigned integer. -/
  | tryInto (t : IntTy)
  /-- `into` from `felt252` to `u256`. -/
  | ofFelt
  /-- `try_into` from `u256` to `felt252`. -/
  | toFelt
  /-- `wide_mul` of two `u128` into `u256`. -/
  | mul
  /-- `wide_mul` of two `u256` into `u512`. -/
  | mulLong
  /-- `try_into` from `u512` to `u256`. -/
  | narrow
  /-- `sqrt` on an unsigned integer. -/
  | sqrt (t : IntTy)
  /-- `sqrt` on `u256`. -/
  | sqrtWide
  /-- `u256_mul_mod_n`. -/
  | mulMod
  /-- `u256_inv_mod`. -/
  | inverse
  /-- `u256_div_mod_n`: the product with the inverse. -/
  | divMod
  deriving DecidableEq, Repr

/-- The corelib operations. Type arguments are explicit, so each operation has one signature. -/
inductive Prim where
  /-- An operation on wide numbers, or a square root. -/
  | wide (o : WideOp)
  /-- `+`, `-` and `*` on integers. -/
  | ar (o : Ar) (t : IntTy)
  /-- `/` on integers. -/
  | div (t : IntTy)
  /-- `%` on integers. -/
  | rem (t : IntTy)
  /-- `DivRem::div_rem`. -/
  | divRem (t : IntTy)
  /-- Unary `-` on signed integers. -/
  | neg (t : IntTy)
  /-- `overflowing_add`, `overflowing_sub` and `overflowing_mul`. Signed integers have no
  `overflowing_mul`. -/
  | overflowing (o : Ar) (t : IntTy)
  /-- `wrapping_add`, `wrapping_sub` and `wrapping_mul`, for the same types. -/
  | wrapping (o : Ar) (t : IntTy)
  /-- `wide_mul` into the integer of twice the width. -/
  | wideMul (t : IntTy)
  /-- `&`, `|` and `^` on unsigned integers. -/
  | bit (o : BoolOp) (t : IntTy)
  /-- Order tests on integers. -/
  | cmp (c : Cmp) (t : IntTy)
  /-- `+`, `-` and `*` on `felt252`. -/
  | feltAr (o : Ar)
  /-- `felt252_div`, the quotient in the field. -/
  | feltDiv
  /-- Unary `-` on `felt252`. -/
  | feltNeg
  /-- `==` from the corelib or from `derive(PartialEq)`. `!=` is `not` after it. -/
  | eq (t : Ty)
  /-- `!` on `bool`. -/
  | not
  /-- `&`, `|` and `^` on `bool`. -/
  | boolOp (o : BoolOp)
  /-- `into` between integers. -/
  | into (a b : IntTy)
  /-- `try_into` between integers. -/
  | tryInto (a b : IntTy)
  /-- `into` from an integer to `felt252`. -/
  | toFelt (t : IntTy)
  /-- `into` from `bool` to `felt252`. -/
  | boolToFelt
  /-- `try_into` from `felt252` to an integer. -/
  | ofFelt (t : IntTy)
  /-- `try_into` to `NonZero`. -/
  | toNonZero (t : Ty)
  /-- `into` from `NonZero`. -/
  | ofNonZero (t : Ty)
  /-- `Option::expect` with the message as second operand. `unwrap` passes a fixed message. -/
  | expect (t : Ty)
  /-- `Option::unwrap_or`. The default is evaluated in every case. -/
  | unwrapOr (t : Ty)
  /-- `assert(cond, message)`. The message is evaluated in every case. -/
  | assert
  /-- An enum constructor. -/
  | variant (ts : List Ty) (k : Nat)
  /-- A field of a value that is not a place. -/
  | proj (ts : List Ty) (k : Nat)
  /-- `*` on a snapshot. It reads its operand at once. -/
  | desnap (t : Ty)
  /-- `array![..]` with `n` elements. -/
  | array (t : Ty) (n : Nat)
  /-- `Array::append` as a function of the element and then the old array, which upstream takes
  by `ref` and so reads last. -/
  | append (t : Ty)
  /-- `panic(data)`. -/
  | panic

/-! ## Signatures -/

/-- The integer type of twice the width. -/
def IntTy.double (t : IntTy) : Option IntTy :=
  match t.width with
  | .w8 => some ⟨t.signed, .w16⟩ | .w16 => some ⟨t.signed, .w32⟩ | .w32 => some ⟨t.signed, .w64⟩
  | .w64 => some ⟨t.signed, .w128⟩ | .w128 => none

/-- The type of the square root: half the width, but at least 8 bits. -/
def IntTy.rootType (t : IntTy) : Option IntTy :=
  if t.signed then none else match t.width with
    | .w8 | .w16 => some u8 | .w32 => some u16 | .w64 => some u32 | .w128 => some u64

/-- Operand types and result type of an operation on wide numbers. -/
def WideOp.sig : WideOp → Option (List Ty × Ty)
  | .ar _ | .div | .rem => some ([.u256, .u256], .u256)
  | .divRem => some ([.u256, .nonzero .u256], .tup [.u256, .u256])
  | .divRemLong => some ([.u512, .nonzero .u256], .tup [.u512, .u256])
  | .cmp _ => some ([.u256, .u256], .bool)
  | .into t => if t.signed then none else some ([.int t], .u256)
  | .tryInto t => if t.signed then none else some ([.u256], .option (.int t))
  | .ofFelt => some ([.felt], .u256)
  | .toFelt => some ([.u256], .option .felt)
  | .mul => some ([.int u128, .int u128], .u256)
  | .mulLong => some ([.u256, .u256], .u512)
  | .narrow => some ([.u512], .option .u256)
  | .sqrt t => t.rootType.map fun r => ([.int t], .int r)
  | .sqrtWide => some ([.u256], .int u128)
  | .overflowing _ => some ([.u256, .u256], .tup [.u256, .bool])
  | .wrapping _ | .bit _ => some ([.u256, .u256], .u256)
  | .mulMod => some ([.u256, .u256, .nonzero .u256], .u256)
  | .inverse => some ([.u256, .nonzero .u256], .option (.nonzero .u256))
  | .divMod => some ([.u256, .u256, .nonzero .u256], .option .u256)

/-- The types whose `NonZero` the fragment has. -/
def Ty.number (t : Ty) : Bool :=
  match t with
  | .felt | .int _ => true
  | t => decide (t = .u256)

/-- Operand types and result type. An operation that Cairo does not have gives `none`. -/
def Prim.sig : Prim → Option (List Ty × Ty)
  | .wide o => o.sig
  | .ar _ t | .div t | .rem t => some ([.int t, .int t], .int t)
  | .divRem t => some ([.int t, .nonzero (.int t)], .tup [.int t, .int t])
  | .neg t => if t.signed then some ([.int t], .int t) else none
  | .overflowing o t => if t.signed ∧ o = .mul then none
      else some ([.int t, .int t], .tup [.int t, .bool])
  | .wrapping o t => if t.signed ∧ o = .mul then none else some ([.int t, .int t], .int t)
  | .wideMul t => t.double.map fun w => ([.int t, .int t], .int w)
  | .bit _ t => if t.signed then none else some ([.int t, .int t], .int t)
  | .cmp _ t => some ([.int t, .int t], .bool)
  | .feltAr _ => some ([.felt, .felt], .felt)
  | .feltDiv => some ([.felt, .nonzero .felt], .felt)
  | .feltNeg => some ([.felt], .felt)
  | .eq t => if t.comparable then some ([t, t], .bool) else none
  | .not => some ([.bool], .bool)
  | .boolOp _ => some ([.bool, .bool], .bool)
  | .into a b => if a ≠ b ∧ a.fits b = true then some ([.int a], .int b) else none
  | .tryInto a b => if a.fits b then none else some ([.int a], .option (.int b))
  | .toFelt t => some ([.int t], .felt)
  | .boolToFelt => some ([.bool], .felt)
  | .ofFelt t => some ([.felt], .option (.int t))
  | .toNonZero t => if t.number then some ([t], .option (.nonzero t)) else none
  | .ofNonZero t => if t.number then some ([.nonzero t], t) else none
  | .expect t => some ([.option t, .felt], t)
  | .unwrapOr t => some ([.option t, t], t)
  | .assert => some ([.bool, .felt], .unit)
  | .variant ts k => ts[k]?.map fun t => ([t], .enm ts)
  | .proj ts k => ts[k]?.map fun t => ([.tup ts], t)
  | .desnap t => some ([t], t)
  | .array t n => some (.replicate n t, .arr t)
  | .append t => some ([t, .arr t], .arr t)
  | .panic => some ([.arr .felt], .never)

/-! ## Meaning -/

/-- The result of one operation. -/
inductive Reply where
  /-- A value. -/
  | value (v : Val)
  /-- A panic with exactly this data. -/
  | panic (data : List Felt)
  /-- No row applies. Typing excludes this case. -/
  | stuck
  deriving DecidableEq

/-- The integer function. -/
def Ar.eval : Ar → Int → Int → Int
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

/-- The field function. -/
def Ar.evalFelt : Ar → Felt → Felt → Felt
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

/-- The order test. -/
def Cmp.eval : Cmp → Int → Int → Bool
  | .lt, a, b => decide (a < b) | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (b < a) | .ge, a, b => decide (b ≤ a)

/-- The eager test. -/
def BoolOp.eval : BoolOp → Bool → Bool → Bool
  | .and => (· && ·) | .or => (· || ·) | .xor => (· != ·)

/-- The bitwise function. -/
def BoolOp.evalNat : BoolOp → Nat → Nat → Nat
  | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

/-- The value of the type that agrees with `r` modulo the size of the type. -/
def IntTy.wrap (t : IntTy) (r : Int) : Int := (r - t.lo) % ((2 ^ t.width.bits : Nat) : Int) + t.lo

/-- The name in Cairo source. -/
def IntTy.name (t : IntTy) : String :=
  (if t.signed then "i" else "u") ++ match t.width with
    | .w8 => "8" | .w16 => "16" | .w32 => "32" | .w64 => "64" | .w128 => "128"

/-- The name in panic data. -/
def Ar.name : Ar → String
  | .add => "add" | .sub => "sub" | .mul => "mul"

/-- Panic text of a checked operation whose exact result is `r`. Only signed `+` and `-` tell the
two directions apart. -/
def Ar.message (o : Ar) (t : IntTy) (r : Int) : String :=
  t.name ++ "_" ++ o.name ++
    if t.signed ∧ r < t.lo ∧ o ≠ .mul then " Underflow" else " Overflow"

/-- `r` if it is in range, and otherwise a panic. -/
def checked (t : IntTy) (r : Int) (message : String) : Reply :=
  if t.has r then .value (.int t r) else .panic [short message]

/-- Quotient and remainder, truncated toward zero. The divisor is not zero. The quotient of the
least signed value by `-1` does not exist, and then upstream panics even if only the remainder
is used. -/
def divided (t : IntTy) (a b : Int) (out : Int → Int → Val) : Reply :=
  if t.has (a.tdiv b) then .value (out (a.tdiv b) (a.tmod b))
  else .panic [short "attempt to divide with overflow"]

/-- `/` and `%`: a failed conversion to `NonZero`, and then `DivRem`. -/
def dividedChecked (t : IntTy) (a b : Int) (out : Int → Int → Val) : Reply :=
  if b = 0 then .panic [short "Division by 0"] else divided t a b out

/-- `felt252_div`: the felt whose product with `b` is `a`. Every `b` that is not zero has one. -/
def quotient (a b : Felt) : Reply :=
  match Felt.div? a b with | some q => .value (.felt q) | none => .stuck

/-- The integer that a felt stands for in a type: its residue, or its negative residue. -/
def IntTy.ofFelt (t : IntTy) (x : Felt) : Option Int :=
  if t.has x.val then some x.val
  else if t.has ((x.val : Int) - PRIME) then some ((x.val : Int) - PRIME) else none

/-- The felts of an array of `felt252`. -/
def feltList : List Val → Option (List Felt)
  | [] => some []
  | .felt x :: vs => (feltList vs).map (x :: ·)
  | _ :: _ => none

/-- The number below `n` whose product with `a` leaves the remainder one, if there is one. -/
def inverseOf (a n : List Val) : Option Int :=
  (Refine.TypedFlow.modInverse (whole a).toNat (whole n).toNat).map fun (r : Nat) => (r : Int)

/-- The meaning of an operation on wide numbers. `limbs` splits a number that is in range. -/
def WideOp.row : WideOp → List Val → Reply
  | .ar o, [.tup a, .tup b] =>
      let r := o.eval (whole a) (whole b)
      if 0 ≤ r ∧ r < limbSize ^ 2 then .value (.wide 2 r)
      else .panic [short ("u256_" ++ o.name ++ " Overflow")]
  | .div, [.tup a, .tup b] => if whole b = 0 then .panic [short "Division by 0"]
      else .value (.wide 2 ((whole a).tdiv (whole b)))
  | .rem, [.tup a, .tup b] => if whole b = 0 then .panic [short "Division by 0"]
      else .value (.wide 2 ((whole a).tmod (whole b)))
  | .divRem, [.tup a, .tup b] =>
      .value (.tup [.wide 2 ((whole a).tdiv (whole b)), .wide 2 ((whole a).tmod (whole b))])
  | .divRemLong, [.tup a, .tup b] =>
      .value (.tup [.wide 4 ((whole a).tdiv (whole b)), .wide 2 ((whole a).tmod (whole b))])
  | .cmp c, [.tup a, .tup b] => .value (.bool (c.eval (whole a) (whole b)))
  | .into _, [.int _ x] => .value (.wide 2 x)
  | .tryInto t, [.tup a] =>
      .value (Val.option (if t.has (whole a) then some (.int t (whole a)) else none))
  | .ofFelt, [.felt x] => .value (.wide 2 x.val)
  | .toFelt, [.tup a] =>
      .value (Val.option (if whole a < PRIME then some (.felt (Felt.ofInt (whole a))) else none))
  | .mul, [.int _ a, .int _ b] => .value (.wide 2 (a * b))
  | .mulLong, [.tup a, .tup b] => .value (.wide 4 (whole a * whole b))
  | .narrow, [.tup a] =>
      .value (Val.option (if whole a < limbSize ^ 2 then some (.wide 2 (whole a)) else none))
  | .sqrt t, [.int _ x] =>
      match t.rootType with | some r => .value (.int r (root 64 x.toNat)) | none => .stuck
  | .sqrtWide, [.tup a] => .value (.int u128 (root 128 (whole a).toNat))
  | .overflowing o, [.tup a, .tup b] =>
      let r := o.eval (whole a) (whole b)
      .value (.tup [.wide 2 r, .bool (!decide (0 ≤ r ∧ r < limbSize ^ 2))])
  | .wrapping o, [.tup a, .tup b] => .value (.wide 2 (o.eval (whole a) (whole b)))
  | .bit o, [.tup a, .tup b] => .value (.wide 2 (o.evalNat (whole a).toNat (whole b).toNat))
  | .mulMod, [.tup a, .tup b, .tup n] => .value (.wide 2 ((whole a * whole b).tmod (whole n)))
  | .inverse, [.tup a, .tup n] => .value (Val.option ((inverseOf a n).map (.wide 2)))
  | .divMod, [.tup a, .tup b, .tup n] => .value (Val.option
      ((inverseOf b n).map fun i => .wide 2 ((whole a * i).tmod (whole n))))
  | _, _ => .stuck

/-- The meaning on operands of the signature. -/
def Prim.row : Prim → List Val → Reply
  | .ar o t, [.int _ a, .int _ b] => checked t (o.eval a b) (o.message t (o.eval a b))
  | .div t, [.int _ a, .int _ b] => dividedChecked t a b fun q _ => .int t q
  | .rem t, [.int _ a, .int _ b] => dividedChecked t a b fun _ r => .int t r
  | .divRem t, [.int _ a, .int _ b] => divided t a b fun q r => .tup [.int t q, .int t r]
  | .neg t, [.int _ a] => checked t (-a) (t.name ++ "_neg Underflow")
  | .overflowing o t, [.int _ a, .int _ b] =>
      .value (.tup [.int t (t.wrap (o.eval a b)), .bool (!t.has (o.eval a b))])
  | .wrapping o t, [.int _ a, .int _ b] => .value (.int t (t.wrap (o.eval a b)))
  | .wideMul t, [.int _ a, .int _ b] =>
      match t.double with | some w => .value (.int w (a * b)) | none => .stuck
  | .bit o t, [.int _ a, .int _ b] => .value (.int t (o.evalNat a.toNat b.toNat))
  | .cmp c _, [.int _ a, .int _ b] => .value (.bool (c.eval a b))
  | .feltAr o, [.felt a, .felt b] => .value (.felt (o.evalFelt a b))
  | .feltDiv, [.felt a, .felt b] => quotient a b
  | .feltNeg, [.felt a] => .value (.felt (0 - a))
  | .eq _, [a, b] => .value (.bool (decide (a = b)))
  | .not, [.enm k _] => .value (.bool (k == 0))
  | .boolOp o, [.enm k _, .enm l _] => .value (.bool (o.eval (k == 1) (l == 1)))
  | .into _ b, [.int _ x] => .value (.int b x)
  | .tryInto _ b, [.int _ x] =>
      .value (Val.option (if b.has x then some (.int b x) else none))
  | .toFelt _, [.int _ x] => .value (.felt (Felt.ofInt x))
  | .boolToFelt, [.enm k _] => .value (.felt (if k = 0 then 0 else 1))
  | .ofFelt t, [.felt x] => .value (Val.option ((t.ofFelt x).map (.int t)))
  | .toNonZero _, [v] => .value (Val.option (if v.zero then none else some v))
  | .ofNonZero _, [v] => .value v
  | .expect _, [.enm 0 v, .felt _] => .value v
  | .expect _, [.enm _ _, .felt e] => .panic [e]
  | .unwrapOr _, [.enm 0 v, _] => .value v
  | .unwrapOr _, [.enm _ _, d] => .value d
  | .assert, [.enm k _, .felt e] => if k = 0 then .panic [e] else .value .unit
  | .variant _ k, [v] => .value (.enm k v)
  | .proj _ k, [.tup vs] => match vs[k]? with | some v => .value v | none => .stuck
  | .desnap _, [v] => .value v
  | .array _ _, vs => .value (.arr vs)
  | .append _, [v, .arr vs] => .value (.arr (vs ++ [v]))
  | .panic, [.arr vs] => match feltList vs with | some d => .panic d | none => .stuck
  | .wide o, vs => o.row vs
  | _, _ => .stuck

/-- The operation. Operands outside the signature are stuck, whatever the row would give. -/
def Prim.eval (p : Prim) (vs : List Val) : Reply :=
  match p.sig with
  | some (ts, _) => if Ty.hasAll ts vs then p.row vs else .stuck
  | none => .stuck

/-! ## Upstream definitions -/

/-- An item of the pinned corelib: a file below `corelib/src` and the first words of the item.
Visibility and linkage words may be left out. -/
structure Item where
  /-- The file. -/
  file : String
  /-- Text that starts exactly one item of the file. -/
  text : String

/-- The type name inside an `impl` name. -/
def IntTy.implName (t : IntTy) : String :=
  (if t.signed then "I" else "U") ++ (t.name.drop 1).toString

/-- The trait of a ring operation. -/
def Ar.traitName : Ar → String
  | .add => "Add" | .sub => "Sub" | .mul => "Mul"

/-- The trait of a bitwise operation. -/
def BoolOp.traitName : BoolOp → String
  | .and => "BitAnd" | .or => "BitOr" | .xor => "BitXor"

/-- An item of `integer.cairo`. -/
def intItem (text : String) : Item := ⟨"integer.cairo", text⟩

/-- `/` and `%` through `NonZero` and `DivRem`. -/
def divItems (t : IntTy) (name : String) : List Item :=
  [intItem s!"impl {t.implName}{name} = by_div_rem::{name}Impl<{t.name}>;",
    intItem s!"pub impl {name}Impl<T, +DivRem<T>"]

/-- The corelib items behind an operation on wide numbers. -/
def WideOp.upstream : WideOp → List Item
  | .ar o => [intItem s!"impl U256{o.traitName} of {o.traitName}<u256>"]
  | .div => [intItem "impl U256Div = by_div_rem::DivImpl<u256>;", intItem "pub impl DivImpl<T, +DivRem<T>"]
  | .rem => [intItem "impl U256Rem = by_div_rem::RemImpl<u256>;", intItem "pub impl RemImpl<T, +DivRem<T>"]
  | .divRem => [intItem "impl U256DivRem of DivRem<u256>"]
  | .divRemLong => [intItem "fn u512_safe_div_rem_by_u256("]
  | .cmp _ => [intItem "impl U256PartialOrd of PartialOrd<u256>", ⟨"traits.cairo", "pub trait PartialOrd<T>"⟩]
  | .into t => [intItem s!"impl {t.implName}IntoU256 of Into<{t.name}, u256>"]
  | .tryInto t => [intItem s!"impl U256TryInto{t.implName} of TryInto<u256, {t.name}>"]
  | .ofFelt => [intItem "pub(crate) impl Felt252IntoU256 of Into<felt252, u256>"]
  | .toFelt => [intItem "pub(crate) impl U256TryIntoFelt252 of TryInto<u256, felt252>"]
  | .mul => [⟨"num/traits/ops/widemul.cairo", "impl WideMulU128 of WideMul<u128, u128>"⟩]
  | .mulLong => [⟨"num/traits/ops/widemul.cairo", "impl WideMulU256 of WideMul<u256, u256>"⟩]
  | .narrow => [intItem "impl U512TryIntoU256 of TryInto<u512, u256>"]
  | .sqrt t => [⟨"num/traits/ops/sqrt.cairo", s!"impl Sqrt{t.implName} of Sqrt<{t.name}>"⟩]
  | .sqrtWide => [⟨"num/traits/ops/sqrt.cairo", "impl SqrtU256 of Sqrt<u256>"⟩]
  | .overflowing o =>
      [intItem s!"impl U256Overflowing{o.traitName} of crate::num::traits::Overflowing{o.traitName}<u256>"]
  | .wrapping o => [intItem s!"impl U256Wrapping{o.traitName} = crate::num::traits::",
      ⟨"num/traits/ops/wrapping.cairo", s!"pub(crate) impl TWrapping{o.traitName}<"⟩]
  | .bit o => [intItem s!"impl U256{o.traitName} of {o.traitName}<u256>"]
  | .mulMod => [⟨"math.cairo", "fn u256_mul_mod_n("⟩]
  | .inverse => [⟨"math.cairo", "fn u256_inv_mod("⟩]
  | .divMod => [⟨"math.cairo", "fn u256_div_mod_n("⟩]

mutual
/-- The implementations behind `==`. A derived one compares the members or variants. -/
def Ty.eqItems : Ty → List Item
  | .felt => [⟨"lib.cairo", "impl Felt252PartialEq of PartialEq<felt252>"⟩]
  | .int t => [intItem s!"impl {t.implName}PartialEq of PartialEq<{t.name}>"]
  | .nonzero t => ⟨"zeroable.cairo", "impl NonZeroPartialEq<T"⟩ :: t.eqItems
  | .tup ts => ⟨"tuple.cairo", "pub impl TuplePartialEq<"⟩ :: Ty.allEqItems ts
  | .enm ts => ⟨"lib.cairo", "impl BoolPartialEq of PartialEq<bool>"⟩ :: Ty.allEqItems ts
  | .arr _ => []
/-- `Ty.eqItems` for each member. -/
def Ty.allEqItems : List Ty → List Item
  | [] => []
  | t :: ts => t.eqItems ++ Ty.allEqItems ts
end

/-- The corelib items that define an operation. Constructors, field access and `*` belong to the
language and have none. -/
def Prim.upstream : Prim → List Item
  | .wide o => o.upstream
  | .ar o t => [intItem s!"impl {t.implName}{o.traitName} of {o.traitName}<{t.name}>"]
  | .div t => divItems t "Div"
  | .rem t => divItems t "Rem"
  | .divRem t =>
      if t.signed then [intItem s!"impl {t.implName}DivRem = signed_div_rem::{t.implName}DivRem;",
        intItem "impl DivRemImpl<"]
      else [intItem s!"impl {t.implName}DivRem of DivRem<{t.name}>"]
  | .neg t => [intItem s!"impl {t.implName}Neg of Neg<{t.name}>"]
  | .overflowing o t => if t.signed then
        [intItem s!"impl {t.implName}Overflowing{o.traitName} = signed_int_impls::",
          intItem s!"pub impl Overflowing{o.traitName}Impl<"]
      else [intItem s!"impl {t.implName}Overflowing{o.traitName} of crate::num::traits::"]
  | .wrapping o t => if t.signed then
        [intItem s!"impl {t.implName}Wrapping{o.traitName} = signed_int_impls::",
          intItem s!"pub impl Wrapping{o.traitName}Impl<"]
      else [intItem s!"impl {t.implName}Wrapping{o.traitName} = crate::num::traits::",
        ⟨"num/traits/ops/wrapping.cairo", s!"pub(crate) impl TWrapping{o.traitName}<"⟩]
  | .wideMul t => [⟨"num/traits/ops/widemul.cairo",
      s!"impl WideMul{t.implName} of WideMul<{t.name}, {t.name}>"⟩]
  | .bit o t =>
      let path := if t.width = .w128 then "crate::traits::" else ""
      [intItem s!"impl {t.implName}{o.traitName} of {path}{o.traitName}<{t.name}>"]
  | .cmp _ t => [intItem s!"impl {t.implName}PartialOrd of PartialOrd<{t.name}>",
      ⟨"traits.cairo", "pub trait PartialOrd<T>"⟩]
  | .feltAr o => [⟨"lib.cairo", s!"impl Felt252{o.traitName} of {o.traitName}<felt252>"⟩]
  | .feltDiv => [⟨"lib.cairo", "fn felt252_div("⟩]
  | .feltNeg => [⟨"lib.cairo", "impl Felt252Neg of Neg<felt252>"⟩]
  | .eq t => t.eqItems
  | .not => [⟨"lib.cairo", "impl BoolNot of Not<bool>"⟩]
  | .boolOp o => [⟨"lib.cairo", s!"impl Bool{o.traitName} of {o.traitName}<bool>"⟩]
  | .into a b =>
      [intItem s!"impl Upcastable{a.implName}{b.implName} of Upcastable<{a.name}, {b.name}>;",
        intItem "impl UpcastableInto<From, To"]
  | .tryInto a b => [intItem s!"impl Downcastable{a.implName} of DowncastableInt<{a.name}>;",
      intItem s!"impl Downcastable{b.implName} of DowncastableInt<{b.name}>;",
      intItem "impl DowncastableIntTryInto<"]
  | .toFelt t => [intItem s!"pub(crate) impl {t.implName}IntoFelt252 of Into<{t.name}, felt252>"]
  | .boolToFelt => [⟨"lib.cairo", "impl BoolIntoFelt252 of Into<bool, felt252>"⟩]
  | .ofFelt t => [intItem s!"impl Felt252TryInto{t.implName} of TryInto<felt252, {t.name}>"]
  | .toNonZero .felt => [⟨"lib.cairo", "impl Felt252TryIntoNonZero of TryInto<felt252, NonZero<felt252>>"⟩]
  | .toNonZero (.int t) => [intItem s!"impl {t.implName}TryIntoNonZero "]
  | .toNonZero _ => [intItem "impl U256TryIntoNonZero of TryInto<u256, NonZero<u256>>"]
  | .ofNonZero _ => [⟨"zeroable.cairo", "pub(crate) impl NonZeroIntoImpl<T>"⟩]
  | .expect _ => [⟨"option.cairo", "const fn expect(self: Option<T>, err: felt252) -> T {"⟩]
  | .unwrapOr _ =>
      [⟨"option.cairo", "const fn unwrap_or<+Destruct<T>>(self: Option<T>, default: T) -> T {"⟩]
  | .assert => [⟨"lib.cairo", "pub const fn assert(cond: bool, err_code: felt252)"⟩]
  | .array _ _ => [⟨"array.cairo", "fn array_new<T>"⟩,
      ⟨"array.cairo", "fn array_append<T>"⟩]
  | .append _ => [⟨"array.cairo", "fn array_append<T>"⟩]
  | .panic => [⟨"panics.cairo", "fn panic("⟩]
  | .variant _ _ | .proj _ _ | .desnap _ => []

/-! ## Every operation is total on its signature -/

/-- The value of an integer operand. -/
theorem Ty.has_int {t : IntTy} {v : Val} (h : (Ty.int t).has v = true) :
    ∃ z, v = .int t z ∧ t.has z = true := by
  cases v <;> simp [Ty.has] at h
  case int s z => exact ⟨z, by rw [h.1], h.2⟩

/-- An integer in the range of its type is an operand of it. -/
theorem Ty.int_has {t : IntTy} {z : Int} (h : t.has z = true) : (Ty.int t).has (.int t z) = true := by
  simpa [Ty.has] using h

/-- The value of a `NonZero` operand. -/
theorem Ty.has_nonzero {t : Ty} {v : Val} :
    (Ty.nonzero t).has v = true ↔ t.has v = true ∧ v.zero = false := by
  simp only [Ty.has, Bool.and_eq_true, Bool.not_eq_true']

/-- The value of a `felt252` operand. -/
theorem Ty.has_felt {v : Val} (h : Ty.felt.has v = true) : ∃ x, v = .felt x := by
  cases v <;> simp [Ty.has] at h
  case felt x => exact ⟨x, rfl⟩

/-- The value of an array operand. -/
theorem Ty.has_arr {t : Ty} {v : Val} (h : (Ty.arr t).has v = true) :
    ∃ vs, v = .arr vs ∧ ∀ w ∈ vs, t.has w = true := by
  cases v <;> simp [Ty.has] at h
  case arr vs => exact ⟨vs, rfl, h⟩

/-- The value of an enum operand. -/
theorem Ty.has_enm {ts : List Ty} {v : Val} (h : (Ty.enm ts).has v = true) :
    ∃ k w t, v = .enm k w ∧ ts[k]? = some t ∧ t.has w = true := by
  cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
  case enm k w => obtain ⟨t, a, b⟩ := Ty.hasAt_iff.mp h; exact ⟨k, w, t, rfl, a, b⟩

theorem Ty.has_bool (b : Bool) : Ty.bool.has (.bool b) = true := by cases b <;> rfl

/-- The two values of `bool`. -/
theorem Ty.has_bool_iff {v : Val} : Ty.bool.has v = true ↔ ∃ b, v = .bool b := by
  constructor
  · intro h
    obtain ⟨k, w, t, rfl, e, hw⟩ := Ty.has_enm h
    have unit : ∀ w, Ty.unit.has w = true → w = .unit := by
      intro w hw
      cases w <;> simp only [Ty.has, Bool.false_eq_true] at hw
      case tup vs => cases vs with
        | nil => rfl
        | cons => simp [Ty.hasAll] at hw
    match k, e with
    | 0, e => cases e; exact ⟨false, by rw [unit w hw]; rfl⟩
    | 1, e => cases e; exact ⟨true, by rw [unit w hw]; rfl⟩
    | k + 2, e => simp at e
  · rintro ⟨b, rfl⟩; exact Ty.has_bool b

theorem Ty.has_option_iff {t : Ty} {v : Val} : (Ty.option t).has v = true ↔
    v = .option none ∨ ∃ w, v = .option (some w) ∧ t.has w = true := by
  constructor
  · intro h
    obtain ⟨k, w, s, rfl, e, hw⟩ := Ty.has_enm h
    match k, e with
    | 0, e => cases e; exact .inr ⟨w, rfl, hw⟩
    | 1, e =>
      cases e
      cases w <;> simp only [Ty.has, Bool.false_eq_true] at hw
      case tup vs => cases vs with
        | nil => exact .inl rfl
        | cons => simp [Ty.hasAll] at hw
    | k + 2, e => simp at e
  · rintro (rfl | ⟨w, rfl, h⟩)
    · rfl
    · simpa [Ty.has, Ty.hasAt] using h

theorem feltList_total : ∀ {vs : List Val}, (∀ v ∈ vs, Ty.felt.has v = true) →
    ∃ d, feltList vs = some d
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨x, rfl⟩ := Ty.has_felt (h v (by simp))
    obtain ⟨d, e⟩ := feltList_total (vs := vs) fun w m => h w (by simp [m])
    exact ⟨x :: d, by simp [feltList, e]⟩

/-- A reply that is not stuck and whose value has the type. -/
def Reply.Typed (t : Ty) : Reply → Prop
  | .value v => t.has v = true
  | .panic _ => True
  | .stuck => False

theorem checked_typed (t : IntTy) (r : Int) (m : String) :
    (checked t r m).Typed (.int t) := by
  unfold checked; split
  · next h => simpa [Reply.Typed, Ty.has] using h
  · trivial

/-- A remainder lies between zero and the dividend. -/
theorem IntTy.has_tmod {t : IntTy} {a b : Int} (h : t.has a = true) :
    t.has (a.tmod b) = true := by
  have lo := t.lo_le_zero
  have hi := t.zero_le_hi
  have size : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  rw [IntTy.has_iff] at h ⊢
  rcases Int.le_total 0 a with p | p
  · have := Int.tmod_nonneg b p
    omega
  · have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at this
    omega

theorem divided_typed {t : IntTy} {a b : Int} (h : t.has a = true) {s : Ty}
    {out : Int → Int → Val}
    (typed : ∀ q r, t.has q = true → t.has r = true → s.has (out q r) = true) :
    (divided t a b out).Typed s := by
  unfold divided; split
  · next q => exact typed _ _ q (IntTy.has_tmod h)
  · trivial

theorem dividedChecked_typed {t : IntTy} {a b : Int} (h : t.has a = true) {s : Ty}
    {out : Int → Int → Val}
    (typed : ∀ q r, t.has q = true → t.has r = true → s.has (out q r) = true) :
    (dividedChecked t a b out).Typed s := by
  unfold dividedChecked; split
  · trivial
  · exact divided_typed h typed

theorem quotient_value (a : Felt) {b : Felt} (no : b ≠ 0) : ∃ q, quotient a b = .value (.felt q) := by
  obtain ⟨i, e⟩ := Refine.CairoPrime.inverse_complete no
  exact ⟨a * i, by unfold quotient Felt.div?; rw [e]; rfl⟩

theorem Val.option_typed {t : Ty} {o : Option Val} (h : ∀ v, o = some v → t.has v = true) :
    (Ty.option t).has (.option o) = true := by
  cases o with
  | none => rfl
  | some v => exact Ty.has_option_iff.mpr (.inr ⟨v, rfl, h v rfl⟩)

theorem Val.option_map_typed {α : Type} {t : Ty} {o : Option α} {f : α → Val}
    (h : ∀ a, o = some a → t.has (f a) = true) : (Ty.option t).has (.option (o.map f)) = true :=
  Val.option_typed fun _ e => by obtain ⟨a, q, rfl⟩ := Option.map_eq_some_iff.mp e; exact h a q

theorem Val.option_ite_typed {t : Ty} {c : Prop} [Decidable c] {v : Val} (h : c → t.has v = true) :
    (Ty.option t).has (.option (if c then some v else none)) = true := by
  split
  · next q => exact Val.option_typed fun _ e => Option.some.inj e ▸ h q
  · rfl

theorem Ty.has_pair {s t : Ty} {v w : Val} (hv : s.has v = true) (hw : t.has w = true) :
    (Ty.tup [s, t]).has (.tup [v, w]) = true := by
  simp only [Ty.has.eq_def (.tup _), Ty.hasAll, hv, hw, Bool.and_self]

theorem IntTy.has_wrap (t : IntTy) (r : Int) : t.has (t.wrap r) = true := by
  have pos : (0 : Int) < ((2 ^ t.width.bits : Nat) : Int) := by
    exact_mod_cast Nat.two_pow_pos _
  have x := Int.emod_nonneg (r - t.lo) (Int.ne_of_gt pos)
  have y := Int.emod_lt_of_pos (r - t.lo) pos
  have size : t.hi = t.lo + ((2 ^ t.width.bits : Nat) : Int) - 1 := by
    obtain ⟨s, w⟩ := t; cases s <;> cases w <;> decide
  rw [IntTy.has_iff, IntTy.wrap]; omega

theorem IntTy.has_double {t w : IntTy} (d : t.double = some w) {a b : Int} (ha : t.has a = true)
    (hb : t.has b = true) : w.has (a * b) = true := by
  have size {x : Int} (h : t.has x = true) : x.natAbs ≤ max t.lo.natAbs t.hi.natAbs := by
    rw [IntTy.has_iff] at h; omega
  have sign (u : t.signed = false) {x : Int} (h : t.has x = true) : 0 ≤ x := by
    simpa [IntTy.lo, u] using (IntTy.has_iff.mp h).1
  have bound := Nat.mul_le_mul (size ha) (size hb)
  rw [← Int.natAbs_mul] at bound
  have room : ∀ m, m = max t.lo.natAbs t.hi.natAbs →
      ((m * m : Nat) : Int) ≤ w.hi ∧ w.lo ≤ if t.signed then -((m * m : Nat) : Int) else 0 := by
    rintro _ rfl
    obtain ⟨s, v⟩ := t
    cases s <;> cases v <;> cases d <;> decide
  have room := room _ rfl
  rw [IntTy.has_iff]
  cases s : t.signed <;> simp only [s, Bool.false_eq_true, ite_false, ite_true] at room
  · have := Int.mul_nonneg (sign s ha) (sign s hb); omega
  · omega

theorem IntTy.has_bit {t : IntTy} (u : t.signed = false) (o : BoolOp) {a b : Int}
    (ha : t.has a = true) (hb : t.has b = true) : t.has (o.evalNat a.toNat b.toNat) = true := by
  rw [IntTy.has_iff] at *
  simp only [IntTy.lo, IntTy.hi, u, Bool.false_eq_true, ite_false] at *
  have x : a.toNat < 2 ^ t.width.bits := by omega
  have y : b.toNat < 2 ^ t.width.bits := by omega
  have r : o.evalNat a.toNat b.toNat < 2 ^ t.width.bits := by
    cases o
    · exact Nat.and_lt_two_pow _ y
    · exact Nat.or_lt_two_pow x y
    · exact Nat.xor_lt_two_pow x y
  omega

/-- Reduces a list typing hypothesis to one equation for each operand. -/
theorem Ty.hasAll_one {t : Ty} {vs : List Val} (h : Ty.hasAll [t] vs = true) :
    ∃ v, vs = [v] ∧ t.has v = true := by
  match vs, h with
  | [v], h => exact ⟨v, rfl, by simpa [Ty.hasAll] using h⟩
  | [], h | _ :: _ :: _, h => simp [Ty.hasAll] at h

theorem Ty.hasAll_two {s t : Ty} {vs : List Val} (h : Ty.hasAll [s, t] vs = true) :
    ∃ v w, vs = [v, w] ∧ s.has v = true ∧ t.has w = true := by
  match vs, h with
  | [v, w], h => exact ⟨v, w, rfl, by simpa [Ty.hasAll] using h⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Ty.hasAll] at h

theorem Ty.hasAll_three {s t u : Ty} {vs : List Val} (h : Ty.hasAll [s, t, u] vs = true) :
    ∃ v w x, vs = [v, w, x] ∧ s.has v = true ∧ t.has w = true ∧ u.has x = true := by
  match vs, h with
  | [v, w, x], h => exact ⟨v, w, x, rfl, by simpa [Ty.hasAll] using h⟩
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [Ty.hasAll] at h

theorem Ty.hasAll_replicate {t : Ty} : ∀ {n : Nat} {vs : List Val},
    Ty.hasAll (.replicate n t) vs = true → ∀ v ∈ vs, t.has v = true
  | 0, [], _, _, m => by simp at m
  | 0, _ :: _, h, _, _ => by simp [Ty.hasAll] at h
  | _ + 1, [], _, _, m => by simp at m
  | n + 1, w :: ws, h, v, m => by
    simp only [List.replicate_succ, Ty.hasAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact Ty.hasAll_replicate h.2 v m

/-- The limbs of a wide operand. -/
theorem Ty.has_limbs {n : Nat} {v : Val} (h : (Ty.tup (.replicate n (.int u128))).has v = true) :
    ∃ a, v = .tup a ∧ 0 ≤ whole a ∧ whole a < limbSize ^ n ∧ limbs n (whole a) = a := by
  cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
  case tup a => exact ⟨a, rfl, whole_typed h⟩

theorem Ty.has_u256 {v : Val} (h : Ty.u256.has v = true) :
    ∃ a, v = .tup a ∧ 0 ≤ whole a ∧ whole a < limbSize ^ 2 := by
  obtain ⟨a, e, lo, hi, _⟩ := Ty.has_limbs (n := 2) h; exact ⟨a, e, lo, hi⟩

theorem Ty.has_u512 {v : Val} (h : Ty.u512.has v = true) : ∃ a, v = .tup a := by
  obtain ⟨a, e, _⟩ := Ty.has_limbs (n := 4) h; exact ⟨a, e⟩

/-- A wide value is typed. -/
theorem Val.wide_typed (n : Nat) (z : Int) : (Ty.tup (.replicate n (.int u128))).has (.wide n z) = true :=
  limbs_typed n z

theorem IntTy.has_root {t r : IntTy} (h : t.rootType = some r) {x : Int} (hx : t.has x = true) :
    r.has (root 64 x.toNat) = true := by
  have fits : ∀ b : Nat, 0 < b * b → b * b ≤ 4 ^ 64 → t.hi < (b * b : Nat) → (b : Int) ≤ r.hi + 1 → r.lo = 0 →
      r.has (root 64 x.toNat) = true := by
    intro b pos big top type low
    have hi := (IntTy.has_iff.mp hx).2
    have small : x.toNat < b * b := by omega
    have := root_lt (k := 64) (by omega) small
    rw [IntTy.has_iff, low]; omega
  obtain ⟨s, w⟩ := t
  cases s <;> cases w <;> simp only [IntTy.rootType, Bool.false_eq_true, ite_false, ite_true,
    reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact fits (2 ^ 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fits (2 ^ 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fits (2 ^ 16) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fits (2 ^ 32) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fits (2 ^ 64) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Limbs that are all zero stand for zero. -/
theorem whole_zero : ∀ {n : Nat} {z : Int}, Val.zeros (limbs n z) = true → whole (limbs n z) = 0
  | 0, _, _ => rfl
  | n + 1, z, h => by
    simp only [limbs, Val.zeros, Val.zero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [limbs, whole, h.1, whole_zero h.2]; decide

/-- The inverse is a number of two limbs that is not zero. -/
theorem inverse_typed {a n : List Val} {r : Int} (small : whole n < limbSize ^ 2)
    (h : inverseOf a n = some r) : (Ty.nonzero .u256).has (.wide 2 r) = true := by
  obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨pos, less, _⟩ := Refine.TypedFlow.modInverse_some e
  refine Ty.has_nonzero.mpr ⟨Val.wide_typed 2 _, ?_⟩
  cases z : Val.zero (.wide 2 m) with
  | false => rfl
  | true =>
    have := whole_zero z
    rw [whole_limbs (by omega) (by omega)] at this
    omega

/-- Writes a typed operand as a value of its type. What typing says about the value stays in the context.
The guards only choose the lemma: they are cheaper than a lemma that does not fit. -/
local syntax "operand " ident : tactic
macro_rules
  | `(tactic| operand $x) => `(tactic| first
    | (guard_hyp $x :~ (Ty.int _).has _ = true; obtain ⟨_, e, _⟩ := Ty.has_int $x; subst e; clear $x)
    | (guard_hyp $x :~ Ty.u256.has _ = true; obtain ⟨_, e, _, _⟩ := Ty.has_u256 $x; subst e; clear $x)
    | (guard_hyp $x :~ Ty.felt.has _ = true; obtain ⟨_, e⟩ := Ty.has_felt $x; subst e; clear $x)
    | (guard_hyp $x :~ Ty.bool.has _ = true; obtain ⟨_, e⟩ := Ty.has_bool_iff.mp $x; subst e; clear $x)
    | (guard_hyp $x :~ (Ty.arr _).has _ = true; obtain ⟨_, e, _⟩ := Ty.has_arr $x; subst e; clear $x)
    | (guard_hyp $x :~ Ty.u512.has _ = true; obtain ⟨_, e⟩ := Ty.has_u512 $x; subst e; clear $x)
    | (guard_hyp $x :~ (Ty.nonzero _).has _ = true
       obtain ⟨y, _⟩ := Ty.has_nonzero.mp $x; clear $x; operand y)
    | skip)

/-- Reads the operand types and the result type off the equation of a signature. -/
macro "signature " s:ident : tactic => `(tactic| first
  | cases $s:ident
  | (simp only [WideOp.sig, Prim.sig, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, Bool.not_eq_true] at $s:ident
     first
     | (obtain ⟨_, e, r⟩ := $s; subst e r)
     | (obtain ⟨_, _, e, r⟩ := $s; subst e r)))

/-- Reads a signature and then every operand. -/
local macro "operands " s:ident h:ident : tactic => `(tactic| (
  signature $s
  first
  | (guard_hyp $h :~ Ty.hasAll [_] _ = true
     obtain ⟨_, e, x⟩ := Ty.hasAll_one $h; subst e; clear $h; operand x)
  | (guard_hyp $h :~ Ty.hasAll [_, _] _ = true
     obtain ⟨_, _, e, x, y⟩ := Ty.hasAll_two $h; subst e; clear $h; operand x; operand y)
  | (obtain ⟨_, _, _, e, x, y, z⟩ := Ty.hasAll_three $h; subst e; clear $h
     operand x; operand y; operand z)))

/-- **An operation on wide numbers is total and typed on its signature.** -/
theorem WideOp.row_typed (o : WideOp) {ts : List Ty} {out : Ty} (s : o.sig = some (ts, out))
    {vs : List Val} (h : Ty.hasAll ts vs = true) : (o.row vs).Typed out := by
  have two := fun z => Val.wide_typed 2 z
  have four := fun z => Val.wide_typed 4 z
  cases o <;> operands s h
  case ar | div | rem =>
    show Reply.Typed _ (ite _ _ _)
    split <;> first | exact two _ | trivial
  case wrapping | bit | mulMod | into | ofFelt | mul => exact two _
  case mulLong => exact four _
  case cmp => exact Ty.has_bool _
  case divRem => exact Ty.has_pair (two _) (two _)
  case divRemLong => exact Ty.has_pair (four _) (two _)
  case overflowing => exact Ty.has_pair (two _) (Ty.has_bool _)
  case divMod => exact Val.option_map_typed fun _ _ => two _
  case inverse => exact Val.option_map_typed fun _ found => inverse_typed ‹_› found
  case tryInto => exact Val.option_ite_typed Ty.int_has
  case toFelt => exact Val.option_ite_typed fun _ => rfl
  case narrow => exact Val.option_ite_typed fun _ => two _
  case sqrt t r d a ha =>
    unfold WideOp.row
    simp only [d]; exact Ty.int_has (IntTy.has_root d ha)
  case sqrtWide a lo hi =>
    have small : (whole a).toNat < 2 ^ 128 * 2 ^ 128 := by
      have : limbSize ^ 2 = ((2 ^ 128 * 2 ^ 128 : Nat) : Int) := by decide
      omega
    have := root_lt (k := 128) (by simpa using small) small
    exact Ty.int_has (u128_has_iff.mpr (by simp only [limbSize]; omega))

/-- **An operation is total and typed on its signature.** The table has no missing row. -/
theorem Prim.row_typed (p : Prim) {ts : List Ty} {out : Ty} (s : p.sig = some (ts, out))
    {vs : List Val} (h : Ty.hasAll ts vs = true) : (p.row vs).Typed out := by
  cases p
  case wide o => exact o.row_typed s h
  case array t n =>
    cases s
    unfold Prim.row
    simpa [Reply.Typed, Ty.has] using Ty.hasAll_replicate h
  all_goals operands s h
  case ar | neg => exact checked_typed _ _ _
  case div => exact dividedChecked_typed ‹_› fun _ _ q _ => Ty.int_has q
  case rem => exact dividedChecked_typed ‹_› fun _ _ _ r => Ty.int_has r
  case divRem => exact divided_typed ‹_› fun _ _ q r => Ty.has_pair (Ty.int_has q) (Ty.int_has r)
  case overflowing => exact Ty.has_pair (Ty.int_has (IntTy.has_wrap _ _)) (Ty.has_bool _)
  case wrapping => exact Ty.int_has (IntTy.has_wrap _ _)
  case wideMul t w d a ha b hb =>
    unfold Prim.row
    simp only [d]; exact Ty.int_has (IntTy.has_double d ha hb)
  case bit => exact Ty.int_has (IntTy.has_bit ‹_› _ ‹_› ‹_›)
  case cmp | eq | not | boolOp => exact Ty.has_bool _
  case feltAr | feltNeg | toFelt | boolToFelt => rfl
  case feltDiv a b no =>
    have nz : b ≠ 0 := by simpa [Val.zero] using no
    have ⟨q, e⟩ := quotient_value a nz
    show (quotient a b).Typed .felt
    rw [e]; rfl
  case into fits _ _ => exact Ty.int_has (IntTy.has_of_fits fits.2 ‹_›)
  case tryInto => exact Val.option_ite_typed Ty.int_has
  case ofFelt =>
    refine Val.option_map_typed fun v e => Ty.int_has ?_
    unfold IntTy.ofFelt at e
    split at e
    · next r => cases e; exact r
    · split at e
      · next r => cases e; exact r
      · cases e
  case toNonZero x =>
    refine Val.option_typed fun v e => ?_
    split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e
    next r => subst e; exact Ty.has_nonzero.mpr ⟨x, by simpa using r⟩
  case ofNonZero => assumption
  case expect x _ =>
    rcases Ty.has_option_iff.mp x with rfl | ⟨w, rfl, hw⟩
    · trivial
    · exact hw
  case unwrapOr x y =>
    rcases Ty.has_option_iff.mp x with rfl | ⟨w, rfl, hw⟩
    · exact y
    · exact hw
  case assert b _ => cases b <;> trivial
  case variant => exact Ty.hasAt_iff.mpr ⟨_, ‹_›, ‹_›⟩
  case proj t e v x =>
    cases v <;> simp only [Ty.has, Bool.false_eq_true] at x
    case tup ws =>
      obtain ⟨v, g, hv⟩ := Ty.hasAll_get x e
      unfold Prim.row
      simp only [g]; exact hv
  case desnap => assumption
  case append x _ hw =>
    unfold Prim.row
    simp only [Reply.Typed, Ty.has, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, List.all_eq_true]
    exact ⟨hw, x⟩
  case panic ws hw =>
    obtain ⟨d, e⟩ := feltList_total hw
    unfold Prim.row
    simp only [e]; trivial

/-- On operands of the signature the operation is its row. -/
theorem Prim.eval_row {p : Prim} {ts : List Ty} {out : Ty} {vs : List Val}
    (s : p.sig = some (ts, out)) (h : Ty.hasAll ts vs = true) : p.eval vs = p.row vs := by
  simp only [Prim.eval, s, h, ite_true]

/-- An operation on operands of its signature is not stuck, and its value has the result type. -/
theorem Prim.sound (p : Prim) {ts : List Ty} {out : Ty} (s : p.sig = some (ts, out))
    {vs : List Val} (h : Ty.hasAll ts vs = true) : (p.eval vs).Typed out :=
  Prim.eval_row s h ▸ p.row_typed s h

/-- Operands outside the signature give no result at all. -/
theorem Prim.eval_stuck_iff (p : Prim) (vs : List Val) :
    p.eval vs = .stuck ↔ ∀ ts out, p.sig = some (ts, out) → Ty.hasAll ts vs = false := by
  constructor
  · intro e ts out s
    cases h : Ty.hasAll ts vs with
    | false => rfl
    | true => have := p.sound s h; rw [e] at this; exact this.elim
  · intro h
    unfold Prim.eval
    split
    · next ts out s => simp [h ts out s]
    · rfl

end HairyCairoSpec.Cairo
