import HairyCairoSpec.Math.Field

/-! # Two complete field programs, specified using integers and canonical residues

The input language is the two exact files. The release-specific annotation
does not change evaluation. Inputs are canonical natural numbers. The
arithmetic uses the mathematical field and the declared integer widths
without consulting the Sierra types or the machine program.
-/

namespace HairyCairoSpec.Source.PlainField

open Math.Field

-- As in GuaranteeSource the declarations below are Cairo source text.
private def declaration (modern : Bool) :=
  (if modern then "#[allow(extern_outside_corelib)]\n" else "") ++ "ex" ++ "tern fn "

/-- The two-argument source entry with revoked AP tracking. -/
def preserveText (modern : Bool) : ByteArray :=
  (declaration modern ++ r#"revoke_ap_tracking() nopanic;

#[inline(never)]
fn preserve(x: felt252, y: felt252) -> felt252 {
    let s = x * y;
    revoke_ap_tracking();
    s + x
}

fn main() -> felt252 {
    preserve(14, 6)
}
"#).toUTF8

/-- All declared integer widths and the one-argument field expression. -/
def constantsText (modern : Bool) : ByteArray :=
  let widths := ["u8","u16","u32","u64","u128","i8","i16","i32","i64","i128"]
  let literals := widths.map fun ty =>
    declaration modern ++ ty ++ "_const<const value: " ++ ty ++ ">() -> " ++ ty ++ " nopanic;\n"
  let arithmetic := ["add","sub","mul","div"].map fun op =>
    declaration modern ++ "felt252_" ++ op ++ "_const<const c: felt252>(a: felt252) -> felt252 nopanic;\n"
  (r#"// Integer constants through the `<type>_const` libfuncs (declared here: corelib reaches them only
// through `const_as_immediate`), and the felt252 operations with a constant operand.
"# ++ String.join literals ++ String.join arithmetic ++ r#"
#[inline(never)]
fn unsigned_sum() -> felt252 {
    let a: felt252 = u8_const::<255>().into();
    let b: felt252 = u16_const::<65535>().into();
    let c: felt252 = u32_const::<4000000000>().into();
    let d: felt252 = u64_const::<18000000000000000000>().into();
    let e: felt252 = u128_const::<340282366920938463463374607431768211455>().into();
    a + b + c + d + e
}

#[inline(never)]
fn signed_sum() -> felt252 {
    let a: felt252 = i8_const::<-128>().into();
    let b: felt252 = i16_const::<32767>().into();
    let c: felt252 = i32_const::<-2147483648>().into();
    let d: felt252 = i64_const::<-5>().into();
    let e: felt252 = i128_const::<-170141183460469231731687303715884105728>().into();
    a + b + c + d + e
}

#[inline(never)]
fn with_consts(x: felt252) -> felt252 {
    let a = felt252_add_const::<7>(x);
    let b = felt252_sub_const::<-3>(a);
    let c = felt252_mul_const::<1000003>(b);
    let d = felt252_div_const::<5>(c);
    let e = felt252_sub_const::<0>(d);
    felt252_add_const::<0>(felt252_mul_const::<-1>(e))
}

fn main() -> (felt252, felt252, felt252) {
    (unsigned_sum(), signed_sum(), with_consts(12345))
}
"#).toUTF8

/-- Revoking stack tracking has no effect on the retained value. -/
def preserve (x y : Nat) : Option Nat :=
  if x < modulus ∧ y < modulus then
    let saved := residue .mul x y
    some (residue .add saved x)
  else none

/-- The only call made by the closed preserve client. -/
def operands : Nat × Nat := (14,6)

/-- Inclusive minimum, exclusive maximum as in a width checked conversion. -/
def fits (signed : Bool) (bits : Nat) (v : Int) : Prop :=
  if signed then -(2^(bits-1)) ≤ v ∧ v < 2^(bits-1) else 0 ≤ v ∧ v < 2^bits

instance (s : Bool) (n : Nat) (i : Int) : Decidable (fits s n i) := by
  unfold fits
  split <;> infer_instance

/-- Source order and widths are significant, including the signed minimum. -/
def unsigned : List (Nat × Int) :=
  [(8,255),(16,65535),(32,4000000000),(64,18000000000000000000),
   (128,340282366920938463463374607431768211455)]

/-- Values converted to field elements before addition. -/
def signed : List (Nat × Int) :=
  [(8,-128),(16,32767),(32,-2147483648),(64,-5),(128,-170141183460469231731687303715884105728)]

/-- Reject any out-of-width literal before doing field arithmetic. -/
def total (negative : Bool) (xs : List (Nat × Int)) : Option Nat := do
  let values ← xs.mapM fun (bits,i) =>
    if fits negative bits i then some (Math.Field.literal i) else none
  return values.foldl (residue .add) 0

/-- Numerator after the three operations before division. -/
def numerator (x : Nat) : Nat :=
  let a := residue .add x (Math.Field.literal 7)
  let b := residue .sub a (Math.Field.literal (-3))
  residue .mul b (Math.Field.literal 1000003)

/-- The external division must solve the field equation, even for zero. -/
def withConstants (x : Nat) : Option Nat :=
  if x < modulus then
    (divide (numerator x) (Math.Field.literal 5)).map fun d =>
      let e := residue .sub d (Math.Field.literal 0)
      residue .add (residue .mul e (Math.Field.literal (-1))) (Math.Field.literal 0)
  else none

/-- Input to the third call in the constants client. -/
def argument := 12345

/-- Closed clients retain all results in source order. -/
def preserveMain : Option Nat := preserve operands.1 operands.2
/-- Return all three calls without dropping or reordering them. -/
def constantsMain : Option (List Nat) :=
  (total false unsigned).bind fun u => (total true signed).bind fun i =>
    (withConstants argument).map fun x => [u,i,x]

end HairyCairoSpec.Source.PlainField
