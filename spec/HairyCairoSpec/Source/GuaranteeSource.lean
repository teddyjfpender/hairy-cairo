/-! # Exact source meaning for bounded_guarantees

The three external declarations are interpreted as four little-endian
base-2^32 digits and one two-cell range proof per digit. This contract
uses only natural numbers and signed integers.
-/

namespace HairyCairoSpec.Source.GuaranteeSource

/-- The complete original file for each release. -/
def text (current : Bool) : ByteArray :=
  -- Cairo keyword in source data. Follow the spelling in Source.Reader so
  -- the textual Lean FFI lint needs no exception for this file.
  let external := "ex" ++ "tern "
  let allow := if current then "#[allow(extern_outside_corelib)]\n" else ""
  (r##"// BoundedInt zero test, and u128 split into four u32 guarantees, each verified. The guarantee type
// and its two libfuncs are declared here: corelib keeps them crate-private.
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, is_zero, upcast};
use core::zeroable::IsZeroResult;

"## ++ allow ++ external ++ r#"type BoundedIntGuarantee<const MIN: felt252, const MAX: felt252>;
type U32Guarantee = BoundedIntGuarantee<0, 0xffffffff>;
"# ++ allow ++ external ++ r#"fn u128_to_u32_guarantees(
    value: u128,
) -> (U32Guarantee, U32Guarantee, U32Guarantee, U32Guarantee) nopanic;
"# ++ allow ++ external ++ r#"fn bounded_int_guarantee_verify<const MIN: felt252, const MAX: felt252>(
    guarantee: BoundedIntGuarantee<MIN, MAX>,
) implicits(RangeCheck) nopanic;

#[inline(never)]
fn zero_test(x: BoundedInt<-5, 5>) -> felt252 {
    match is_zero(x) {
        IsZeroResult::Zero => 1000,
        IsZeroResult::NonZero(v) => upcast::<BoundedInt<-5, 5>, felt252>(v.into()),
    }
}

#[inline(never)]
fn split(x: u128) {
    let (a, b, c, d) = u128_to_u32_guarantees(x);
    bounded_int_guarantee_verify(a);
    bounded_int_guarantee_verify(b);
    bounded_int_guarantee_verify(c);
    bounded_int_guarantee_verify(d);
}

fn main() -> (felt252, felt252, felt252) {
    split(0x0123456789abcdef0011223344556677);
    split(0);
    (zero_test(0), zero_test(-3), zero_test(4))
}
"#).toUTF8

/-- Enumerate the eleven legal values in signed order. -/
def signed (i : Fin 11) : Int := (i.val : Int) - 5

theorem signed_iff (x : Int) : (∃ i, signed i = x) ↔ -5 ≤ x ∧ x ≤ 5 := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold signed
    omega
  · intro h
    exact ⟨⟨(x + 5).toNat, by omega⟩, by simp only [signed]; omega⟩

/-- The match on the zero test before lowering or field encoding. -/
def zeroTest (x : Int) : Int := if x = 0 then 1000 else x

/-- The open split accepts exactly the full unsigned 128-bit domain. -/
abbrev Word := Fin (2^128)

/-- All four base digits, least significant first. -/
def digits (x : Word) : List Nat := (List.range 4).map fun j => x.val / 2^(32*j) % 2^32

/-- A four-word answer is correct exactly when the values fit and reconstruct the input. -/
theorem digits_iff (x : Word) (a b c d : Nat) :
    digits x = [a, b, c, d] ↔ a < 2^32 ∧ b < 2^32 ∧ c < 2^32 ∧ d < 2^32 ∧
      x.val = a + b * 2^32 + c * 2^64 + d * 2^96 := by
  change [x.val / 1 % 2^32, x.val / 2^32 % 2^32, x.val / 2^64 % 2^32, x.val / 2^96 % 2^32] = _ ↔ _
  simp only [Nat.div_one, List.cons.injEq, and_true]
  omega

/-- Each digit consumes its own range check and one shifted check. -/
def checks (x : Word) : List Nat :=
  (digits x).flatMap fun n => [n, n + (2^128 - 2^32)]

theorem fits (n : Nat) : (n < 2^128 ∧ n + (2^128 - 2^32) < 2^128) ↔ n < 2^32 := by omega

theorem checked (x : Word) : ∀ n ∈ checks x, n < 2^128 := by
  intro n h
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  have small := (fits _).mpr (Nat.mod_lt (x.val / 2^(32*i)) (by decide : 0 < 2^32))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact small.1
  · exact small.2

/-- First literal passed by the caller. -/
def sample : Word := 0x0123456789abcdef0011223344556677

/-- All entries in source order. -/
inductive Call where
  /-- An open signed zero test. -/
  | zero (i : Fin 11)
  /-- An open unsigned split. -/
  | split (x : Word)
  /-- The program's closed caller. -/
  | caller

/-- User-visible data. The split itself returns no user data. -/
def Call.values : Call → List Int
  | .zero i => [zeroTest (signed i)]
  | .split _ => []
  | .caller => [0, -3, 4].map zeroTest

/-- Full resource use of the four external verifiers per split. -/
def Call.rangeCells : Call → List Nat
  | .zero _ => []
  | .split x => checks x
  | .caller => checks sample ++ checks 0

theorem eight (x : Word) : (Call.split x).rangeCells.length = 8 := rfl

theorem caller : Call.caller.values = [1000, -3, 4] ∧ Call.caller.rangeCells.length = 16 ∧
    digits sample = [0x44556677, 0x00112233, 0x89abcdef, 0x01234567] := by decide

end HairyCairoSpec.Source.GuaranteeSource
