import HairyCairoSpec.Math.Address
import HairyCairoSpec.Math.Field

/-! # Four exact-source entry points for checked Starknet addresses

The two open functions have distinct nominal targets and defaults.
All quantities below are ordinary natural numbers. A successful
projection preserves the input. The caller performs five tests and
adds the constant sum in the mathematical field.
-/

namespace HairyCairoSpec.Source.Addresses

open HairyCairoSpec.Math.Address HairyCairoSpec.Math.Field

/-- Entire source bytes in both releases. -/
def text : ByteArray := r#"// ContractAddress and ClassHash: constants, checked conversions from felt252 and back.
#[feature("deprecated-starknet-consts")]
use starknet::class_hash::class_hash_const;
#[feature("deprecated-starknet-consts")]
use starknet::contract_address::contract_address_const;
use starknet::{ClassHash, ContractAddress};

#[inline(never)]
fn to_address(raw: felt252) -> felt252 {
    let a: Option<ContractAddress> = raw.try_into();
    match a {
        Option::Some(a) => a.into(),
        Option::None => 1,
    }
}

#[inline(never)]
fn to_class_hash(raw: felt252) -> felt252 {
    let h: Option<ClassHash> = raw.try_into();
    match h {
        Option::Some(h) => h.into(),
        Option::None => 2,
    }
}

#[inline(never)]
fn consts() -> felt252 {
    let a: felt252 = contract_address_const::<0xabc>().into();
    let h: felt252 = class_hash_const::<0xdef>().into();
    a + h
}

fn main() -> felt252 {
    to_address(0x123) + to_address(-1) + to_address(0x800000000000000000000000000000000000000000000000000000000000000)
        + to_class_hash(0x456) + to_class_hash(-5) + consts()
}
"#.toUTF8

/-- All canonical field representatives, including negatives after reduction. -/
abbrev Raw := Fin modulus

/-- The two nominal source types, which have the same numerical domain. -/
inductive Kind where
  /-- ContractAddress. -/
  | address
  /-- ClassHash. -/
  | hash
  deriving Repr, DecidableEq

/-- Independent default selected by the corresponding source match. -/
def Kind.fallback : Kind → Nat
  | .address => 1
  | .hash => 2

/-- The source option can succeed on exactly the unsigned 251-bit interval. -/
def Resolves (k : Kind) (x : Raw) (y : Nat) : Prop :=
  (x.val < limit ∧ y = x.val) ∨ (limit ≤ x.val ∧ y = k.fallback)

/-- Match the source option, projecting any accepted value unchanged. -/
def convert (k : Kind) (x : Raw) : Nat := (embed x.val).getD k.fallback

theorem resolves_iff (k : Kind) (x : Raw) (y : Nat) :
    Resolves k x y ↔ y = convert k x := by
  by_cases h : x.val < limit
  · simp [Resolves,convert,embed,h,Nat.not_le.mpr h]
  · simp [Resolves,convert,embed,h,Nat.le_of_not_lt h]

theorem convert_lt (k : Kind) (x : Raw) : convert k x < modulus := by
  unfold convert embed
  split
  · exact x.isLt
  · cases k <;> decide

/-- Interpret signed source expressions modulo the field order. -/
def raw (n : Int) : Raw := ⟨literal n,literal_lt n⟩

/-- The ordered calls and signed literal arguments in the caller. -/
def samples : List (Kind × Raw) :=
  [(.address,raw 0x123),(.address,raw (-1)),(.address,raw limit),
   (.hash,raw 0x456),(.hash,raw (-5))]

/-- Both nominal literal constructors are checked before their projection. -/
def Constants (y : Nat) : Prop :=
  ∃ a b, embed 0xabc = some a ∧ embed 0xdef = some b ∧ residue .add a b = y

/-- The result of the literal helper. -/
def constants := residue .add 0xabc 0xdef

theorem constants_iff (y : Nat) : Constants y ↔ y = constants := by
  simp only [Constants,show embed 0xabc = some 0xabc by decide,
    show embed 0xdef = some 0xdef by decide,Option.some.injEq,constants]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩; exact h.symm
  · rintro rfl; exact ⟨_,_,rfl,rfl,rfl⟩

/-- The exact entry selected by a source invocation. -/
inductive Input where
  /-- An arbitrary operand to one of the two open entries. -/
  | cast (k : Kind) (x : Raw)
  /-- The literal helper with no inputs and no implicit builtin. -/
  | consts
  /-- The full closed program. -/
  | caller
  deriving Repr, DecidableEq

/-- The ordered list of conversions that consume the range-check segment. -/
def Input.tests : Input → List (Kind × Raw)
  | .cast k x => [(k,x)]
  | .consts => []
  | .caller => samples

/-- The source addition order through the final constant helper. -/
def sum (a b c d e f : Nat) :=
  residue .add (residue .add (residue .add (residue .add (residue .add a b) c) d) e) f

/-- Independent relation for every source result, including all six calls. -/
def Returns : Input → Nat → Prop
  | .cast k x,y => Resolves k x y
  | .consts,y => Constants y
  | .caller,y => ∃ a b c d e f, Resolves .address (raw 0x123) a ∧
    Resolves .address (raw (-1)) b ∧ Resolves .address (raw limit) c ∧
    Resolves .hash (raw 0x456) d ∧ Resolves .hash (raw (-5)) e ∧
    Constants f ∧ sum a b c d e f = y

/-- The canonical observation derived from the source semantics. -/
def Input.value : Input → Nat
  | .cast k x => convert k x
  | .consts => constants
  | .caller => sum (convert .address (raw 0x123)) (convert .address (raw (-1)))
    (convert .address (raw limit)) (convert .hash (raw 0x456)) (convert .hash (raw (-5))) constants

theorem returns_iff (i : Input) (y : Nat) : Returns i y ↔ y = i.value := by
  cases i with
  | cast k x => exact resolves_iff k x y
  | consts => exact constants_iff y
  | caller =>
    simp only [Returns,resolves_iff,constants_iff,Input.value]
    constructor
    · rintro ⟨a,b,c,d,e,f,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
      exact h.symm
    · rintro rfl
      exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem value_lt (i : Input) : i.value < modulus := by
  cases i with
  | cast k x => exact convert_lt k x
  | consts => exact bounded .add _ _
  | caller => exact bounded .add _ _

end HairyCairoSpec.Source.Addresses
