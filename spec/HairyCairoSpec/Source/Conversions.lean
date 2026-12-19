import HairyCairoSpec.Math.Narrowing

/-! # Unsigned try_into and the exact conversions source

The contract uses an interval membership relation with ordinary options.
The separate range-check equation fixes one bounded integer per attempt,
including a failed attempt. No code, hints or compiler outputs are inputs.
-/

namespace HairyCairoSpec.Source.Conversions

open HairyCairoSpec.Math.Narrowing

/-- Byte-exact source in both releases. -/
def text : ByteArray := r#"// Conversions between integer types and felt252: into, try_into and failed narrowing.
#[inline(never)]
fn narrow(x: u128) -> (Option<u8>, Option<u32>, Option<u64>, felt252) {
    (x.try_into(), x.try_into(), x.try_into(), x.into())
}

fn main() -> felt252 {
    let (a, b, c, d) = narrow(0xfedcba98);
    let a: felt252 = a.unwrap_or(1).into();
    let b: felt252 = b.unwrap_or(2).into();
    let c: felt252 = c.unwrap_or(3).into();
    a + b + c + d
}
"#.toUTF8

/-- The complete open domain of narrow. -/
abbrev Word := Fin (2^128)

/-- Source meaning of conversion to an unsigned type of cardinality n. -/
def Converts (n x : Nat) : Option Nat → Prop
  | none => n ≤ x
  | some y => x = y ∧ y < n

/-- A successful conversion preserves the operand exactly. -/
def attempt (n x : Nat) := if x < n then some x else none

theorem converts_iff (n x : Nat) (y : Option Nat) :
    Converts n x y ↔ y = attempt n x := by
  by_cases h : x < n <;> cases y <;> simp [Converts,attempt,h] <;> omega

/-- Both implicit and explicit source outcomes are determined by x. -/
structure Tuple where
  /-- Conversion to u8. -/
  byte : Option Nat
  /-- Conversion to u32. -/
  small : Option Nat
  /-- Conversion to u64. -/
  wide : Option Nat
  /-- The exact natural projected to felt252. -/
  field : Nat
  deriving DecidableEq

/-- Membership and value preservation, with no dependency on the result encoding. -/
def Narrow (x : Word) (v : Tuple) : Prop :=
  Converts (2^8) x.val v.byte ∧ Converts (2^32) x.val v.small ∧
    Converts (2^64) x.val v.wide ∧ v.field = x.val

/-- Independent source evaluation. -/
def narrow (x : Word) : Tuple :=
  ⟨attempt (2^8) x.val,attempt (2^32) x.val,attempt (2^64) x.val,x.val⟩

theorem narrow_iff (x : Word) (v : Tuple) : Narrow x v ↔ v = narrow x := by
  cases v
  simp only [Narrow,converts_iff,narrow,Tuple.mk.injEq]

/-- Main unwraps the three option values with distinct defaults. -/
def Tuple.sum (t : Tuple) : Nat :=
  t.byte.getD 1 + t.small.getD 2 + t.wide.getD 3 + t.field

/-- No field reduction occurs, for any possible input to the child. -/
theorem sum_small (x : Word) : (narrow x).sum < 2^130 := by
  simp only [Tuple.sum,narrow,attempt]
  repeat' split
  all_goals simp only [Option.getD_some,Option.getD_none]; omega

/-- Each successful option has a zero tag. None has a one tag and zero padding. -/
def encode : Option Nat → List Nat
  | some x => [0,x]
  | none => [1,0]

theorem encode_injective {a b : Option Nat} (eq : encode a = encode b) : a = b := by
  cases a <;> cases b <;> simp_all [encode]

/-- The three encoded options and the original integer. -/
def Tuple.cells (t : Tuple) : List Nat :=
  encode t.byte ++ encode t.small ++ encode t.wide ++ [t.field]

theorem width (t : Tuple) : t.cells.length = 7 := by
  have width (x : Option Nat) : (encode x).length = 2 := by cases x <;> rfl
  simp [Tuple.cells,width]

/-- The caller supplies this argument to the only direct call. -/
def sample : Word := 0xfedcba98

/-- No source entry or successful narrowing alternative is omitted. -/
inductive Input where
  /-- The open helper. -/
  | helper (x : Word)
  /-- The closed caller. -/
  | caller
  deriving DecidableEq

/-- The child operand, also used to compute the caller's builtin cells. -/
def Input.operand : Input → Word
  | .helper x => x
  | .caller => sample

/-- Normalized stack payload, excluding the implicit pointer. -/
def Input.values : Input → List Nat
  | .helper x => (narrow x).cells
  | .caller => [(narrow sample).sum]

/-- Both the caller and standalone helper consume exactly these three cells. -/
def Input.checks (i : Input) : List Nat :=
  [word (2^8) i.operand.val,word (2^32) i.operand.val,word (2^64) i.operand.val]

theorem range (i : Input) : ∀ n ∈ i.checks, n < 2^128 := by
  intro n h
  simp only [Input.checks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> exact fits (by decide) i.operand.isLt

/-- A relational meaning for the observable payload in either entry. -/
def Returns (i : Input) (xs : List Nat) : Prop :=
  ∃ t, Narrow i.operand t ∧ xs = match i with
    | .helper _ => t.cells
    | .caller => [t.sum]

theorem returns_iff (i : Input) (xs : List Nat) : Returns i xs ↔ xs = i.values := by
  cases i <;> simp only [Returns,narrow_iff,exists_eq_left,Input.operand,Input.values]

end HairyCairoSpec.Source.Conversions
