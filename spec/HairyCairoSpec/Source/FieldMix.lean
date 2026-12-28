import HairyCairoSpec.Math.Field

/-!
# The source model of `felt_arith`

The bytes of the file and the meaning of its two entries. Inputs are canonical residues.
-/

namespace HairyCairoSpec.Source.FieldMix

open Math.Field

/-- Entire admitted file, including comments and the final newline. -/
def text : ByteArray := r#"// felt252 arithmetic: add, sub, mul and field division by a non-zero element.
// `#[inline(never)]` keeps the arithmetic out of reach of constant folding.
#[inline(never)]
fn mix(a: felt252, b: felt252) -> felt252 {
    let c = a * b + a - b;
    let d = felt252_div(c, 7_felt252.try_into().unwrap());
    d * 7 - c + d
}

fn main() -> felt252 {
    mix(1234567, 89)
}
"#.toUTF8

/-- Interpret every source operation in order, including the final cancellation. -/
def eval (a b : Nat) : Option Nat :=
  if a < modulus ∧ b < modulus then
    let c := residue .sub (residue .add (residue .mul a b) a) b
    (divide c 7).map fun d => residue .add (residue .sub (residue .mul d 7) c) d
  else none

/-- Arguments fixed by the closed caller. -/
def arguments : Nat × Nat := (1234567, 89)

/-- The closed call has no external inputs. -/
def main := eval arguments.1 arguments.2

end HairyCairoSpec.Source.FieldMix
