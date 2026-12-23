import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Glue
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.Libfuncs.Divmod

/-! # Golden words

Each template, instantiated as upstream instantiated it in a corpus program, assembles to the
words upstream emitted. The expected words were copied from `conformance/corpus/<p>/
program.casm.json` (cairo-lang 2.22.0) at the statement named in each comment; `decide` checks
them, so a change to the assembler or a template that breaks byte compatibility fails the build.
The checker re-establishes this per program (OBL-GLUE-INSTANCE); these are regression tests.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- `u128_math`, statement 1 (pc 0): `u128_overflowing_add`. -/
theorem golden_u128Add :
    wordsOf (u128AddCode ⟨.fp, -5⟩ 0 ⟨.fp, -4⟩ ⟨.fp, -3⟩ 18) =
      [5200109446503366657, 722405534170316799, 7, 5198420613823234047,
       340282366920938463463374607431768211456, 4612389708016353279, 74168662805676031, 12,
       4612389708016353279] := by decide

/-- `u256_math`, statement 173 (pc 459): `u128_overflowing_sub`. -/
theorem golden_u128Sub :
    wordsOf (subCode ⟨.fp, -7⟩ 28 ⟨.ap, -1⟩ ⟨.fp, -5⟩ 17) =
      [5199546487960338431, 722405534170316799, 7, 5198420613823168512,
       340282366920938463463374607431768211456, 4612389828275306495, 74168662805676031, 11,
       4612389828275306495] := by decide

/-- `u32_math`, statement 0 (pc 0): `u32_overflowing_sub`. -/
theorem golden_u32Sub :
    wordsOf (subCode ⟨.fp, -5⟩ 0 ⟨.fp, -4⟩ ⟨.fp, -3⟩ 83) =
      [5199827971526983676, 722405534170316799, 7, 5198420613823168512,
       340282366920938463463374607431768211456, 4612389708016353279, 74168662805676031, 77,
       4612389708016353279] := by decide

/-- `array_ops`, pc 33: `u32_overflowing_add`. -/
theorem golden_u32Add :
    wordsOf (smallAddCode (2 ^ 32) ⟨.ap, -13⟩ 1 ⟨.ap, -8⟩ ⟨.ap, -1⟩ 22) =
      [722405534170316800, 8, 5201798300658270208, 5198420613823234047, 4294967296,
       4611826762357178367, 74168662805676031, 16, 5201798300658270209, 5198420613823234047,
       340282366920938463463374607427473244160, 4611826762357178366] := by decide

/-- `loop_sum`, pc 166: `u64_overflowing_add`. -/
theorem golden_u64Add :
    wordsOf (smallAddCode (2 ^ 64) ⟨.fp, -6⟩ 2 ⟨.fp, -4⟩ ⟨.ap, -3⟩ 31) =
      [722405534170316800, 8, 5202361242022084608, 5198420613823234047, 18446744073709551616,
       4612389716606222335, 74168662805676031, 25, 5202361242022084609, 5198420613823234047,
       340282366920938463444927863358058659840, 4612389716606222334] := by decide

/-- `array_ops`, pc 195: `u32_eq` against an immediate. -/
theorem golden_u32Eq :
    wordsOf (eqCode ⟨.fp, -3⟩ (.imm 32) 72) =
      [5198702088799944701, 32, 145944781866893311, 4, 74168662805676031, 68] := by decide

/-- `call rel 3` and `ret` (`checker/test/fixtures/u128_add_call`, pcs 3 and 5). -/
theorem golden_callRet :
    wordsOf [callInstr 3, retInstr] = [1226245742482522112, 3, 2345108766317314046] := by decide

/-- `panic_path`, statement 40 (pc 55): `array_new<felt252>`. -/
theorem golden_arrayNew : wordsOf [arrayNewInstr] = [290341444919459839, 1] := by decide

/-- `panic_path`, pc 22: `u32_safe_divmod` with `range_check = [fp - 5]`, `a = [fp - 4]`,
`b = [fp - 3]`. -/
theorem golden_divmod :
    wordsOf (divmodCode ⟨.fp, -5⟩ 0 ⟨.fp, -4⟩ ⟨.fp, -3⟩) =
      [5188850460319776772, 5198420613823430655, 1, 5202079775635505149, 5188850464614744062,
       5188850468909711359, 4634907697563402237, 4625619027626917884] := by decide

end HairyCairoSpec.Refine
