/-
HairyCairoSpec: the normative definitions of hairy-cairo.

Everything a certificate claims is stated in terms of these definitions. This package depends on
Lean core only; the checker (`checker/`) depends on it and on nothing else in the repository.
-/
import HairyCairoSpec.Felt
import HairyCairoSpec.Casm.Instruction
import HairyCairoSpec.Casm.Encoding
import HairyCairoSpec.Casm.Ast
import HairyCairoSpec.Casm.Memory
import HairyCairoSpec.Casm.Step
import HairyCairoSpec.Casm.Semantics
import HairyCairoSpec.Casm.Run
import HairyCairoSpec.Sierra.Program
import HairyCairoSpec.Sierra.Types
import HairyCairoSpec.Sierra.TypeSize
import HairyCairoSpec.Sierra.Libfunc
import HairyCairoSpec.Sierra.Libfuncs.Felt252
import HairyCairoSpec.Sierra.Libfuncs.Mem
import HairyCairoSpec.Sierra.Libfuncs.Uint
import HairyCairoSpec.Sierra.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Locals
import HairyCairoSpec.Sierra.Libfuncs.Gas
import HairyCairoSpec.Sierra.Libfuncs.Array
import HairyCairoSpec.Sierra.Libfuncs.Divmod
import HairyCairoSpec.Sierra.Libfuncs.Arith
import HairyCairoSpec.Sierra.Libfuncs.Bounded
import HairyCairoSpec.Sierra.Libfuncs.Box
import HairyCairoSpec.Core.Syntax
import HairyCairoSpec.Cost.Model
import HairyCairoSpec.Refine.Reference
import HairyCairoSpec.Refine.Implements
import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.Libfuncs.Mem
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Enum
import HairyCairoSpec.Refine.Libfuncs.Locals
import HairyCairoSpec.Refine.Libfuncs.Gas
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Bounded
import HairyCairoSpec.Refine.Libfuncs.Box
import HairyCairoSpec.Refine.Libfuncs.ArrayRead
import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Refine.Libfuncs.FromFelt
import HairyCairoSpec.Refine.Libfuncs.Divmod128
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.Libfuncs.Segments
import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Refine.Libfuncs.Signed
import HairyCairoSpec.Refine.Libfuncs.Slice
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.Glue
import HairyCairoSpec.Refine.Golden
import HairyCairoSpec.Refine.Env
import HairyCairoSpec.Refine.Soundness
import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Opt.Poly
import HairyCairoSpec.Opt.Loop
import HairyCairoSpec.Opt.Rules
import HairyCairoSpec.Opt.Power
import HairyCairoSpec.Gas.Cost
