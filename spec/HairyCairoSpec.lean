/-
HairyCairoSpec: the normative definitions of hairy-cairo.

Everything a certificate claims is stated in terms of these definitions. This package depends on
Lean core only; the checker (`checker/`) depends on it and on nothing else in the repository.
-/
import HairyCairoSpec.Felt
import HairyCairoSpec.Casm.Instruction
import HairyCairoSpec.Casm.Encoding
import HairyCairoSpec.Casm.Memory
import HairyCairoSpec.Casm.Step
import HairyCairoSpec.Sierra.Program
import HairyCairoSpec.Sierra.Types
import HairyCairoSpec.Sierra.Libfunc
import HairyCairoSpec.Core.Syntax
import HairyCairoSpec.Cost.Model
import HairyCairoSpec.Refine.SierraCasm
