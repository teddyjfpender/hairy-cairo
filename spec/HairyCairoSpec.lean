/-
HairyCairoSpec: the normative definitions of hairy-cairo.

Everything a certificate claims is stated in terms of these definitions. This package depends on
Lean core only; the checker (`checker/`) depends on it and on nothing else in the repository.
-/
import HairyCairoSpec.Sierra.Program
import HairyCairoSpec.Sierra.Types
import HairyCairoSpec.Sierra.TypeSize
import HairyCairoSpec.Core.Lower
import HairyCairoSpec.Core.Lir
import HairyCairoSpec.Source.Addition
import HairyCairoSpec.Source.Equality
import HairyCairoSpec.Source.FieldMix
import HairyCairoSpec.Source.FiniteSource
import HairyCairoSpec.Source.GuaranteeSource
import HairyCairoSpec.Source.Policy
import HairyCairoSpec.Refine.AutomaticOption
import HairyCairoSpec.Refine.AutomaticSigned
import HairyCairoSpec.Refine.MathField
import HairyCairoSpec.Host.Settlement
import HairyCairoSpec.Host.Supply
import HairyCairoSpec.Host.Pool
import HairyCairoSpec.Cost.Model
import HairyCairoSpec.Refine.Libfuncs.Gas
import HairyCairoSpec.Refine.Libfuncs.Bounded
import HairyCairoSpec.Refine.Libfuncs.Squash
import HairyCairoSpec.Refine.Squash.Arena
import HairyCairoSpec.Refine.Libfuncs.Stride
import HairyCairoSpec.Refine.Libfuncs.Blake
import HairyCairoSpec.Refine.Libfuncs.Packed
import HairyCairoSpec.Refine.Libfuncs.ModInverse
import HairyCairoSpec.Refine.Libfuncs.Failure
import HairyCairoSpec.Refine.Libfuncs.Evaluate
import HairyCairoSpec.Refine.Libfuncs.CompareAll
import HairyCairoSpec.Refine.Libfuncs.CurveRoot
import HairyCairoSpec.Refine.Libfuncs.Diagnostic
import HairyCairoSpec.Refine.Libfuncs.Cheatcode
import HairyCairoSpec.Refine.Libfuncs.FieldCast
import HairyCairoSpec.Refine.Libfuncs.Dictionary
import HairyCairoSpec.Refine.Libfuncs.QuadDiv
import HairyCairoSpec.Refine.Boxed.Settlement
import HairyCairoSpec.Refine.Libfuncs.DoubleRoot
import HairyCairoSpec.Refine.Libfuncs.ByteReverse
import HairyCairoSpec.Refine.Libfuncs.EnumV2
import HairyCairoSpec.Refine.Libfuncs.Storage
import HairyCairoSpec.Refine.Libfuncs.Double
import HairyCairoSpec.Refine.Libfuncs.Tuples
import HairyCairoSpec.Refine.Libfuncs.System
import HairyCairoSpec.Refine.Golden
import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Opt.Lift
import HairyCairoSpec.Opt.Rules
import HairyCairoSpec.Opt.Bounds
import HairyCairoSpec.Opt.Power
import HairyCairoSpec.Opt.Product
import HairyCairoSpec.Opt.Unroll
import HairyCairoSpec.Opt.ZeroRange
import HairyCairoSpec.Opt.SecondOrder
import HairyCairoSpec.Opt.WideFold
import HairyCairoSpec.Opt.Limbs
import HairyCairoSpec.Verify.FalconAccount
import HairyCairoSpec.Opt.MergeCost
import HairyCairoSpec.Opt.SquareCost
import HairyCairoSpec.Opt.PaidTail
import HairyCairoSpec.Opt.Compact
import HairyCairoSpec.Opt.Ledger
import HairyCairoSpec.Gas.Path
