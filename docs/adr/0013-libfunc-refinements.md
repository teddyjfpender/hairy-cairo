# 0013 Specialized libfunc refinements

- Status: Proposed
- Date: 2026-12-18

## Context

The checker derives an implementation from a Sierra declaration and compares its
instructions, branches, references and hints to the artifacts. Several generic IDs
share an implementation. Examples include equality at all ten integer widths,
the zero tests of single-cell types, and matching an enum or its snapshot.
Each proof has limits on the declarations and reference forms it covers.

## Decision

Share an implementation when the Sierra values have the same representation and
the observable relation is the same. Derive constants, layouts and ranges from
Sierra. For arithmetic with an immediate operand, specialize both the precondition
and the relation by appending the constant value. Prove that appending its CASM
reference gives this value in every memory. This reuses the binary refinement,
including the multiplication equation for division.

Keep the baseline v1 claim table fixed. Extend registry-mode claims consistently
in the two compilers and the oracle. Each generic ID marked certified in
libfunc.toml must have a named Lean refinement covering its claimed forms.
Record restrictions alongside the proof. A status for an ID says that the
checker supports a proved specialization. Coverage of a program depends on the
actual specializations it uses.

## Consequences

Signed values use their Cairo field encoding. The zero and equality tests
therefore apply without premises about signed arithmetic. The constant form of
get_unspent_gas preserves the counter and returns the sum with the verifier's
amount. Builtin-token charges require additional reasoning. Zero-sized coupon
creation and consumption have cell-level proofs. Gas pricing is a separate
obligation under ADR 0012.

Run make audit-axioms and tools/check_gas.py to check the trusted base,
producer agreement and scope on the corpus. The checker continues to require
the kernel proof for a complete certificate. Missing proofs keep a certificate
partial even when its instructions match upstream exactly.

## Control flow and memory

The instruction templates assemble equations relative to entry ap. The
lemmas in Paths, Choice and Test derive these equations from actual VM runs.
They account for the shifts at every instruction, the steps taken and both
branch targets. The array indexing and slicing relations prove mutually
exclusive bounds tests for the comparison hints.

For into_box the prover can pick an allocation address. The equations force
all cells at that address to equal the input tuple. The intoBox_unbox theorem
states that reading the same box in the write-once heap returns the input.
Freshness and non-nullness of the allocator are outside this theorem.

For bitwise, pedersen and hades_permutation, a builtin invocation exchanges
a record of adjacent input and output cells with the VM. The refinement
establishes the entire record and advances the pointer by its exact width.
The builtin_result theorem requires an explicit Builtin.Contract to identify
the returned cells with a mathematical function. The bitwise_result theorem
uses concrete AND, XOR and OR operations. The AIR implementations of the
builtin functions remain external, including Pedersen and Poseidon.

## Internal branches and arithmetic hints

A Sierra branch can have several CASM paths with the same destination and
different step counts. StepCount records either a fixed count or both counts
and the cell that selects between them. Compiled.Outcome still requires the
exact number of steps for each actual run. StepCount.eval_le_upper additionally
gives a memory-independent upper bound. The join requires the same ap change
on both paths. Existing straight-line counts are fixed and the certificate
representation is unchanged.

For u128_safe_divmod the extra range check bounds the quotient or divisor
on the selected path. Either constraint suffices to preclude modular wrap.
Thus the hinted quotient and remainder are unique even when the prover may
select either path. For unsigned square roots the two shifted range checks
bound the candidate and its residual, establishing the unique integer floor.

## Casts and limb decomposition

The linear split used by narrowing conversions can have several valid
witnesses. The relation for each branch constrains the observable output and
proves membership in either the accepted interval or its complement. On the
guarded failure path the last inequality follows from the impossibility of
executing unsafe_panic. The same guarded exit forces a nonzero high limb for
the two-limb result of u128s_from_felt252. Its internal test admits PRIME - 1
only with a zero low limb. Neither a division hint nor a comparison hint is
assumed to be correct.

## Deferred checks

The CASM for u128_guarantee_mul reserves two cells filled by a WideMul128
hint. Its local refinement binds those same cells, in the same order,
to the high and low results and to the guarantee token with both original
operands. By itself it cannot prove their values.

The verifier u128_mul_guarantee_verify splits one operand at bit 64,
multiplies each limb, and constrains a second split and carry. Nine range
checks suffice to lift all equations to the naturals. The proof assumes
bounds on the original operands and derives both output bounds and their
exact product. No output bound is assumed.

The three producers claim the multiplication only if the next statement
verifies the very token the multiplication just produced. The checker
independently enforces this pairing and requires the consumer to be claimed
as well. The kernel repeats the pairing check from Sierra on complete
certificates. In Deferred.lean, strengthen_mul uses the actual continuation
to prove the exact arithmetic result. The verifier precondition holds for
all candidate limbs, so an invalid guess cannot escape verification by
making the consumer ill-typed. The strengthening theorem preserves both
returning and ill-typed executions through arbitrary calls. The local
check_sound_local theorem still applies. The final check_sound theorem
uses strictMeaning, including the exact 256-bit product.

A regression swaps the verification and the next conversion in u128_math.
All three producers leave the multiplication unclaimed in this valid
program. Claiming it despite the delayed verification is rejected.

## Secondary jumps

An implementation with several distinct targets may read a jump offset
from the CASM artifact. The offset affects layout only. It cannot select
the meaning of the statement. Reassembling the same instruction is
insufficient to validate this offset. Glue checks every exit against its
Sierra destination, even for partial certificates. The whole-program
kernel independently checks the same obligation on complete certificates.
Changing either jump-table entry in boxes_spans is a regression test.

## Addresses recovered through real calls

The saved frame pointer gives local_into_box the address of consecutive
local cells. The proof accepts negative offsets only when the original
references evaluate successfully. It proves that unboxing the result
recovers the original tuple. This operation makes no allocation.

For const_as_box, the compiler computes an address from the saved return
pc. The helper RET occupies the first word of its constant segment. The
kernel checks the RET, position outside the code, full sequence of words
and bounds independently for each invocation. Glue additionally checks
the entire declared segment layout, including repeated types, selector
padding and unused declarations. No unexplained trailing words are
accepted in complete mode.

Earlier complete certificates had no words after code_size. They remain
valid with an empty segment layout. The bytecode limit for a runtime
helper includes all static segments, even when a program uses both forms.
The runtime helper is described in [ADR 0021](0021-priced-gas.md).

## Boxed dispatch, storage addresses and two-limb zero

The boxed enum proof reads the selector from the loaded box. It proves
the exact payload address for a direct pointer. Single-variant dispatch
uses no instructions. The short form uses a conditional jump. The long
form jumps through the reversed table after the selector load. Every
entry must reach its designated Sierra branch.

The storage base conversion is a reduction modulo 2^251 - 256. Its two
paths establish complementary intervals by linear splits. One endpoint
is excluded by a guard and a contradictory assertion. No hint is trusted
to choose the correct path. The step counts are nine and ten respectively.

The u256 zero test has two conditional jumps to the nonzero exit. The
proof checks equality of the destinations after relative displacement,
the exact returned pair and the shorter path when the low limb is nonzero.

## Byte reversal with a Bitwise segment

The proof for u128_byte_reverse checks four consecutive Bitwise records
at their actual addresses. It reads only the AND lane. It proves the
running word and the four shifted masks, the two unused output
lanes per record and the final deferred multiplication.
The external_air scope means those records need the Bitwise AIR relation
to interpret their answers as the corresponding bitwise operations.

Under that condition, byteReverse_result proves an output below 2^128
and the destination of each bit. Input byte j becomes output byte 15-j,
with its bit order preserved. An arithmetic proof relates each unaligned
stage to a fixed-width swap. The kernel evaluates the 128 index mappings
independently of the data. The final inverse cancels all 120 shift bits.

## Checking the field modulus

Some multi-limb arithmetic verifies a Boolean witness through the single
field equality x² = x. This enforces a bit only when the residue ring has
no nontrivial idempotents. Refine/Field.lean proves primality for the
actual Cairo modulus and derives the required Booleanity theorem.

The witness is an integer whose 2^127-th power has residue −1. Lean
checks this claim by 127 modular squarings. Every nontrivial divisor d of
the odd modulus inherits this residue. An order argument proves that the
first 2^128 powers are distinct modulo d, so d is at least 2^128. Two
such factors would exceed the modulus. The proof uses only Lean core
and the existing felt representation. No primality hypothesis enters the
checker. The separate inverse validation in ADR 0011 remains unchanged.

## Double-limb square root

For u256_sqrt we assume the two input cells hold u128 numbers and use
the seven actual range checks. A hinted root digit can be larger than
2^64. The bound on the sum of both digits still makes each of the three
partial products exact in the field. Biasing the signed carry by 2^127
gives equalities on bounded naturals. Idempotence forces the remainder's
high cell to be zero or one. Combining the products proves that the
input is the square plus this nonnegative remainder. Both arms of the
final conditional bound the remainder by twice the root, irrespective
of the hint's branch flag. This implies the strict upper inequality and
the unique floor root, including the maximum u256 input.

## Nested conditional paths

Some multi-limb operations jump from several nested arms to the same
continuation. Refine/Flow.lean composes assertions, fixed allocation,
forward jumps and conditional arms. Each fragment carries a proof about
an arbitrary surrounding VM execution. The builder checks alignment of
the allocation pointer and the exit address at every join. Two extra
constructors of StepCount express consecutive blocks and nested tests,
retaining exact executed lengths and a proved upper bound.

## Sequences of guarantees

Chain.lean generalizes the multiplication argument to ordered sequences
of verifiers. The kernel derives a plan directly from the Sierra source
and confirms that consuming arguments and binding results cannot shadow
a remaining token. An intermediate consumer cannot excuse a bad hint by
becoming ill-typed because its precondition follows from the original
producer. In particular, the verifier precondition allows an arbitrary
range-check argument. Its successful result still requires the exact
pointer shape and advance, derived from the actual code.

The four words of u128_to_u32_guarantees illustrate the distinction.
The three divisions by 2^32 give field equations. Once all four tokens
are verified in order, the u32 bounds turn the equations into the unique
natural decomposition of the input. The separate [BLAKE transfer
proof](0034-returned-word-guarantees.md) permits a returned box when
the complete kernel checks every receiving call. The partial checker
rejects exported claims and requires all immediate verifiers.

## Two-limb division

The six range checks of u256_safe_divmod bound both quotient limbs, both
remainder limbs, one difference and the smaller factor of a cross term.
Selecting a comparison arm by hint cannot evade either bound. The VM
itself forces the other cross term to vanish. The single carry between
limbs is a bit by the Cairo primality proof.

One multiplication remains in a linear guarantee. Either its verifier
runs immediately or one unused quotient or remainder is dropped first.
The kernel checks the source variable identities, and a partial claim
also requires the intervening drop and the verifier to be claimed.
Together these obligations prove natural quotient and remainder, with
canonical u128 limbs, for every 256-bit input and nonzero divisor.

## Four-limb division

For u512_safe_divmod_by_u256 the same comparison and cross-product
proofs apply at different allocation offsets. The 74-word implementation
adds two middle columns, each a sum of four partial limbs and an incoming
carry. A pair of range checks forces each outgoing carry below four.
All five low products are deferred. The order of their Sierra tokens
differs from the order of the hints. The source check requires all five
tokens to be verified in result order or its reverse, without overwriting a
pending token. The strong relation proves the exact 512-bit quotient,
256-bit remainder and all five products.

The native frontend can discharge the same guarantees in forward
result order. Both directions preserve the set of checked tokens and
the exact token reference at each consumer. The two branches of modular
inversion choose their directions independently. Regressions verify both
directions and remove each consumer in turn. A partial transposition
among five or eight products fits neither plan. All three producers
leave that operation unclaimed and the checker rejects a forged claim.
Other controls alter the individual carry and branch constraints.

## Executable field quotients

For a nonzero felt252 denominator, multiplying the nonzero field
elements by it gives a permutation. This follows from the cancellation
law proved at the Cairo prime. Taking products and cancelling the
nonzero product proves Fermat's little theorem. An induction on the
bit budget connects this identity to the 252 rounds of repeated
squaring in the executable evaluator.

Consequently every well-typed division has a quotient and the CASM
multiplication equation forces exactly that quotient. This covers
both register and constant divisors. The former equation-only
qualification can be removed. The ordinary Sierra precondition still
requires a nonzero denominator. Division by zero remains undefined.

## Full-field downcasts

For downcast from felt252 the target is an interval [lo, hi) of integers,
interpreted modulo the prime. Success means that some integer in that
interval represents the original field value. The successful path
performs two range checks of translations of the input. The failure path
checks the complement by a two-limb split and rejects a forbidden high
limb with the guarded jump. The proof includes each case where a zero
translation removes a temporary. The comparison and split hints can
choose arbitrary witnesses. Only the branch and result, including the
range-check advances, need to be unique.

Upstream requires a width strictly below PRIME modulo (2^128 - 1).
The checker and all three producers enforce that bound. The new tests
include offsets of both signs near 2^248 and the largest admissible
width. They compare registry certificates and require complete checking
with the local gas solver as well as upstream metadata.

## Elliptic curve points

The finite representation has a nonzero ordinate. To prove this for the
actual curve, reduce polynomials modulo X³+X+β and exhibit a polynomial
inverse of X^(P−1)−1. A root of the cubic could not be zero, and evaluation
at any other root contradicts Fermat's theorem. Lean checks the three
coefficients of the inverse by repeated squaring. This proof uses only
the pinned curve coefficient and modulus.

The point constructors check both coordinates or compute an ordinate
for a supplied abscissa. The latter has two possible paths. A successful
execution establishes the curve equation and forces the unique root
below (P+1)/2 by range checks. A failure must supply a square equal to
three times the right hand side of the equation. A second power calculation
excludes a square root of three. Multiplication by the inverse of any
candidate true ordinate would contradict that calculation. Neither the
FieldSqrt hint nor the split hint is trusted.

State initialization checks that the chosen offset point is finite and
stored in the two cells of the returned box. The sampling distribution
and freshness of that box are external. An update checks the denominator
and uses the exact secant slope. Finalization reads the same point from
the heap and subtracts it. It returns the identity only if the two points
are equal. The arithmetic proof includes closure on the curve and shows
that one successful update and finalization recover the input point for
every valid initial offset. An exceptional offset can prevent a successful
execution. Scalar multiplication goes through a seven-cell EC-op record.
The caller proof checks both points, the scalar, both result lanes and the
carried box pointer. Its mathematical result requires the explicit builtin
contract described in ADR 0018.

## Coupon and estimation calls

All three call forms use `PStmt.call` and the recursive frame proof in
`Refine.Calls`. For a well-typed coupon call the checker requires a
`Coupon<f>` declaration and one extra, empty final argument. The caller
consumes it. `Env.ofList_coupon` proves it adds no binding at entry. As
for ordinary calls, Sierra typing supplies the identity of each actual
argument. This theorem makes no claim about pricing the coupon.

An estimation declaration can describe a different signature from the
actual target. The registry requires an exact match of both lists of
type IDs. The parser also compares parameter annotations with the
function signature. A flag of zero requires two cells of AP growth,
verified against the target's own derived change. Nonzero means the
estimate must use unknown AP. Incompatible but well-formed estimates
still compile and receive partial certificates. The baseline wire
remains unchanged.

## Modular inversion

For `u256_guarantee_inv_mod_n` both targets start with alignment
and can discard unused live variables before verification. The checker
requires a plan for each target and refuses any discard that consumes
a product token. `Chain.strengthen_inverse` inverts the selected
continuation even if it ends with an ill-typed instruction.

On success the eight verified products and the bounded signed carries
give the natural identity `r * b = 1 + n * k`. The comparison proves
`0 < r < n` together with this identity. On failure, two products and
two bounded cross terms prove a nontrivial common divisor, or both
limbs establish `n = 1`. `ModInverse.Failure.no_inverse` rules out every
natural candidate. The hint need not compute the greatest common divisor.
The range-check premise covers the maximum of nine cells. The failure
arm advances by seven cells. No external inversion contract is required.

Both branches, every hint argument and the product sequence have
negative controls in `tools/check_proof_scopes.py`. The 100-program
corpus has one program with two inversion sites, including a failure
path with two intervening drops.
