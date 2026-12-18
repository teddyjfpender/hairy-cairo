# 0047. Check the lowered blocks used for native Sierra emission

Proposed on 18 December 2026 for HS-5 and LN-3.

## Decision

Use the validated output of `HairyCairo.Front.Lower.lowerFor` as the
M4 input. Save the exact post-placement blocks alongside the Sierra file
and a separate numbering and placement witness.

```sh
hc-hs compile-cairo program.cairo -o program.sierra.json \
  --lir placed.json --lir-cert emission.json --target-cairo 2.22.0
hc-check lir-sierra placed.json program.sierra.json emission.json --json
```

The producer also supports `--no-gas` and `--target-cairo 2.19.6`. It
does one native lowering and one final emission. The verifier reads the
three saved files once each and needs no Cairo source, Haskell executable,
corelib installation or oracle. It compares SHA-256 over the exact bytes,
including whitespace. A consumer requiring a particular target or gas
mode must compare them against its own policy.

## Replacement for an upstream lowering import

The existing `hc-oracle lowered` command exports `hc-lir/v1`. Upstream's
final lowering precedes placement of local slots, copies, drops, stores
and AP instructions. Importing it as the verification input would leave
out decisions that our native ownership and placement passes have
already made, and introduce an upstream compiler dependency in the
native path. We therefore retain that command for differential evidence.
The field-addition control checks its direct primitive call, argument
order and returned binding. The shared certification boundary uses the
native post-placement input `hc-lir/placed/v1`. This decision leaves
general compilation from arbitrary upstream `hc-lir/v1` dumps open.

## Wire format

Each document has an exact format tag, an `upstream` marker and a
`metered` Boolean. Numeric identifiers are local to the document,
function or block table that defines them.

* `hc-lir/placed/v1` carries a concrete type table and an ordered array
  of functions. A type has a numeric ID, generic name, ordered arguments,
  representation and the four Sierra properties in storable, droppable,
  duplicatable and zero-sized order. Generic arguments are pairs of a
  tag and an integer. Integer bounds are inclusive. The two limbs of
  `core::integer::u256` are separate unsigned 128-bit values.
* Each function records its name, entry block, typed variables, parameters,
  return type IDs and ordered blocks. Variables retain pre-numbering IDs.
  Straight-line operations consume inputs and bind one tuple. Terminators
  return the ABI values, transfer control to a named block, or match an
  ordered list of arms. Earlier parallel moves are explicit before this
  boundary. Recursive helpers implement loops. Panic results and builtin
  tokens use the same explicit ABI as ordinary results. Variable spans
  are half-open source byte ranges, with `[0,0]` for unknown locations.
  Statement spans come from result or operand bindings when available.
  They aid diagnostics and make no semantic claim about source files.
* `hc-cert/lir-sierra/v1` binds `lir_sha256` and `sierra_sha256`. Each
  function lists original variable IDs and assigned Sierra slots, and
  the contiguous half-open statement range of each source block. Each
  range records explicit stack, copy, drop, snapshot and AP operations
  with a placement reason. Alignment and nonadjacent jumps come from
  edges. A goto to the next block may occupy zero statements. The exact
  CASM AP displacements remain a downstream obligation.

## Verification boundaries

The checker derives a frame's slot assignments from parameters, reserved
locals and first use. At joins all predecessors must supply the same
live bindings. Each binding has a fixed concrete type and interval. It
recomputes storage, copy, drop and zero-size permissions independently
of the properties recorded in both inputs. It checks concrete result
types on every branch, including verifier tokens and failure paths.
Bounded sums, differences and products use the closed intervals in
`Core.Lir.Interval`, whose transfer lemmas hold for signed inputs. The
checker rejects ambiguous field representations and requires an actual
registry specialization before accepting even an unused result.

`Core.Lir.BoundedOp.result` connects those interval calculations to the
Sierra field operation. Given admissible inputs and a valid result
interval, the field cell has exactly one integer decoding in that
interval. `Core.Lir.Representation.limbs_exact` gives the corresponding
low-first reconstruction for two unsigned 128-bit limbs.
`Core.Lir.realizes_related` transfers numerical facts from Sierra slots
to their typed bindings. An arbitrary initial cell can still violate
its declared type. These lemmas preserve the need for admissible inputs.

The [range lemmas](../../checker/HairyCairoChecker/LirSierra/Ranges.lean)
connect the registry's signed, unsigned and field downcasts to those
same intervals. They identify the chosen branch and updated range-check
cursor. The file also covers endpoint trimming, interval splitting,
division with a positive divisor and verification of a 32-bit guarantee.
The guarantee obtains its bound from the verifier relation itself.

At a call or return, every nonempty argument must occupy its position
in a known suffix of the stack. Aliases can preserve an existing
position. A goto can pass that position through a join only if all
predecessors agree. A match target discards this evidence because of
possible alignment. A separate pass follows the reverse call graph
to identify calls with fixed AP changes. It checks each tracking
transition and requires a common AP origin at joins. Concrete cell
expressions, alignment amounts and gas costs remain downstream checks.
The [placement theorem](../../checker/HairyCairoChecker/LirSierra/Motion.lean)
extracts the logical value transfer at a reached placement instruction
and the next frame bindings. Allocation only fixes the local's width.
The matching store discards its uninitialized contents.

The checker compares every reconstructed Sierra invocation, argument,
branch, result, return, function signature and entry with the ordinary
Sierra reader by decidable equality. The standalone receipt identifies
the input digests, target, gas mode, lowered fragment and two theorems.

`HairyCairoChecker.LirSierra.backward` relates Sierra execution to the
typed stores and block positions of the checked elaboration. Its primitive
meanings and run context are shared with the Sierra registry. Parsing,
source elaboration, optimisation, ownership, choosing the original
intervals and stack placement precede this boundary. The executable LIR
reader and its structural checks define the elaboration. The proof
compares that elaboration with the decoded target and transports returns
through consumption, rebinding, branch transfer and new call frames.

`HairyCairoChecker.LirSierra.check_sound` composes replay with successful
complete Sierra-to-CASM verification for the same Sierra, entry,
arguments and gas semantics. It preserves the downstream execution,
memory, AP, range-check and external-effect hypotheses. Under those
assumptions, a VM return implies one of two outcomes.

* The Lowered function returns the exact values left on the VM stack.
* A reachable primitive precondition fails. Both Lowered and Sierra
  have finite execution prefixes reaching such a failure, possibly in
  a recursive callee. A Cairo panic is an ordinary ABI return here.

`HairyCairoChecker.LirSierra.check_sound_typed` additionally requires
a semantic typing invariant and a proof that the actual arguments
satisfy its entry predicate. This rules out the second outcome.
Neither structural replay nor the complete CASM checker supplies these
extra premises. A standalone Lowered receipt binds only the first stage.
It cannot establish complete CASM verification or permission to deploy.

`tools/check_lir.py` runs the native producer with an unusable oracle
path, verifies the saved witness, separately compiles that Sierra with
the pinned oracle and classifies its libfuncs against the matching
`all.json` list. The debug, host and gas observation fixtures outside
that list are reported separately. Negative controls recalculate both
digests after edits and first replay an unmodified reserialization.
Joint controls alter both endpoints, including the placement reasons
where applicable, and require a specific rejection diagnostic.
