# 05 Lean specification and checker

## 5.1 Packages

| Package | Directory | Depends on | Produces |
|---------|-----------|------------|----------|
| `HairyCairoSpec` | `spec/` | Lean core and `Std` only | Library: semantics, libfunc implementations and their proofs, soundness theorem |
| `HairyCairoChecker` | `checker/` | `HairyCairoSpec` only | Executable `hc-check`; library of certificate parsers |

Each package has its own `lakefile.toml` and `lean-toolchain`. The toolchain is pinned to
the Lean installed at M0 (`leanprover/lean4:v4.37.1`, from `lean --version`), and bumped
only by ADR. Mathlib is **not** a dependency (ADR 0005): the checker must build fast
and stay small, and the arithmetic we need (finite fields mod the Stark prime, bounded
integers, bit-vectors) is within core Lean and `Std`. If a proof genuinely needs Mathlib,
it goes in a separate, non-trusted `spec-extras/` package that the checker does not
import, and an ADR records why.

## 5.2 Module map: `spec/HairyCairoSpec/`

The current public modules are imported from [HairyCairoSpec.lean](../../spec/HairyCairoSpec.lean).
The refinement covers the parsed Sierra and CASM programs. Cairo parsing,
typing and lowering are outside this theorem.

| Module | Current role |
|--------|--------------|
| `Felt.lean` | Field elements `Felt` are naturals below `2^251 + 17·2^192 + 1`. |
| `Refine/Field.lean` | `CairoPrime.prime` proves that the Cairo modulus is prime. Consequences include no zero divisors, cancellation and `x² = x → x = 0 ∨ x = 1`. |
| `Refine/Quotient.lean` | `CairoPrime.fermat` proves inversion succeeds for every nonzero denominator. `CairoPrime.div_iff` identifies the VM multiplication constraint with the unique quotient returned by `Felt.div?`. |
| `Refine/ModArithmetic.lean` and `Refine/Libfuncs/ModInverse.lean` | Recover the four 128-bit columns of a modular inverse or prove a common factor obstruction. The two paths require different product verifiers. |
| `Refine/Curve.lean` | A checked polynomial identity excludes zero ordinates. The module proves uniqueness of the canonical ordinate, secant closure and cancellation of the initial offset after one update. |
| `Casm/{Instruction,Encoding,Ast}.lean` | Word layout, instructions, assembler operands and validity conditions. `decode_encode` and `encode_decode` prove the encoding round trips. |
| `Casm/{Memory,Step,Semantics,Run}.lean` | A fixed memory maps natural addresses to optional field elements. The VM step relation covers Stone and the [three additional opcode extensions](../adr/0029-vm-extensions.md). `RunIn` stops when control leaves a region. |
| `Casm/{Packed,Blake}.lean` | Reduced QM31 arithmetic and the ten BLAKE2s compression rounds. The VM enforces operand forms, flags, input ranges and the output memory relation. |
| `Sierra/{Program,Types,TypeSize}.lean` | Sierra syntax, scalar representations and declaration layouts. |
| `Sierra/Libfunc.lean` and `Sierra/Libfuncs/*.lean` | Each supported operation has a precondition and a relation on input values, branch index and result values. `HeapSem` can inspect memory. `ExecSem` can also inspect the end address of the loaded bytecode. |
| `Refine/{Implements,Reference,Exec,Block}.lean` | `Compiled` records code, exits, references and costs. `Implements` and `ImplementsH` quantify over every memory and run meeting the entry and range-check conditions. |
| `Refine/{Paths,Equations,Test,Choice,Join,Flow,Decision,Guarded,Reserved}.lean` | Reusable VM execution lemmas derive equations from actual instructions. A `StepCount` can depend on an internal branch, with exact counts on either path. |
| `Refine/Libfuncs/*.lean` | Instantiation and proof for each supported family. The registry maps the concrete declaration to a specialization. |
| `Sierra/CircuitLayout.lean` and `Sierra/Libfuncs/{Circuit,Evaluate,Failure}.lean` | Derive the gate graph and descriptor words. Prove modular equations under the segment contracts and failed inversion under a strict comparison. |
| `Sierra/Libfuncs/Limbs.lean` | [Circuit comparisons](../adr/0026-circuit-and-vm.md) distinguish the non-strict v1 consequence from strict v2. Both interpret actual RangeCheck96 records under a separate segment contract. |
| `Refine/{Glue,Golden,Env}.lean` | Reference environments, assembly of statements and comparisons with upstream examples. |
| `Refine/{Soundness,Calls}.lean` | `PStmt`, `Returns`, `IllTyped`, program annotations and their composition, including calls and recursion. |
| `Refine/{Deferred,Chain}.lean` | Strengthening a relation using the actual continuation and verification of the exact guarantee tokens, including through calls. |
| `Refine/{Runner,ReturnCall}.lean` | Check the return instruction and restore the caller’s frame for a runtime table fetch. |
| `Gas/Cost.lean` | Branch gas equations and the `walletCovers_sound` theorem for a supplied local cost table. |
| `Core/Syntax.lean`, `Cost/Model.lean` and `Opt/*.lean` | Core syntax, resource accounting and separate optimization lemmas. |
| `Source/Contract.lean`, `Source/Equality.lean` | [Preservation contract and a closed comparison model](17-source-assurance.md). Source resolution is still an input to this fragment. |
| `Target/{Prover,Steps,Semantics,Levels,Platform,EndToEnd,Controls,ControlsRange,ControlsLevels,ControlsEndToEnd}.lean` | [Whole-program Sierra and CASM](21-target-progress.md) as instances of the preservation contract, of the simulation library and of an end-to-end platform, and as passes of the end-to-end statement. No receipt uses them yet. |
| `EndToEnd/{Open,Observation,Statement,Closed,Arrival,Forward,Enabled,Direct,Link,Controls,DirectControls,LinkControls}.lean` | [The end-to-end statement](19-end-to-end.md) over abstract levels, its host contract, vertical composition with costs, a platform for one call of a function, linking of contracts and controls. The instance for compiled addition is in `checker/HairyCairoChecker/EndToEnd`. |
| `SourceSierra/*.lean` | [Symbolic runs of the source semantics](24-source-to-sierra.md), used by the checker from source bytes to Sierra. |
| `Air/{Step,Bridge,Run,Code,Controls}.lean`, `EndToEnd/Field.lean` | [One step over field elements](19-end-to-end.md), a cited model of what a Cairo AIR allows, and its exact relation to `Casm.Step`. A check of bytecode under which every run of the model is a run of `Casm.Step`, and the end-to-end claim over the model. |
| `Improve/{Relation,Values,Operations,Cells,Types,Region,Lockstep,Reserve,Facts,Names,Shapes,Graph,GraphSound,Laws,Controls}.lean` | [Programs that never cost more gas](25-improvement.md): the refinement and its composition, the meaning of Sierra on values, when cells are a value of a type, the graph checker and its soundness, laws for wide products and controls. |
| `Improve/Alike.lean` | [Programs that do the same](29-same-behaviour.md): equal behaviour in both directions without gas, and what an accepted graph proves about it. |
| `Starknet/{Host,Laws,Exec,Run,Link,Reader,Controls,LinkControls}.lean` | [The Starknet host](26-starknet-host.md) of the 2.22.0 runner as a host of that statement. The receipt of `hc-check finished-calls` uses its frames, calls and replies. |
| `Source/{Closed,Reader,Policy}.lean` | [Versioned source interpretation](18-independent-assurance.md), Core evaluation, lowering, contextual folding and compatibility policies. |
| `Math/Unsigned.lean`, `Math/Signed.lean`, `Refine/MathUnsigned.lean`, `Refine/MathSigned.lean` | [Independent arithmetic and two-way bridges](mathematical-operations.md) to Sierra. |
| `Refine/Automatic*.lean` | Typed domains, total evaluation and proofs of preservation. |
| `Host/*.lean`, `Gas/Path.lean` | [Nested state transitions](host-assurance.md), pool arithmetic and [path bounds](gas-model.md). |

The VM never evaluates a comparison or arithmetic hint. Its memory may
contain any candidate witness. For deterministic operations the code must
force the branch and observable values for every successful run. For
example, signed range tests constrain the field encoding on either branch.
For an array pop the proof identifies both the tuple address and the
new interval. Allocation can leave a choice of address. The corresponding
proof constrains the contents at that address.

## 5.3 Module map: `checker/HairyCairoChecker/`

The v1 checker reads Sierra, CASM and certificates in `SierraCasm/`.
`Registry` derives the proved implementations and their allowed hints.
`Glue` checks the layout, entries, references, stack changes, branch
targets and hint citations described in [04 §4.2](04-certificates.md).
`Shape` checks necessary conditions on unclaimed statements. A partial
certificate still relies on those statements.

For every complete certificate, `SierraCasm/Kernel.lean` independently
checks the proposed annotation against the program. The Lean theorem
`check_sound` establishes `CheckSound` (REQ-SND-1), including calls,
recursion and the [deferred checks](../adr/0013-libfunc-refinements.md).
It proves partial correctness for runs that return, under the memory,
code placement, range-check and typing conditions described in the
[checker guide](../../checker/README.md#soundness). An ill-typed Sierra
execution is an explicit alternative conclusion. The theorem is about
the parsed data. Parsing and canonical serialization are separate concerns.
External operations have [explicit proof scopes](../adr/0018-system-records.md).

The following modules implement the executable checks.

| Module | Current role |
|--------|--------------|
| `Certificate.lean` and `Check.lean` | Earlier v0 envelope and instruction encoding checks. |
| `SierraCasm/{Json,Sierra,Casm,Cert}.lean` | Read the v1 inputs, including bytecode words, hint text, declarations, entries, references and citations. `Sierra.implFor` resolves a concrete declaration. |
| `Registry.lean` | Each `Impl` specifies a Sierra relation, a builder, a proof and its expected hint text. |
| `SierraCasm/Glue.lean` | Match the generated words, exit destinations, ap changes, references, hint positions and citations. Count every conditional proof scope. |
| `SierraCasm/Shape.lean` | Reject structurally inconsistent unclaimed statements, including impossible branches or illegal hints. Passing this check adds no certified statements. |
| `SierraCasm/Guarantees.lean` | Derive the source meaning and check immediate verifier sequences. |
| `SierraCasm/Messages.lean` | Check word-group exports and every corresponding caller path. |
| `SierraCasm/Kernel.lean` | Check the whole annotation, its entry conditions and all deferred pairings. Prove `check_sound_local` and `check_sound`. |
| `SierraCasm/Closed.lean` | Reject partial certificates in strict mode and prove typed and Core refinements under the corresponding Lean witnesses. |
| `Gas/Solve.lean` | Solve the gas equations from verifier-supplied costs. |
| `Source/Validator.lean`, `Source/Equality.lean` | Compose checked translations and external readers. Check resolved comparison folds in the [closed fragment](17-source-assurance.md#175-constant-evaluation). |
| `SierraCasm/Automatic*.lean`, `Source/Translation.lean` | Validate every function, replay the VM and compare original source with LIR, Sierra and the actual CASM stack. |
| `Math/Integer.lean` | Bind mathematical rules to the registry's actual implementation and output branch. |
| `Opt/*.lean` | Check separate optimization certificates. |

The [executable](../../checker/Main.lean) accepts the v1 inputs via
`hc-check sierra-casm SIERRA CASM CERT`. The verifier chooses gas semantics.
`--meta` supplies amounts and builtin usage counts. `--costs` supplies local
costs for the solver. Passing both checks agreement on amounts and counts. `--no-gas` selects unmetered execution.

### What a complete certificate proves

`check_sound` quantifies over all loaded memories and returning executions
that meet its premises. These include total memory, the entry arguments in
their designated cells, bounded code addresses and ap, and `RcHyp` for
each reached implementation. For a well-typed execution the flattened
Sierra return values equal the values on the CASM stack. The theorem does
not assert termination. It allows `IllTyped` if a Sierra precondition fails.

The run may stay within the original code interval or additionally execute
loaded RETs at the head of a constant segment or immediately after the
bytecode. These are real VM steps. The proof checks the call, the saved pc
and frame, and each relocated address. A [runtime price lookup](../adr/0021-priced-gas.md)
uses a runner-supplied pointer. A boxed constant receives the exact data
reconstructed from its Sierra declaration.

`check_sound_typed` eliminates the ill-typed outcome given a proof of
invariant preservation and admissible entry arguments. `check_sound_core`
connects a validated Core field expression to the single returned felt.
These are additional Lean witnesses, as described in
[ADR 0022](../adr/0022-typed-refinement.md).
The [typed CLI](automatic-typing.md) now constructs the typing evidence
for a restricted fragment. The existing complete receipt stays conditional.

`check_sound_local` uses the relation proved at each statement in isolation.
For `u128_guarantee_mul` it binds the candidate result cells to a token.
The stronger `check_sound` uses `strictMeaning`. It proves the exact
256-bit product by requiring verification of the same token immediately
or after [dropping one ordinary limb](../adr/0036-singleton-matches.md).
The proof also shows that a bad guess cannot invalidate the verifier's
precondition. A missing verifier or an intervening use of the product
prevents a claim, even in a partial certificate.

A sequence can also establish several constraints on a single result.
For `u128_to_u32_guarantees` the producer's equations reconstruct the
input modulo the Cairo prime. Four consecutive verifiers of the exact
tokens then establish their u32 bounds. The strong theorem proves the
unique little-endian natural decomposition. The consumers must preserve
all pending variables. A [returned BLAKE message](../adr/0034-returned-word-guarantees.md)
can also discharge the obligation. The kernel verifies the packing sequence
and every call to the exporting function. On a successful ordinary caller
`check_caller` strengthens the field equations at the producer to the
canonical decomposition in `arithmeticMeaning`. At direct entry into
the packing helper, `check_settles` requires a checked output block for
the same result. The receipt lists `external_boxed_guarantee`. Exported
tokens on an ill-typed path retain their field equations only.

External operations have a different boundary. The theorem fixes a
builtin or syscall record in the actual heap, including its pointer
advance. Interpreting a response as the result of a particular operation
requires the specified external contract. The checker reports the scope
of these statements independently of whether every statement is claimed.

For dictionaries the VM proof binds each allocation, lookup and
finalization to its actual heap records. The abstract map theorem uses
`Dictionary.Contract` for a consistent history. The allocation theorem
uses `Dictionary.ArenaContract` for address bounds and starts that repeat
only after an empty segment.
The checker reports these scopes separately. A completed squash operation
can discharge the history premise for each access within its input
segment. The [squash proof](../adr/0032-dictionary-squash.md) reconstructs
the input in chronological order, proves that each position occurs
exactly once and identifies the strictly ordered output with the final
map. Its `external_squash` scope requires canonical address and wallet
bounds, the arena slot the squash stored and range checks over the interval
actually used. No consistency premise is needed for the squash input.

## 5.4 Axiom and tactic policy

- Forbidden in `spec/` and `checker/`: `sorry`, `admit`, `axiom` declarations,
  `native_decide`, `implemented_by` on anything a theorem depends on, `@[extern]` on
  anything a theorem depends on, `unsafe` definitions.
- Allowed axioms in `#print axioms check_sound`: `propext`, `Classical.choice`,
  `Quot.sound`. `make audit-axioms` (`tools/axiom_audit.lean`, part of `make check`)
  compares the loaded project modules with the Lean sources under `spec/`
  and `checker/`, including the `Main` CLI. Missing modules fail the audit.
  It collects the axioms of every theorem and definition and rejects any
  other axiom or `opaque` constant apart from `deriving Repr` printers.
- The reviewed allowlist of exceptions lives in `tools/lean-allowlist.txt` and is empty
  at M0. Adding an entry requires an ADR.
- `decide` is allowed; `simp` and `omega` are allowed; long-running `decide` on large
  finite domains must be justified in a comment with its measured run time.

## 5.5 Libfunc proof workflow

1. Write the Sierra relation in `Sierra/Libfuncs/<Family>.lean`, citing the upstream
   file and line of the signature (for example
   `cairo-lang-sierra-2.22.0/src/extensions/modules/int/unsigned128.rs`).
2. Write the implementation in `Refine/Libfuncs/<Family>.lean`. Match the
   upstream invocation instruction for instruction.
3. Prove OBL-LF-REFINE, -HINT, -AP and the step count of -COST. Record the
   type bounds and any heap or external assumptions. Add the module to
   `HairyCairoSpec.lean` so the axiom audit covers it.
4. Extend `Registry`, `Sierra.implFor` and the three registry-mode certificate
   producers. Keep the baseline claim table stable. A proof may apply to a
   subset of the generic ID's instantiations.
5. Record the proof in `libfuncs/<id>/libfunc.toml` with `lean_module`,
   `status = "certified"` and the supported specializations. Record the
   applicable `proof_scope` for a conditional operation.
6. Add a corpus program and negative cases. Run `make audit-axioms` and
   `make conform`. The latter checks producer agreement, gas amounts,
   reported proof scopes and mutated claims.

## 5.6 Relationship to cairo-vm-lean

The read-only `cairo-vm-lean` repositories (Apache-2.0) model the Cairo VM in much
greater depth (AIR, builtins, bootloader). `HairyCairoSpec.Casm` is intentionally a small
VM model sufficient for refinement proofs. Where the two disagree, that is a finding to
investigate. The [isolated runner](cairo-vm-lean.md) now tests the two models
on the same program words. The trust boundary in [ADR 0005](../adr/0005-lean-core-only-trusted-base.md)
is unchanged. [Chapter 23](23-machine-models.md) compares the two models in one optional Lean build. It
lists every known difference with a witness. It proves that every step of the dispatcher of `cairo-vm-lean`, and
every successful `Dispatch.runProgram` **in execution mode**, is one of `Casm.Step` on every flat memory that covers
the final store, with one exception: after a `ret`, `fp` can differ. In such a run this is only possible at the last
step. Canonical proof mode is not covered by the theorem about the runner. The converse
is false in general. Chapter 23 proves the exact conditions under which it holds, for steps and for whole runs.

## 5.7 Verifying additional Sierra programs

Run this check on a directory of ordinary Sierra JSON programs named
NAME.sierra.json. The output report contains input hashes, proof scopes
and a receipt for each distinct CASM encoding. The program files stay
in the supplied directory. All three lowerings use private temporary files.

    python3 -I tools/check_external_proofs.py --contracts DIR \
      --oracle rs/target/release/hc-oracle --rust rs/target/release/hc \
      --hs "$(cd hs && cabal list-bin --offline hc-hs)" \
      --checker checker/.lake/build/bin/hc-check \
      --jobs 2 --report build/external-proofs.json

The check compares all CASM instructions and hints apart from the
producer label. Certificates and gas metadata must match byte for byte.
Each receipt must bind the exact five inputs and report complete
metered kernel acceptance. Scope totals count each program once.

This command requires ordinary v1 cost tables. It ignores neighboring
entry maps and stock classes, and records these exclusions in the report.
For a directory that also contains NAME.entries.json and NAME.stock.json,
run tools/check_entry_proofs.py with the same arguments and a separate
report path to exercise fixed entry budgets and compare packaged words.
Both checks concern Sierra lowering. Cairo typing, selection of contract
entries, host responses and deployment remain separate obligations.
