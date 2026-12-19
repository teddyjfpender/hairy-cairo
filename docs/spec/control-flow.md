# Sierra control-flow replay v1

The [Cairo fixture](../../conformance/control-flow/flow.cairo) calls a
two-arm helper twice. Each call consumes its arguments and suspends a
caller with one surviving local. The helper tests its first argument for
zero, consumes the nonzero witness on the second arm and binds the selected
value to the same variable at the join. It then adds seven and returns.
The caller adds the two results.

The [Quint machine](../../conformance/control-flow/flow.qnt) models the
two functions, their disjoint frames and every variable binding. The
[Lean replay](../../tools/check_control_flow.lean) uses actual Sierra
declarations from each compiler to verify every transition independently.

## Reproduce

With the checker library built, run the offline check from the repository root.

```sh
python3 -I tools/check_control_flow.py
```

For a fresh run, use the [pinned Quint installation](host-assurance.md#reproduce)
and the built Cairo 2.22.0 compiler, checker and VM tools.

```sh
python3 -I tools/check_control_flow.py \
  --quint build/host-assurance/node_modules/.bin/quint \
  --hc rs/target/release/hc \
  --hs "$(cd hs && cabal list-bin --offline hc-hs)" \
  --oracle rs/target/release/hc-oracle \
  --check checker/.lake/build/bin/hc-check \
  --runner build/runners/release/o2-run
```

The Quint flag can run independently of the five live tool flags.
To execute the pinned programs on the independent OCaml Cairo VM, run

```sh
python3 -I tools/check_control_flow.py \
  --ocaml "$HOME/code/starknet/cairo-vm-ocaml/_build/default/bin/main.exe"
```

The same `--ocaml` option can be appended to the fresh run. The tested
OCaml checkout is `9a03bb99a0599d2fd369b4bf87633d190cb1f018`. The driver
requires the CLI banner `cairo-vm-cli 4.0.0 (OxCairo 0.1.0)` and runs each
case in a fresh directory under `build/`. The banner alone cannot attest
the origin of the binary.

The [driver](../../tools/check_control_flow.py) checks SHA-256 pins for
the model, source, two Sierra programs, two CASM artifacts, registry
certificate and [recorded paths and VM results](../../conformance/control-flow/traces.json).
Both producers independently generate the same certificate bytes. Each
live receipt must bind its actual three inputs and report complete
backend coverage, automatic typing of both functions and `production=false`.

## Paths and comparison

Quint 0.35.0 runs 96 TypeScript simulations using seed 97, invariant
`safe` and 31 transitions per sample. Repeated samples for the same input
must be identical. All 16 input pairs occur, with the field prime denoted
by `P`.

| Input | Values |
| --- | --- |
| `x` | 0, 1, 17, P − 1 |
| `y` | 0, 1, P − 8, P − 1 |

Each trace records a statement index, branch, full live environment,
saved caller environment, resume statement and result destination.
Zero is a live value. Only the Quint sentinel −1 denotes absence.
The driver checks coverage of all 26 statements, both predecessors of
join 11 with both continuations, and all four pairs of helper branches.

| Event | Statement | Required behavior |
| --- | --- | --- |
| First call | 18 | Preserve variable 1, enter helper at 0, resume at 19 with result in 3 |
| Second call | 22 | Preserve variable 3, enter helper at 0, resume at 23 with result in 5 |
| Zero test | 0 | Take fallthrough at 1 or carry a nonzero value in 2 to statement 6 |
| Join | 11 | Arrive from 5 or 10 with only variable 5 live |
| Helper return | 14 | Consume variable 9, restore the suspended frame and bind the destination |
| Final return | 25 | Consume variable 6 with no leftover bindings or trace suffix |

For each of the two Sierra images Lean checks 496 executed statements
across 16 inputs. It constructs a [Returns derivation](../../spec/HairyCairoSpec/Refine/Soundness.lean)
for the checked `strictMeaning`, using [Env](../../spec/HairyCairoSpec/Refine/Env.lean)
for lookup, consumption and binding and the
[executable registry witnesses](../../checker/HairyCairoChecker/SierraCasm/Executable.lean)
for branch selection and results.
[Automatic.check and Automatic.evaluate_sound](../../checker/HairyCairoChecker/SierraCasm/Automatic.lean)
establish typing of both functions and uniqueness of the evaluated
Sierra return. Lean applies this uniqueness to the reconstructed path.
The existing [Sierra simulator](../../checker/HairyCairoChecker/SierraCasm/Simulation.lean)
also has to reproduce its statement and branch sequence within 31 steps.

The live driver executes the native Haskell frontend and Rust CASM using
`o2-run run --casm`, and the upstream compiler using `hc-oracle run --trace`.
It verifies native reassembly, equal instruction listings and bytecode,
and compares both VM answers to Lean. The runner reports matching resource
counts. The oracle additionally records 264 instruction PCs across the
input grid. Each nonempty certified statement interval must contain one
whole instruction in this fixture. Removing zero-width statements from
the verified Sierra paths must recover the exact observed PC sequences.

## External VM execution

The OCaml CLI starts a closed function with no arguments. To exercise
the original open entry, the driver appends seven words at offset 21.
The four instructions push the two supplied values, call the original
`main` at offset 11 and return. All original instruction positions and
relative calls stay fixed. The VM receives canonical field words.
Lean checks the original signed words with `Loaded` and `Felt.ofInt`,
and checks the caller separately. No builtins or hints are used.

| Relocated address | Role |
| --- | --- |
| 1–21 | Original program |
| 22–28 | Test caller, with entry at PC 22, AP and FP both 31 |
| 29–30 | Exit frame and return pointers, both 48 |
| 31–32 | Arguments in declaration order |
| 33–34 | Saved caller FP and PC, 31 and 28 |
| 35–47 | Original program's stack, including helper frames and final result at 47 |

For each pair the driver reads every pre-instruction register triple
and all 47 memory cells. It rejects missing, repeated or out-of-range
addresses. Lean checks both inputs against the certified entry frame
and every body PC against the projection of the checked Sierra path.
[Automatic.hop and Automatic.replay](../../checker/HairyCairoChecker/SierraCasm/AutomaticRun.lean)
serve different purposes here. The first constructs a `Casm.Step`
for each supplied register row, including the last RET into the expected
exit state. The second reconstructs the original function's run from
memory and the number of steps up to its own RET. The resulting
`Verified` witness binds the observed entry and return rows, all register
transitions and an `Automatic.Run` for the open function. Lean applies
`Automatic.check_evaluated_sound` to obtain the final stack contents
and frame equality. Across the two images there are 32 such witnesses
and 656 register rows, including 528 original instructions.

For another VM, the Python entry point accepts
`main(argv=[], run_image=runner)`. The callback receives the tuple of 28
canonical words and the program-relative entry offset. It returns a
sequence of relocated `(pc, ap, fp)` triples and address-indexed memory
with a zero placeholder at index 0. An optional `compare(**run)` callback
receives each validated image, input and trace after Lean succeeds. The
driver returns the number of external runs and requires all 32 for this
fixture.

The [cairo-vm-lean target](cairo-vm-lean.md) also replays this fixture.
With both VMs the driver checks all 656 register triples and 1,504
populated memory cells for exact agreement.

## Negative controls and scope

There are 798 required rejections. Each of the 32 program and input
pairs has 24 checks covering changed states, a truncated or extended
trace, wrong results including a shared wrong answer, a dropped machine
PC and an insufficient statement budget. Snapshot controls require the
expected failing statement and reason. Each program also receives 12
malformed Sierra variants, an out-of-field input and two checks on a
well-typed arithmetic substitution. The typing mutations include edits
to an arm never taken at the selected input.

Changing the addition at statement 3 into multiplication preserves its
types. The trace check detects the wrong live value at statement 4.
Independently, the original certificate fails against the changed
implementation at statement 3.

An external VM adds 736 required rejections, 23 per witness. These edit
the program, caller, sentinel pointers, inputs, saved frames, saved
return PCs, an intermediate branch value, the answer and register rows.
They include a noncanonical field value and a missing instruction.
Every mutation must fail at the named check or specific instruction.

This experiment covers one unmetered, acyclic scalar program with at most
one suspended Sierra caller. The ordinary paired runs share cairo-vm and
only the upstream runner reports an instruction trace. In those modes
the automatic backend theorem remains conditional on `Automatic.Run`.
The external replay discharges this condition for the 32 specific
images and inputs. The test caller lies outside the Sierra certificate.
Source preservation, execution for all possible inputs, recursion safety
and production receipts remain outside this experiment.
