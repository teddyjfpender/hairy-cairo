# Cross-checking execution with cairo-vm-lean

`make test-cairo-vm-lean` runs the same compiled program words in a
second Lean implementation of the Cairo machine. It requires a prepared
[cairo-vm-lean checkout](https://github.com/starknet-innovation/cairo-vm-lean/tree/3872c12d1f53dc989317445f3b208240f1d177c3).
It can run alone. With the OCaml VM it also compares every register triple
and populated memory cell between the two external VMs for plain executions.
The range-check suite uses the external Lean VM and the local Lean checker.

## Reproduce

Use the external checkout's own setup for its pinned Lean toolchain,
submodules and built dependencies, including `Verification.Semantics.Cpu`.
The target reads the checkout and writes the VM build to a temporary
directory. It does not fetch packages or change either checkout's pins.
From the hairy-cairo root, after `make setup`, run

```sh
vm="$HOME/code/starknet/cairo-vm-lean"
ocaml="$HOME/code/starknet/cairo-vm-ocaml/_build/default/bin/main.exe"
make test-cairo-vm-lean HC_CAIRO_VM_LEAN="$vm"
make test-cairo-vm-lean HC_CAIRO_VM_LEAN="$vm" HC_OCAML_VM="$ocaml"
```

To check one closed artifact against the original Cairo, use this example.
The generated file is a memory witness. Only the last command checks the
source, placement, backend and execution obligations together.

```sh
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)"
export HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
example=$(mktemp -d "$PWD/build/leanvm.XXXXXXXX")
bundle="$example/native"
src=conformance/probes/equality/runtime.cairo
rs/target/release/hc compile-closed "$src" --target-cairo 2.22.0 -o "$bundle"
python3 -I tools/lean_execution.py "$vm" "$bundle/program.casm.json" > "$example/memory.json"
cmp "$example/memory.json" "$bundle/execution.json"
"$HC_CHECK" source-check 2.22.0 "$src" "$bundle/program.sierra.json" \
  "$bundle/program.casm.json" "$bundle/program.cert.json" "$example/memory.json" \
  --lir "$bundle/program.lir.json" "$bundle/program.lir-cert.json" --no-gas --json
```

## What is checked

The [adapter](../../tools/lean_execution.py) checks a digest of the 39
imported VM modules, toolchain file, Lake configuration and dependency
manifest. It verifies the dependency revisions, including `formal-proofs`
at `d0dd8279612a248cbc6bf6d286030bf0bb2a37ff`. The external toolchain
is Lean 4.23.0-rc2. The trusted packages here remain on Lean 4.37.1
without Mathlib. The external build, dependency caches and Python adapter
are inputs to this comparison. A source digest cannot authenticate cached
object files or a toolchain.

1. The [external Lean process](../../tools/cairo_vm_lean.lean) receives
   canonical field words, a starting offset and an instruction limit.
   It starts with its own segmented memory, decodes instructions and uses
   `CairoVM.Execution.Deduction.step` to resolve operands. It receives no
   return value, stack image, instruction text or execution trace.
2. `Recorded` ties each row to a state immediately before a CPU step.
   `execute_sound` establishes initialization, the exact step count bounded
   by fuel, `Runner.Reaches` and `Runner.EndValid` with the default security
   checks enabled. A build-time audit allows only `propext`,
   `Classical.choice` and `Quot.sound` in the checked execution path and
   the external CPU and end-checkpoint theorems.
3. The external VM relocates program, stack and two empty return segments.
   The adapter rejects holes, unexpected cells and invalid return frames.
   Both VMs report the final RET instruction. The closed checker counts
   steps up to RET and verifies that instruction separately. It therefore
   receives one fewer step than the number of register rows.
4. The [closed suite](../../tools/check_closed.py) compares the complete
   memory with the Rust witness and returns with the stock runner. It
   submits the external image to `hc-check`. For the historical wrong
   answers the required result is a source refusal at `OBL-SRC-VALUE`.
5. The [open suite](control-flow.md) appends a seven-word caller to an
   unchanged program to supply two inputs. The local Lean replay checks
   each step including the caller, establishes `Automatic.Run` for the
   original function and applies the typed return theorem.
6. The [field suite](18-independent-assurance.md#field-arithmetic-and-a-nested-call)
   runs the original `felt_arith` caller on each profile. For nine additional
   pairs per profile it appends a separate caller after the entire signed
   program, encoding signed immediates as canonical field words. The
   [local proof](../../tools/FieldVm.lean) checks every register transition
   through both returns. It establishes `Automatic.Run` for the original
   selected function under the actual relocated frame and proves that
   its three return cells match the source model. Lean checks each trace
   against the pinned and freshly compiled native artifacts. Both have
   the same signed words. This counts as one external execution. The
   test caller is checked separately from the certified code.
7. The [finite checker](../../tools/FiniteVm.lean) requires every input
   in the source domain, including the closed caller. Closed calls use
   the exact metered image. For each open call the external VM executes
   a five- or seven-word caller appended to the intact program. The local
   checker relocates the verified frame, preserving the arguments,
   temporaries and results. It compares all cells before field reduction.
   The [CPU proof](../../tools/VmTrace.lean) establishes that the initial
   state, image and instruction count determine the entire register trace.
   For each call Lean derives the source result at the observed return AP
   from the metered proof and an `Automatic.Run` on that same memory.
   The pinned and native translations must both accept the trace.

## Plain executions

The default run covers Cairo 2.22.0, the only release target.

| Workload, 2.22.0 | Images executed | Instructions including returns | Populated cells | Required evidence |
| --- | ---: | ---: | ---: | --- |
| Open control flow | 32 | 656 | 1,504 | Two compiler images and all 16 pairs of arguments, covering calls, joins and every branch pair |
| Closed comparisons | 36 | 1,221 | 3,557 | 18 sources from two producers, each with a verified source result and independent execution |
| Field arithmetic | 10 | 140 | 423 | Nine open calls and the exact closed caller |
| Boolean operations | 5 | 71 | 224 | All four ordered pairs and the caller |
| Positive bounded integers | 43 | 215 | 769 | Each input from 1 to 42 and the caller |
| Legacy constants | 1 | 3 | 9 | Both signed immediates and the entire returned tuple |
| Total | 127 | 2,306 | 6,486 | |

The counts follow from the case lists, except for the instructions and cells of the closed comparisons. Those
depend on the compiled code. They are the measured sums, and each image must also agree with the Rust witness and
with the step count of the stock runner:

| Closed source, 2.22.0 | Sources | Native instructions and cells, each | Upstream instructions and cells, each |
| --- | ---: | --- | --- |
| `builtin` | 1 | 25, 79 | 5, 15 |
| `runtime`, `declared` | 2 | 15, 45 | 3, 9 |
| `scalar`, one for each width | 5 | 8, 25 | 4, 11 |
| `projected` with `==`, one for each width | 5 | 80, 240 | 17, 44 |
| `projected` with `!=`, one for each width | 5 | 94, 278 | 28, 73 |

With `--legacy ORACLE_219`, which no make target passes to this script, 107 images of the legacy 2.19.6 profile run
as well. They have 1,798 instructions and 5,450 cells: 48 closed images (1,369 and 4,025), and the same numbers as
above for the field and finite suites. The 48 include four corrected images and eight executions of deliberately
shared incorrect translations, which must fail source validation. Together the two profiles give the 234 images,
4,104 instructions and 11,936 cells that this suite required before the release gate dropped 2.19.6. So the smaller
default totals lost no 2.22.0 case.

The [VM controls](../../tools/check_lean_vm.py) also check seven refusals
for fuel, entry, limits, noncanonical input and CPU errors. The open suite
adds 736 altered VM traces. The field suite requires 873 more refusals per profile,
changing each register and cell in turn and checking truncated and
noncanonical images. The three finite suites require another 2,217
refusals per producer and profile. These include changed frame
links, altered trace lengths, missing and surplus calls, and substituting
a trace for another input with the same result. Neither VM's agreement can override a source
failure or produce a production receipt.

These plain executions use hint-free Stone code with no builtins.
The field and finite artifacts are metered with a checked empty gas ledger.
The other suites are unmetered. The closed inputs contain at most 65,533 words and execution
uses at most 4,097 instructions including RET. The zero placeholder at
address zero is excluded from the populated-cell count.

## Range-check builtin

The additional `rc-add` path accepts the callee words, unsigned width,
two operands and one untrusted bit selecting the ordinary or carry arm.
It appends a nine-word caller that pushes the builtin base and operands,
calls offset zero, copies the returned stop pointer and returns. The
runner prepares the small layout with one standard range-check builtin.
Only the bit at the callee's entry AP is supplied as a hint. The VM
deduces the temporary cells, outputs and range-check word.

`VMComparison.RC.run_sound` proves reachability from the original
runner state, preservation of the bit in a previously empty slot, a
completed return, and a single range-check binding with one used cell.
The builtin succeeds exactly when that cell is below `2^128`. The
end checkpoint succeeds exactly when the builtin succeeds and the
return base is 14. Both outcomes require a valid stop pointer.

Both producers compile `overflowing_add` for widths 8, 16, 32, 64 and
128 under 2.22.0. The native compiler needs no oracle and also compiles them
under 2.19.6. The [comparison](../../tools/check_lean_vm.py)
checks each callee PC through RET, the step count, returned value, carry,
pointer advance, range-check cell and validation outcome. Each image has
four legal runs and two with the wrong branch. A run has 14 instructions on
the ordinary arm and 15 on the carry arm, including six of the caller, so an
image has 87. The script requires this exact matrix by image and run:

| Images | Accepted | Wrong branches rejected after CPU return | Instructions |
| --- | ---: | ---: | ---: |
| 10 for 2.22.0, native and upstream | 40 | 20 | 870 |
| 5 for 2.19.6, native | 20 | 10 | 435 |
| **15 in the default run** | **60** | **30** | **1,305** |
| 5 for 2.19.6, upstream, only with `--legacy` | 20 | 10 | 435 |

A separate 16 controls
require specific request, code, CPU or return errors. Such failures cannot
count as range-check refusals. The local checker also rejects missing
range cells and [exhausts the four byte programs](automatic-typing.md#regression-checks).
The external runner never accepts a supplied memory image in this suite.

## Relation to `Casm.Step`

These tests establish agreement for the listed runs. [Chapter 23](23-machine-models.md#235-steps-and-runs) compares
the two models themselves, in the separate `make test-vm-agreement`. It has two theorems about the runs of this
bridge, for the unchanged file `tools/cairo_vm_lean.lean`:

- `Bridge.execute_flat`: every plain run that `VMComparison.execute` accepts is a run of `Casm.Step` with as many steps
  as recorded rows.
- `Bridge.range_flat`: so is every range-check run whose cell passes the builtin check. The runs with a wrong
  branch, which the end checkpoint refuses, are not covered.

Both hold on every flat memory that covers the final store of the run, at a placement that satisfies `Fits`. The run
goes from the registers of the runner to its end address with the same final `ap`. **The last `fp` can differ**, because
cairo-vm-lean keeps only the offset of the value that the first frame saved. The bridge
only makes plans in execution mode. The theorems do not cover its JSON output: no theorem says that the memory it
prints is such a flat memory. `runner_flat` is the same statement for `Dispatch.runProgram`, the runner of
cairo-vm-lean itself, with arbitrary hints and in execution mode. This bridge does not call that function.

Serialization, Starknet host behavior, resource accounting and AIR constraints
remain open.
