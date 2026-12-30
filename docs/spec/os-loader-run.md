# What the direct loader replay proves

Run this check from the repository root after building `hc-os-trace` and the
[pinned Rust runner](os-replay.md#reproduction).

```sh
"$work/env/bin/python" -I tools/check_os_loader_cut.py --runner "$runner" \
  --checker checker/.lake/build/bin/hc-os-trace --controls
```

The command constructs a simple loader at address 1. It places the
December [block 20,217,068](../../conformance/starknet-host/os-20217068.json)
OS execution inside a real full-width call. Python reruns the loader
and relocates the Rust execution, including its saved return frame, into
the same memory. It compares the resulting memory and trace hashes with
the [recorded observation](../../conformance/starknet-host/os-loader-joined.json).
The header layout, Pedersen commitment and surrounding program are local choices.

## Where each task runs

[The timeline theorem](../../spec/HairyCairoSpec/Trust/OsLoaderTimeline.lean)
takes the [schedule](../../spec/HairyCairoSpec/Trust/OsLoaderSchedule.lean)
and derives a single CPU run. Its first row is at word 670 of the loader.
Each OS entry is followed by the complete body up to word 16148 of the
same OS, its return to loader word 631 with the caller frame restored,
and the loader continuation up to its next exit. `Timeline.visits` gives
the closing and return rows in any sufficiently long checked CPU trace in
the same memory with matching initial registers. Two invocations can share
the same OS program address.

For a positive count of `n` tasks the lower bound is
`227 + (n-1) * 608 + 389` steps. The first call includes at least 27 setup
steps and 200 call steps. Each subsequent entry adds at least 389
validation steps, 19 dispatch steps and 200 call steps. The last validation
still takes 389 steps. These counts omit the OS bodies and several loader
operations, so the inequality only bounds how many tasks fit. The
[measured clock](../../checker/HairyCairoChecker/Starknet/OsLoaderTiming.lean)
uses the actual row offsets found in the replay. It derives the count
bound even when the proposed offsets come from a different search.

The [capacity proof](../../spec/HairyCairoSpec/Trust/OsLoaderCapacity.lean)
also counts the cells of the enclosing range interval. Every ordinary
OS invocation has distinct initial and final pointers in increasing
order, so it consumes at least one cell. Its loader validator consumes
eleven more. Thus `n` such tasks need at least `12*n` cells plus the
program load costs and the costs outside the simple loader. The exact
accounting uses the differences of the measured task endpoints.

## What the executable checks

[OsLoaderReplay](../../checker/HairyCairoChecker/Starknet/OsLoaderReplay.lean)
reads the count from the loader output pointer, finds candidate rows and
rechecks the program fragments at the matching bases.
[OsLoaderCuts](../../checker/HairyCairoChecker/Starknet/OsLoaderCuts.lean)
checks each load, call and continuation. [OsLoaderPlan](../../checker/HairyCairoChecker/Starknet/OsLoaderPlan.lean)
checks the header and the sequence, including the final range return.
The executable profile requires no extra range cells during a program
load. It checks every cell of the enclosing local range interval. The
number of cells must fit in the CPU step count.

The `observed_ranges` theorem combines a successful replay result with
zero CPU mismatches in this same memory. Each reported OS window then
has its actual main and closing registers, restored return frame, ordered
range pointers, and the difference between the end and the relocated split
at the first cell. The range proof uses the loader's validator and
64-bit check. The checker does not compare that difference directly.

The example reports a single direct task. The independently reconstructed
row indices below are zero-based from loader word 665.

| Observation | Value |
| --- | ---: |
| OS entry | 131,453 |
| Start of OS closing instructions | 490,097 |
| Return to the loader | 490,122 |
| Start of the 64-bit check | 490,534 |
| Total transitions | 491,128 |
| Loader range start | 569,025 |
| OS range start | 569,036 |
| OS range split | 584,979 |
| OS range end | 585,521 |
| Range cells | 16,496 |

The seven controls change an instruction in an untaken branch, put a
range cell outside the limit, remove that cell, replace the incoming
range pointer, set the task count to zero or two, and change the closing
frame. Each change must be rejected by the loader checks themselves.

## Two calls in one execution

Use `--twice` to exercise the handoff to a second direct invocation
and both saved loop returns. The loader reads a count of two. It loads
the same program twice and each entry uses the same OS main address.
Each execution has its own stack, return frame, builtin intervals and
extra segment. This test reuses the block 20,217,068 execution. It
makes no claim about a second historical block.

```sh
"$work/env/bin/python" -I tools/check_os_loader_cut.py --runner "$runner" \
  --checker checker/.lake/build/bin/hc-os-trace --twice --controls
```

The [paired record](../../conformance/starknet-host/os-loader-paired.json)
covers 981,598 consecutive transitions on 1,114,314 sparse cells.
The loader reserves the first 22 range cells for its validators. The
second OS interval starts at the first one's exact endpoint.

| Observation | First task | Second task |
| --- | ---: | ---: |
| OS entry row | 131,453 | 621,922 |
| OS closing row | 490,097 | 980,566 |
| Loader resume row | 490,122 | 980,591 |
| Range start | 1,121,680 | 1,138,165 |
| Range split | 1,137,623 | 1,154,108 |
| Range end | 1,138,165 | 1,154,650 |

The paired test adds an eighth control. It changes the count to one
and leaves both OS bodies in the trace. The alleged final continuation
then exits the loader to call the second OS, so verification fails.

## Scope

The checker proves properties of the supplied execution. It does not
identify a private SHARP trace, unpack the recursive aggregator, identify
the registered inner tasks or derive the deployed builtin semantics.
See the [binding evidence](os-binding.md) for the separate public facts.
