# Compiler commands and policies

This page is for people who need more control than [`hc certify`](../certify.md) gives. It covers the
commands that `hc certify` runs for you, the choice of the front end, and the proof policies. The
[guide](../README.md) is the place to start.

## Identify the installed tools

Use `hc version --json` before building a project. Check for `hc-version/v1` in
`format`, the target in `cairo`, and `certify.casm` in `certify.capabilities`
for compiled-class comparison. `certify.claims` lists the options accepted by
`--require`. Each input still needs its own receipt. `certify.format` and
`error_format` identify the report formats. A null `commit` means that the
build did not provide a revision.

Add `--tools` to locate and hash `hc`, `hc-check`, `hc-oracle` and `o2-run`.
The same overrides as execution apply, including `HC_CHECK`, `HC_ORACLE` and
`O2_RUN`. The inventory checks for executable files without running them.
A missing tool has `available: false`. An unreadable file has a null digest.
An executable can still fail at startup or lack the requested operation.
Compare digests with the subsequent report. Certification itself does not
run the contract runner.

## Run a program

Run these commands from the root of the hairy-cairo checkout:

```sh
export PATH="$PWD/build/bin:$PATH"
```

[Install the tools](../guide/install.md) and put them on your `PATH`. Then run these commands
from the repository root. The example uses the native compiler, compares gas
amounts with a wallet solved from the pinned local cost table, then runs in the
pinned VM.

```sh
mkdir -p build/example
hc compile-cairo conformance/corpus/loop_sum/program.cairo \
  -o build/example/main.sierra.json
hc-oracle gas-costs build/example/main.sierra.json \
  -o build/example/costs.json
hc compile build/example/main.sierra.json -o build/example/main.casm.json \
  --require-complete --costs build/example/costs.json --receipt build/example/receipt.json \
  --o2-ir build/example/main.ir.json --cert-v1 build/example/proof.json --gas-meta build/example/gas.json
hc-check sierra-casm-complete build/example/main.sierra.json \
  build/example/main.casm.json build/example/proof.json \
  --costs build/example/costs.json --meta build/example/gas.json --json
o2-run run build/example/main.sierra.json --casm build/example/main.ir.json --available-gas 1099511627776
```

## Choose a front end

| Rust `hc` option | What happens |
| --- | --- |
| `--frontend native` (default) | Compile with `hc-hs`, independently of the upstream compiler. |
| `--frontend upstream` | Compile with the pinned official compiler. `optimize` and `verify` accept warnings and a Scarb project with one target. `compile-cairo` takes one file, and stops at a warning. |
| `--frontend compare` | Run both. Emit the native bytes only if the Sierra documents agree after renumbering concrete declarations. |

For example, to require agreement on the program above, run

```sh
hc compile-cairo conformance/corpus/loop_sum/program.cairo \
  --frontend compare -o build/example/compared.sierra.json
```

Comparison preserves declaration order, user type hashes, debug names,
variables, all statement operands and targets, function entries and signatures.
A difference reports `OBL-FRONTEND` and withholds all output. Both front
ends must accept the same source. Use an unchanged source tree during the
build. The policy applies to `compile-cairo`, `optimize` and `verify`. Request
it again when replaying a bundle. [`hc certify`](../certify.md#the-official-front-end) has `native` and `upstream`. Gas costs and receipts bind to the native
Sierra bytes. Agreement with the pinned compiler is a compatibility check.
It provides no proof of the source semantics.

## Run one function

[`hc run`](../guide/first-program.md#run-it) runs a function in the official VM with the CASM of `hc`. Its exit code is
0 for a result, 1 for a panic or a stop, and 2 for an error. It gives no proof. The argument is

* a directory from `hc certify -o`. `hc run` compares the files with the digests in `report.json` first.
* a Cairo file or a Scarb project. `hc run` compiles it, and nothing checks the code. A project is compiled also if it has a `report.json`.

**Use it only on projects whose build you would run.** For a Scarb project it starts Scarb, and that [can start programs](conventions.md#projects-from-somebody-else) that the project
names.

Write a value as in Cairo. Texts such as `'a\n'` and `"say \"hi\""` have the escapes of Cairo, and like the official compiler
`hc run` refuses other ones and characters that are not ASCII. A short string is a number and fits each type of numbers. A struct is written as a tuple of its members in order, and `u256` as one number. The result
of a struct has no names of members, and an enum that is not of the core library shows the number of its variant, because
Sierra has no such names. `hc run` does not call contracts.

After a panic, the line `raised in` names the first function outside the core library that the panic left, and its
callers. The compiler puts small functions into their callers, so the fault can also be in a function that this one
calls. The names come from a second run of the same call, which prints nothing. An error value that reads as a text is shown as a number and
as that text.

`hc run` follows the [conventions](conventions.md) of the commands with a report. In its JSON, `result` is `returned`,
`panicked` or `stopped`. `text` is the result or the panic, `raised` lists the functions that
a panic left, the inner one first, `values` has its cells, and `gas` is `null` if the function has
no gas counter. `certified` is `true` if the code came from a directory of `hc certify -o`. With `--json`, what the program
prints goes to standard error.

## Warnings and editions

`hc compile-cairo`, `hc-hs compile-cairo` and `hc-oracle compile` refuse a program with a warning, as `cairo-compile`
does. With `--allow-warnings` they compile it and print the warnings on standard error. `hc certify`, `hc run`,
`hc optimize` and `hc verify` always allow warnings. For a Scarb project the setting `allow-warnings` of `Scarb.toml`
decides in `hc certify`, `hc run` and `hc build`.

With `--edition NAME` these three commands read a single file with another edition than `2023_01`.

## Choose the verification policy

For a build that must pass verification, use Rust's `hc compile --require-complete`
with versioned Sierra JSON, or `hc compile-cairo --casm FILE --require-complete`.
The driver compares the Rust and Haskell lowerings, including hints and certificates.
It withholds all new output until the Lean kernel accepts every statement and returns
a [receipt](../adr/0025-receipts.md) matching the exact input and output bytes.
Metered builds need trusted `--costs` for the precise Sierra input. For unmetered
off-chain code, select `--no-gas`. Ordinary compilation permits partial certificates.

The guarantee starts at Sierra. A complete proof can depend on runtime contracts.
The driver prints the scope counts and records them when given `--receipt FILE`.
Add `--reject-external` to refuse the scopes named `external_*`, including
syscalls and host diagnostics. [Typing, memory and range-check assumptions](../../checker/README.md#soundness)
still apply. Trust the selected executables and cost authority. Re-run the checker
on the original inputs to confirm any unsigned receipt.

For the [automatic typing fragment](../spec/automatic-typing.md), add
`--require-typed --receipt FILE --cert-v1 FILE` and save `--gas-meta FILE`
for metered programs. This also requires `--require-complete`. The stronger
check proves progress and eliminates the failed-precondition alternative
for admitted Sierra inputs. Machine execution still has explicit premises.

For an unmetered field function, add `--prove-entry NAME --proof-id ID`
and `--proof-receipt FILE` to a typed `compile-cairo` build with `--casm FILE`.
The [automatic proof workflow](../spec/automatic-proofs.md) constructs
executions for every field input and checks the returned cell against
the supplied source. It refuses when a rule or obligation is missing.

Run `make test-products` to check both native products against the independent
Lean semantics. The [whole-unit workflow](../spec/product-proofs.md) can also
compare compiler revisions or require fewer VM steps for every input.

To check a **closed source** and a concrete execution, supply a new directory
and the original file. The second command works with the checker alone.

```sh
src=conformance/probes/equality/runtime.cairo
hc compile-closed "$src" --target-cairo 2.22.0 -o build/example/closed
hc verify-closed build/example/closed --against "$src" --target-cairo 2.22.0
```

Use `--pipeline upstream` on both commands with a separate directory to
audit the pinned compiler. The [verdict table](../spec/18-independent-assurance.md#evidence-levels)
separates semantic correctness, compatibility and provenance. There is
no production receipt for general Cairo.

Use `compile-sierra` on either CLI for a textual `.sierra` or versioned
`.sierra.json` input. Add `--claims registry` to request the full set of
available claims for Sierra. `--o2-ir` writes structured instructions for
[off-chain optimisation](../../bench/o2/README.md) when the format can represent
the program. Rebuild bytecode from a structured document with
`hc assemble-ir build/example/main.ir.json -o build/example/rebuilt.casm.json`.
This checks the instruction encoding, layout and hint structure. A separate
checker replay establishes whether an optimisation is accepted.
The [benchmark board](../../bench/board/BOARD.md) measures checked
rewrites and records their limits.
