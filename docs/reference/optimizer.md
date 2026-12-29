# Optimizer reference

For users, there are two pages: [Look for a cheaper class](../guide/optimize.md) and
[Optimize an off-chain program](../guide/optimize-off-chain.md). This page lists the rewrites,
the policies and the limits of each one.

**Use them only on projects whose build you would run.** For a Scarb project `hc optimize` and `hc verify` start Scarb, and that [can start programs](conventions.md#projects-from-somebody-else) that the project
names.

[One optimizer](../spec/27-optimizer.md) serves off-chain programs and contracts. `hc optimize`
takes proposals from a library of rules, searches them within fixed counts and keeps only what
the checker accepts. The original program always stays a candidate.

## Build and verify optimized code

Run these commands from the root of the hairy-cairo checkout:

```sh
export PATH="$PWD/build/bin:$PATH"
```

For off-chain use, the driver runs the rules of `hc-opt` on CASM and requires
a Lean check on every selected rewrite. Choose a new output directory for each
build. The driver refuses to replace an existing one.

```sh
src=bench/o1/workloads/felt_loop.cairo
hc optimize "$src" --no-gas --require-complete --require-rewrite -o build/loop
hc verify build/loop --against "$src" --no-gas --require-complete --require-rewrite
o2-run run build/loop/base.sierra.json --casm build/loop/output.ir.json --arg 1000
```

The executable is `output.casm.json`. The runner uses the same instructions in
`output.ir.json`. The [bundle format](../adr/0020-checked-builds.md)
records every accepted pass and each lowering's proof scope. Replay needs
the checker, the compiler and your own trusted source. Pass `--sierra` to
both commands to start from versioned Sierra JSON, or `--frontend upstream`
to explicitly use the pinned Cairo front end.

For each complete lowering, both commands ask the Lean checker for a
fresh receipt bound to the exact Sierra, CASM and certificate bytes. The
driver compares the hashes with its private snapshots and prints the
proof scopes to stderr, in a terminal only with `--details`. Add `--reject-external` together with
`--require-complete` to refuse lowerings that rely on an external
scope. Replay recreates receipts, including for older v1 bundles. It
needs no optimizer executables. The rewrite checks remain separate from
the proof of each Sierra lowering.

To compare several checked algorithms on a workload, use the
[portfolio driver](../../bench/portfolio/README.md). It builds candidates with
`hc optimize --rules`, replays each one, checks outputs against upstream
and selects one static build for the supplied input distribution. A short
loop can favor simpler code even when powering wins on large inputs.

A [guarded integer fold](../adr/0023-guarded-integer-folds.md) can replace
the entry to a checked sum, paired quotient and remainder sum or modular
recurrence. A [two-limb sum](../adr/0028-wide-fold.md) keeps separate
low and high products so its result can exceed the Cairo field.
The program retains the original lowering for inputs outside
the proved bounds. These rewrites can change range-check consumption,
including on fallback, and can increase bytecode size. Their checker
assumes the typed input ABI and trusts its Sierra and CASM interpretation.

The [sorting rule](../adr/0031-sorting.md) recognizes an unsigned
adjacent sweep repeated until it makes no swaps. It copies already
ordered values in one traversal and switches to merge sort at the
first inversion. An empty input keeps the source panic behaviour. The
Lean list proof covers arbitrary inputs and duplicate values. The
recognizer and the executable CASM template remain trusted.

The [private transfer rule](../adr/0033-private-transfers.md) checks the
data flow of a mirrored transfer batch, including its final observations.
A runtime funding check selects the constant-time calculation or the
original implementation. Even without metering, the rule preserves the
returned gas refund. The complete base proof lists external dictionary,
arena and squash conditions. `--reject-external` therefore refuses it.

For a wide product with a constant u64 factor the [narrow verifier](../adr/0024-narrow-product.md)
can reduce nine range checks to three. It checks both output limbs, including
the high limb that signals overflow. This optimization also starts from
the original unmetered lowering. The checker reconstructs every affected
range-check, stack access, branch and hint operand.

The [final CASM pass](../adr/0030-checked-superopt.md) checks loop
simplifications and combines adjacent stack reservations. It may also
run when there is no loop. This stage must preserve builtin usage and
cannot increase bytecode size in a bundle. To omit it, list the other rules
with `--rules` on both commands. `hc-opt rules` prints them.

In unmetered mode, omitting `--require-complete` permits a partial
certificate with unproved statements as assumptions. In both modes,
omitting `--require-rewrite` allows the driver to keep the original code,
including for programs with constant data segments or extended opcodes
that lack structured IR.

### Optimize a contract

The network compiles a contract from its Sierra, so the rules for contracts write Sierra that the
stock 2.22.0 class compiler accepts. [The guide](../guide/optimize.md#contracts-and-never-dearer) has a
complete example. Give the price of each entry point:

<!-- not run: it names a file of yours -->
```sh
hc optimize program.sierra.json --contract --entry-costs entries.json -o build/contract
hc verify build/contract --against program.sierra.json --contract --entry-costs entries.json
```

A Cairo program can take the place of the Sierra, without `--entry-costs`. Then the search also covers
[versions of the front end](../adr/0059-front-versions.md): inlining limits and the order of its passes.

A site is refused if it can cost more gas on some path, up to the point where the old program runs
out of gas. [Chapter 25](../spec/25-improvement.md) states the claim and that exception. The class
gets a new hash and new withdrawal thresholds.

[The results page](../spec/28-results.md) has the measured calls, the limits of the proof and the open work,
and [the measurements](../../bench/contracts/REPRICE.md) have the details. Most of the gain is in contracts with
much wide arithmetic. For many other classes, successful calls save nothing.

### The JSON report for a contract

`hc optimize --contract --json` and `hc verify --contract --json` print these fields, among others:

| Field | Meaning |
| --- | --- |
| `never_dearer` | The line `proved` of the text: `entries` are the function ids of the compared entry points, `until` says where the promise stops, and `theorem` names the theorem. With `--allow-dearer` it is `null`, and then nothing is promised. |
| `not_compared` | The entry points that are left out, if you gave Cairo source. For a class or a Sierra file it is `null`, because there the class or the price file lists the entry points. |
| `estimated_gas` | The old and the new estimate. It ranks versions. It is no measurement and predicts no call. |
| `words`, `statements` | The old and the new size, in words of CASM and in Sierra statements |
| `class` | Only from `hc verify`: the comparison with the file of `--class`. `equal` lists the parts that are equal, and `class_hash` is the hash of that file. Without `--class` it is `not compared`. Then the verdict is about the bundle only. |
| `rewrites` | How often each rule changed something |
| `result` | `optimized` or `unchanged` |

[What stands behind each claim](../spec/30-claims-of-commands.md) has the exact statements.

### Optimize metered code

The [metered route](../adr/0042-metered-compaction.md) keeps the Sierra
program and its charges. It requires complete lowering evidence, then
checks CASM stack scheduling and direct branch layout. This example compiles its
input with the pinned upstream compiler.

```sh
src=build/amm.sierra.json
costs=build/amm-costs.json
hc-oracle compile conformance/corpus/amm_swap/program.cairo -o "$src"
hc-oracle gas-costs "$src" -o "$costs"
hc optimize "$src" --sierra --preserve-gas --costs "$costs" \
  --require-rewrite -o build/amm
hc verify build/amm --against "$src" --sierra \
  --preserve-gas --costs "$costs" --require-rewrite
o2-run run "$src" --casm build/amm/output.ir.json --available-gas 448920
```

The example takes 2,984 VM steps compared with 3,116 upstream. Both runs
consume 384,120 gas and return the same data. Both panic given 448,919
gas. Always supply the trusted source and matching costs separately
when verifying. For constrained Sierra, pass the same `--entry-costs`
file to cost generation, optimization and replay. These are off-chain
outputs. This measurement gives no evidence of lower transaction fees.

Add `--compact-products` to both commands to try the
[alternative product verifier](../adr/0043-metered-products.md).
It uses six range checks per verification in place of nine and
requires a second complete lowering receipt for changed products.
Use `--compact-arithmetic` on both commands to combine that verifier with
[short singleton division](../adr/0044-metered-division.md). This keeps
all three range checks, with six instructions per eligible division.
The [contract suite](../../bench/contracts/README.md) compares step counts,
builtin use and VM effects on real class entry points.
