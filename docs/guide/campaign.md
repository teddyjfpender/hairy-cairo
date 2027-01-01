# Run an execution-guided campaign

Use `hc campaign` to explore a trusted Cairo workspace against stateful calls.
It leaves the checkout alone. The outputs are source patches, release Sierra
classes and local evidence. Stock CASM is measured for size and execution.
Nothing here deploys a class or modifies CASM.

## Start with a small example

Use Python 3.11+ on a POSIX host, Scarb 2.22.0, matching corelib and
`hc`, `hc-oracle`, `o2-run` on PATH. Install Z3 for arithmetic checks,
snforge 0.63.0 for discovery and `hc-check` for Sierra verification.
Rebuild the runner from this checkout for Keccak traces. See the
[benchmark notes](../../bench/contracts/CAMPAIGN.md) for commands.
The binary includes the Python orchestration code and uses the standard
library. Set `HC_PYTHON`, `HC_SCARB`, `HC_ORACLE`, `HC_Z3` or `O2_RUN` to
select binaries. Resolve Scarb dependencies before running. Build plugins
and tests run with your permissions. A temporary copy is **not a sandbox**.

From the repository root, generate independent expected values and try both
accumulators for five 43-bit fields crossing the 128-bit limb boundary.

```sh
work=$(mktemp -d)
python3 bench/contracts/campaign_cases.py "$work/packages"
cd "$work"
hc campaign run packages/lanes43 --class-name lanes43_Test \
  --scenario packages/lanes43-train.json --check packages/lanes43-check.json \
  --require-arithmetic --trials 2 --live -o search
hc campaign show search --interactive
sha=$(python3 -c 'import json; print(json.load(open("search/result.json"))["choices"]["fastest"])')
hc campaign audit packages/lanes43 "search/frontier/$sha"
```

## Start with Foundry

```sh
hc campaign discover packages/workspace --member vault \
  --class-name vault_Ledger --control -o discovered
hc campaign run packages/workspace --member vault --class-name vault_Ledger \
  --discovery discovered --quick -o vault-search
```

Use the workspace root with all local dependencies inside it.
Select a member when ambiguous. The artifact name is the filename before
`.contract_class.json`. Use `--test SUBSTRING` and `--holdout SUBSTRING` to
filter tests and reserve entire scenarios. Inspect `discovery.json` for
exclusions, origins, class digest and tool versions. Capture combines the
detailed display with saved traces. A scenario must replay on the unmodified
release artifact. Unsupported values, nested calls, caller overrides and
external dependencies can prevent capture. Always review exclusions and
supply missing [manual scenarios](../../bench/contracts/SCENARIOS.md).
`--control` separately substitutes the original class in Foundry and requires
zero gas deltas. Foundry and runner totals have different boundaries.

For tests with nested calls, multiple deployments or caller cheatcodes,
let Foundry execute the original test harness on each trial. Use trusted
workspaces only. This runs test code, including plugins and cheatcodes.

```sh
hc campaign discover cairo-clob --class-name clober_cairo_BookManager \
  --test book_manager::test_claim --foundry -o claims
hc campaign run cairo-clob --class-name clober_cairo_BookManager \
  --discovery claims --source src/utils/packed_felt252.cairo --trials 1 -o claim-search
```

This mode replaces the release artifact in a private workspace and repeats
the test with a fixed seed. It checks visible frames, nesting, results,
events and gas, including child calls. Totals count roots once. Deployment
addresses can depend on the substituted class hash. Constructors must match
in order, type and depth. Only typed addresses and caller/contract fields
are renamed bijectively. Raw felts stay exact. The original harness enforces
its own assertions. A display trace cannot establish all internal state
changes or reveal every cheatcode. Keep raw runner scenarios for storage
checks and independent expectations. Use separate campaigns for each backend.

Recorded results are observations of the original. For independent checks
supply `expect` and explicit panic status in scenarios. Repeat `--scenario`
to tune and `--check` to validate. A scenario starts with fresh state and
preserves call order within it. Duplicate call sequences across splits are
rejected. An absent validation set gives training evidence only.

## Compare against a previous winner

```sh
hc campaign compare previous.contract_class.json next.contract_class.json \
  --scenario trades.json --scenario rollback.json --report comparison.json
```

Use fresh output paths. The incumbent must satisfy the scenario expectations.
The candidate is observed independently. Check `effects_and_results_match`
and `non_regressing` separately. Exit status 1 with a completed report means
the interface changed, a call behaved differently or at least one call cost
more gas. A lower total cannot offset a dearer call. Scenario and call numbers
are zero-based in input order. Missing reports or execution errors are inconclusive.

For time series, keep the comparison JSON with each measured revision.
The `samples` array records every call in execution order, including ties.
Join by `inputs[scenario]` (the scenario digest) and zero-based `call`, since
the same entry may run several times against different states. Each sample
includes `entry`, `status`, `candidate_status`, `before`, `after`, and `delta`
(candidate minus incumbent gas). Check `call_match` before treating a
negative delta as a win. It checks the call under the selected effects
policy. Interface equality and the optional boundary gate remain separate
report-level checks. Older reports may omit `samples`.

Default comparison requires identical ordered effects. The experimental
`--storage-model` permits deletion of duplicate successful reads within an
uninterrupted sequence of successful reads on a successful call. Panic paths
remain strict. Replay covers only those inputs at their supplied gas budgets.
It cannot prove equivalence for other states or gas limits.

### Probe tight gas budgets

Add `--gas-boundaries` to `compare` to sample the first jointly successful
call per scenario, address, entry and vector. Both classes run from their
respective pre-call states. Probes cannot commit writes. The normal calls
run again and must reproduce both original measurements, including effects,
gas and steps. Any interference invalidates the report.

The sampler tries each observed charge and its neighbors, the integer
midpoint, the larger fixed entry charge and one above it. It deduplicates
budgets and stays within the supplied limit. A refund can put consumption
below the entry charge. The report counts excluded anchors in
`below_entry_floor`. The sampled budgets are not minimum safe gas limits.

The top-level behavior and gas fields cover the original workload. Inspect
`boundaries.counts` separately. A gained or lost success, a changed result
or effect sequence, or higher consumption on an otherwise matching call
fails the optional gate. Even a newly successful call can commit writes
where the original reverted. Each probe is classified once, with behavior
differences taking precedence over gas. The overall `passed` requires both
checks. A runner error or absence of any successful pair is inconclusive.

For campaigns with `--check`, a Sierra finalist also has to match its immediate
input class on held-out calls, with exact effects and no per-call gas increase.
Source-level read allowances never extend to the Sierra step.

## Choose a class

The search starts from the original. Limit eligible edits with repeatable
`--source src/path` and `--rule NAME`. Inspect `plan.json` for inferred
domains, source locations and replacements. `hc campaign catalog PACKAGE`
prints the underlying parser inventory. Use `--beam` for search breadth,
`--trials` for the source trial cap and `--seconds` for a soft admission
deadline. A running build, verification and validation can finish later.
`--quick` caps source trials at five.

The `fixed-xor-mask` rule proposes constant masks for short generator-table
loops. It looks for a fresh zero-based u32 counter, a literal bound of 2 to
8, and a conditional XOR selected by a shifted bit. The candidate keeps
table accesses conditional and in order. Review the shift implementation
and operand types before using it. The pattern assumes unsigned logical
right shift and ordinary bitwise operations. It does not resolve custom
operator semantics. Test every selector value, check code size and probe
low gas budgets. The catalog entry is a proposal, with no equivalence proof.

All observed calls, including setup and reverts, must match status, result,
context and ordered effects. Gas may never increase on an individual call.
Effects compare syscall charges while allowing different remaining gas.
The default objective sums every call. With `--weight make=2 --weight take=1`,
other entries have zero ranking weight and still undergo every check.
A missing weighted entry fails. Use `--max-words` for stock code and
`--max-bytes` for the serialized class. Neither measures deployment fees.

The frontier minimizes weighted gas, worst call, stock words, serialized
bytes and Sierra felts. Failed validation removes a candidate and exposes
previously dominated alternatives. The fastest choice minimizes weighted
gas, compact minimizes words, and balanced minimizes the sum of normalized
distances from the minimum on each axis. Ties use weighted gas, worst call,
words and the class digest. Inspect per-entry counts, panics, totals, sizes
and held-out results in `result.json`. The original can win.

## Evidence boundaries

* **Arithmetic.** The recognizer accepts bounded primitive patterns, including
  fixed-width projections, a local helper, equivalent loop tests and Q96
  multiplication. `split-quotient` recognizes a u256 divisor whose low
  limb is zero. The high limb must be a nonzero constant. It computes
  the quotient from the dividend's high limb alone. Qualified trait calls and a let-bound product are supported.
  Build the matching `hc-oracle` with `lowered-project`. The optimizer compares
  the selected compilation unit's reachable function graph to a closed
  reference, including types, blocks and resolved calls. Ambiguous matches
  fail. `--require-arithmetic` requires Z3 to discharge the extracted guards,
  bounds, masks and rounding obligations. `--require-lean` also checks a
  generated Lean theorem for a single supported kernel and saves
  `Kernel.lean`. This covers the extracted input domain and arithmetic panic
  semantics. For packed scans, fixed-point products and high-limb quotients, the gate
  additionally builds the full class twice with canonical operator bodies.
  Both builds must match their corresponding original and rewritten release
  artifacts byte for byte. See `lean.canonical_classes` in audit output.
  This reduces trust in recognizing alternate syntax. The checks still
  assume correct extraction, compiler lowering and sufficient
  gas. Omitted plugins block this proof. The cold fallback can require an
  extra gas withdrawal.
* **Storage.** The strict default preserves every syscall. `--storage-model`
  admits experimental getter, map forwarding, projection and bitmap edits.
  Only a duplicate successful read in a run of successful reads in the same
  frame with identical key, domain, value and charge may disappear. Every
  other effect is a barrier. Returns, panics and ordered external effects
  stay checked. Include state reads after reverts. A Lean audit checks
  an explicit deletion mask on each changed trace shape. The `directional`
  theorem requires the resulting actions to be a subsequence, preserves
  ordered barriers and implies exact trace equality on rollback.
  `filteredState` proves the corresponding state equality for any interpreter
  of the barriers. Python still encodes the measured effects as action IDs.
  The same file proves `ReadReuse.allPrograms` by induction for any finite
  program in the read model. It allows arbitrary continuations, deterministic
  read failures and opaque state transitions. Barriers invalidate the entire
  cache. Proving that a particular Cairo function implements the model is a
  separate obligation.
  New inputs, low-gas failures and gas observation remain open. Inspect
  `experimental_choices` separately from strict `choices`.
* **Sierra.** `--finish-sierra` optimizes the best training class once, repacks
  it and checks its receipt against the exact input class and all entries.
  Use `--sierra-finalists N` to check up to 16 distinct classes, starting
  with the fastest, compact and balanced choices before other frontier points.
  `--require-sierra` limits choices to this verified step and the original
  fallback. Check `verified_from` before interpreting the proof. It starts
  at the class built **after** applying the source edits. The receipt alone makes
  no claim about a source patch.

Each exported directory contains `source.patch`, `recipe.json` and
`class.contract_class.json`. Keep the corresponding `sierra/` directory.
`audit` regenerates the edits, rebuilds without cache, checks digests,
reruns arithmetic checks and replays any Sierra receipt. Re-run the recipe
with the original scenarios to repeat execution measurements.

Use Lean 4.37.1 on PATH or set `HC_LEAN` to its executable. Keep that
binary fixed for rechecks. An ordinary audit regenerates any attached kernel
proof and checks its exact bytes. For storage, repeat every original scenario
and validation input in order. Use a fresh proof directory.

```sh
hc campaign audit PACKAGE FRONTIER_DIR --scenario train.json --check check.json --prove evidence
hc campaign audit PACKAGE FRONTIER_DIR --scenario train.json --check check.json --recheck evidence
```

See the [proof experiments](../../bench/contracts/CAMPAIGN_PROOFS.md) for
combined kernel and Sierra checks, storage evidence and transfer trials.

## Inspect, interrupt and learn

Use `--live` for stderr updates. In another terminal run
`hc campaign show search --interactive` after the baseline is ready.
Enter a trial number for details, `r` to refresh or `q` to exit.
`show search --compare other` presents two runs. Use `--json` for machine
output or `--report PATH` for a fresh file. Trial records include the edited
sites, parent, reasons and replay arguments. Re-run with `--recipe` pointing
at a recipe or trial JSON. Add `--ablate` to test omissions and then group
nonessential edits. These marginal contributions depend on other edits.
Do not add them together.

Repeat a run with the same output and `--resume` to consume completed
checkpoints. Increase the trial or time budget if needed. Changed inputs
require a new directory. Use `--cache DIR` to share exact builds and
executions. Builds include workspace and dependency content, the Scarb
binary, profile and selected environment settings. Replays include the
tools, class and scenarios. Change caches for plugins with undeclared
inputs. Proofs are always rechecked. Keep cache and outputs private.

```sh
hc campaign cache shared
hc campaign cache shared --export hints.json
hc campaign cache another --import-hints hints.json
hc campaign cache another --keep-bytes 100000000
hc campaign cache another --clear-hints
```

`--learn` records local outcomes and ranks matching rule, shape and Scarb
version combinations. A hint can change trial order only. Gas wins receive
more weight than size-only wins. Exports include rule, shape, version and
outcome plus a five-digit profile for newly measured sites. The first
digit is the edit count's bit length capped at four. The next four bits
indicate bit operations, division or remainder, storage-like methods and
loops. These are syntax hints only. Similar sites get more weight within
the same rule, domain and compiler version. Older hints remain usable.
Review exports before sharing. Exact source and measurements stay local.

Use `run --cache-limit-bytes N` for incremental eviction of the oldest
compressed builds and replays at startup and after each insertion. The
limit applies to the selected cache, including any previously saved builds.
Use a separate cache when needed. A zero limit disables payload retention.
The result includes the configured cap and cache usage. Cleanup limits compressed build and
execution records, excluding hints, SQLite overhead and campaign artifacts.

## Track a chain of class comparisons

Run comparisons with the same scenarios in the same order, then supply
their reports chronologically. No Cairo execution is needed for this step.

```sh
hc campaign series a-to-b.json b-to-c.json --report series.json
```

Plot `points[].gas` against the ordered class hashes. Index each point's
`calls` array with the corresponding `sites` entry (scenario, call index,
entry name, status). Deltas and cheaper/dearer counts use the first class
as the baseline. This command requires per-call samples, matching interfaces
and behavior, identical scenario digests and policies, and continuity of
class descriptors and observed gas. A costlier intermediate revision can
appear in a series. Check `step_passed` on each point and `boundary_passed`
(null when unmeasured). A successful export only indicates that the reports
could be joined. It does not authenticate reports or establish end-to-end
gas-boundary agreement. Compare the first and last class directly for that.
