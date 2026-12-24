# Feature completeness since the last review

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

> Historical review of commit `310dc2b` and the uncommitted changes at the time of the review. Subsequent work on `upgrade/cairo-2.22` has superseded some findings.

18 December 2026 · [Original baseline](../completeness-baseline.md) · [Release criteria](../../spec/16-feature-completeness.md)

**The native front end has closed four concrete bugs. Tight-budget parity has improved more than Sierra reproducibility. All three implementations still have open release conditions.** The compiler gains are on `upgrade/cairo-2.22`. The one new commit on `main`, `fe53f9f`, fixes the old proof-scope test. All four original source failures still reproduce there. The rerun on main rejected 923 altered claims across 100 programs and 67 scope IDs.

## Comparable runs

| Measure | Last review on 2.19.6 | Committed upgrade | Work in progress |
| --- | ---: | ---: | ---: |
| Original valid source examples returning expected results in both CLIs | 0/4 | 4/4 | 4/4 |
| Ordinary status and returned or panic data | 213/213 | 213/213 | 213/213 |
| Complete Sierra → CASM lowerings | 213/213 | 213/213 | 213/213 |
| Metered corpus matching gas and transition probes | 36/55 | 46/55 | 48/55 |
| Sierra matching after declaration ID renumbering | 98/213 | 101/213 | 109/213 |
| Identical VM resources on all samples for a case | 134/213 | 150/213 | 153/213 |
| Raw Sierra file equality | 0/213 | 0/213 | 0/213 |

The upgrade counts hold separately on **both 2.19.6 and 2.22.0**. Only 2.19.6 has a like-for-like prior native baseline. Reference hashes agree for every executable 2.19.6 case across the runs. A case is a program in one gas mode. There are 100 metered corpus cases, 99 executable unmetered cases and seven workloads in each mode. The expected unmetered refusal is tracked separately. Gas equality covers the 55 metered corpus cases that expose counters. Raw equality is informational. The compatibility gate allows declaration ID renumbering and preserves debug names.

The original baseline was `902d1b1` on main, with a separate ecosystem snapshot at `83ffc70`. The upgrade advanced 24 commits to `310dc2b`. I rebuilt the committed Haskell and Rust compilers at `dc855ee`. The subsequent commit changed only two Lean checker files. I rebuilt that checker at `310dc2b` and replayed the same 426 triples against it. The in-progress results use frozen local binaries and are provisional. I captured the binaries for the final native runs at 18:07 UTC on 18 December, on top of `310dc2b`. The focused project, mutation, inventory and simulation suites used earlier worktree snapshots based on `dc855ee` from the same review. The two sets of results have separate binary hashes.

[Summary CSV](scorecard.csv) · [Every executable case](executable-cases.csv) · [Every gas case](gas.csv) · [Binary hashes](evidence/binaries.json)

## What changed by implementation

| Area | Evidence since the previous review | What still blocks completion |
| --- | --- | --- |
| Haskell, HS-1 and HS-2 | Reverse word append, byte iteration, collection and a feature-enabled coupon project now return 99, 294, 2 and 42 respectively through both CLIs. Both versions pass all 49 coupon cases. The branch adds Core and Lowered lint checks. All 107 front-end unit tests passed. | Both CLIs reject the iterator field example below. Three of the four original programs still have different Sierra. The new API inventory links verified examples to 11 of 4,022 entries on 2.19.6 and 13 of 4,024 on 2.22.0. The 4,011 unlinked entries on each profile are untested by this inventory. Other tests may exercise them. |
| Haskell, HS-3 and HS-4 | The commit fixes 10 of the 19 original tight-budget differences and the unmetered Sierra drift for `felt_div`, `shifts_pow2` and `u256_divmod`. First-difference reports now identify mismatched declarations and statements. | 104 normalized Sierra cases still differ in the in-progress run. Prioritize the gas witnesses below, then the 72 cases where type declarations are the first difference. Another 25 differ first in libfunc declarations and seven first differ in statements. |
| Haskell and Lean, HS-5 and LN-3 | The commit exports placed Lowered IR and a witness. The in-progress Lean checker verified 201 executable cases per profile and rejected 281 mutations per profile in its focused suite. Separate checks matched the exact Sierra digest across both lowering stages for all 213 cases per profile. The combined driver passed four receipt pairs and 104 negative controls. | The evidence begins at placed Lowered IR. It leaves the source front end and earlier transformations outside that proof. External contracts and the restricted allowlist still matter. Five programs per profile fall outside the restricted set. |
| Rust, RS-1 to RS-5 | The branch pins offline Scarb metadata. The in-progress driver built and replayed three project configurations per profile, matched normalized reference Sierra and same-input CASM, and passed 10 refusal tests per profile. | Native contract class and ABI packaging, editor behavior, installed toolchain and compile-time qualification still need release evidence. Rust shares the Haskell source front end. RS-5 is optional for the production role. |
| Lean, LN-1 and LN-2 | The metered registry suite passed 200 controls and 3,029 expected rejections. The two historical unpriced observations are tracked separately. The schema suite passed 4 controls, 68 rejections and 48 parse failures. The new checker passed its unit tests and axiom audit. | Restore the strict gates below. The bounded simulator compared 69 generated and 1/100 pinned programs on 2.19.6, and 71 generated and 1/100 pinned programs on 2.22.0, across Lean, the upstream simulator and the VM. The remaining pinned programs lack a full three-way comparison. |
| Shared work, X-1 to X-3, LN-4 and LN-5 | The branch adds metered optimizations, paid-tail replay and checker indexing. There are new tools for recording coverage and measuring checker size. | A full release still needs the coverage inventory, specialization and optimization evidence, calibrated costs and lower bounds, and measured scaling. The per-libfunc `cost.json` and `lower_bound.json` files were unchanged between `83ffc70` and `310dc2b`. This review did not repeat all optimizer or ecosystem benchmarks. |

## Remaining gas differences

These are starting budgets where the observed status or data differed. An edge is the observed transition to the ordinary result. It need not be a global minimum. A lower charge can also change behavior. Each row comes from the in-progress run, using `conformance/corpus/<case>/program.cairo` or its versioned counterpart.

| Case | 2.19.6 native | Reference | Test at | 2.22.0 native | Reference | Test at |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `account_multisig` | 227,151 | 227,681 | 227,151 | 227,151 | 227,681 | 227,151 |
| `bytes31_ops` | 326,490 | 327,560 | 326,490 | 326,490 | 327,560 | 326,490 |
| `multicall_calldata` | 62,230 | 61,630 | 61,630 | 62,230 | 61,630 | 61,630 |
| `panic_message` | 102,340 | 76,220 | 76,220 | 110,780 | 79,240 | 79,240 |
| `serde_roundtrip` | 66,820 | 60,070 | 60,070 | 66,820 | 60,070 | 60,070 |
| `sha512_block` | 5,279,785 | 5,281,165 | 5,279,785 | 5,280,385 | 5,279,565 | 5,279,565 |
| `tx_nonce_hash` | 187,193 | 187,403 | 187,193 | 187,193 | 187,403 | 187,193 |

The committed run also differs on `keccak_u256` and `sha256_words`. Its regression checks flag `keccak_u256`. The in-progress build passes the 2.19.6 gas regression checks and fails both gas checks on `panic_message` on 2.22.0. At 79,240 gas the [reference enters and panics with data](evidence/wip-2.22.0/panic-upstream.json). The [native build cannot enter the function](evidence/wip-2.22.0/panic-native.txt). The native transition occurs at 110,780 gas, a difference of 31,540.

## Why the release gates are still red

1. The committed Lean warnings-as-errors build fails on 22 missing documentation warnings in `Opt/PaidTail.lean` and `Verify/FalconAccount.lean`. The ordinary build succeeds. The latest committed axiom audit checked 9,782 theorems and 8,819 definitions.
2. The committed upgrade rejects the altered certificate in `omit inversion obligation 10` under `OBL-CERT-SHAPE`. The test expects `OBL-GLUE-HINT`. Keep separate controls for malformed structure and a well-formed missing obligation.
3. The ByteArray suite expects upstream to reject `reject_private_cursor` in both modes. Both upstream compilers accept the program. The native CLIs reject it with E2059. Reconcile visibility with the pinned compiler settings, then update the regression fixture.
4. The in-progress native test puts `-o` last for unmetered `boxed_enum_gas`. This triggers CLI usage exit 2. Putting `-o` immediately after the source produces the expected disabled-gas rejection, exit 1, on each profile with no output. The strict run therefore remains red even though all 213 executable cases pass.

```cairo
fn main() { let t: ByteArray = ""; let _ = t.into_iter().inner; }
```

## Evidence and scope

The [evidence directory](evidence/) preserves the binary digests, metering reports, transition reports and panic reproducer from this review. The scripts were run from isolated copies. The 2.22 coupon project uses the version-specific `#[allow(extern_outside_corelib)]` attribute on the two explicit extern declarations. The simulator was rerun with a freshly rebuilt 2.19.6 oracle after an earlier binary gave stale results. The full `make check` gate was not certified by these targeted runs.

For a repeat of the measured native checks, follow the [baseline setup](../completeness-baseline.md#reproduction), materialize the upgrade corpus and select the corresponding oracle and runner for each profile. Use a dedicated output directory per profile. The in-progress scripts and binaries may change before commit.

```sh
python3 -I tools/check_native.py "$oracle" "$hc" "$hs" "$checker" "$runner" \
  --target-cairo "$version" --strict --gas-boundaries --jobs 3 \
  --work "$out/native-programs" --report "$out/native.json"
python3 -I bench/portfolio/gas.py "$out/native.json" --out "$out/gas.json"
python3 -I tools/check_budgets.py "$runner" "$out/native.json" "$out/native-programs" \
  --target-cairo "$version" --jobs 3 --out "$out/transitions.json"
```

Inspect the strict return code separately from the emitted report. Inspect the [gas](gas.csv) and [case](executable-cases.csv) data together. A complete lowering gives evidence for a particular Sierra input and its declared assumptions. It cannot establish general source equivalence.
