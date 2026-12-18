# Feature completeness baseline

Evidence for [chapter 16](../spec/16-feature-completeness.md) at `902d1b1`
with Cairo **2.19.6**. The [commands below](#reproduction) regenerate these
results. The separate [upgrade snapshot](#upgrade-snapshot) uses a different
target. The full `make conform` run stopped at the [proof-scope test](#lean-checks).
The independent runs below do not constitute a passing full gate.

## Results by stage

| Stage | Observed result | Implication |
| --- | --- | --- |
| Pinned Sierra → CASM | 100/100 matched across Haskell, Rust and the oracle, including text/JSON and certificate checks | Preserve the baseline while expanding the input space. |
| Pinned registry certificates | 100/100 complete, 0 of 26,612 statements unproved, 688 gas amounts matched | 37 programs require at least one external contract. |
| Upstream Starknet fixtures with entry budgets | 17/17 complete | These inputs already contain Sierra. Keep native class generation separate. |
| Ordinary native execution | 100/100 metered and 99/99 executable unmetered corpus cases matched | Both rejected unmetered `boxed_enum_gas`, which requires metering. |
| Native lowerings | 213/213 complete, including 7 runtime workloads in each mode | `--require complete` passes across the readiness inventory. |
| Native Sierra after declaration renumbering | 44/100 metered, 40/99 unmetered, 14/14 workload cases | 98/213 match in total. `--require sierra` fails on 115 cases. |
| Metered corpus with visible counters | 36/55 matched spend and transition probes | `--require gas` fails. See the 19 witnesses below. |
| Syntax | 165/165 corelib files, 237/237 upstream parser fixtures and 4,409/4,409 mutations matched | Preserve AST, source span and rejection checks as the semantic coverage expands. |
| Generated Cairo with seed 21906 | 241 cases, 2,416 VM comparisons including 477 panics, 72 negative checks passed | This tests source behavior. D-GEN also needs independently generated Sierra. |
| Native projects | 576/576 matched in both gas modes, with 266 execution cases, 309 diagnostics and 1 mode-dependent case | The source reproducers below extend this suite. |
| Pinned Scarb workspace | 19 upstream modules, 42 VM comparisons, 4 complete lowerings and 24 expected refusals | Metadata and source loading work on these fixtures. |

### Where Sierra first differs

These counts use [the comparison policy](../../tools/check_native.py) with
debug names preserved. Compare sections in the order shown. This identifies
the first difference for triage. It does not establish its cause.

| Mode | Types | Libfunc declarations | Statements | Functions | Match |
| --- | ---: | ---: | ---: | ---: | ---: |
| Metered | 46 | 9 | 1 | 0 | 44 |
| Unmetered | 51 | 7 | 1 | 0 | 40 |

In both modes, only `bitwise_u256` first differs in the statements.
`felt_div`, `shifts_pow2` and `u256_divmod` differ only when unmetered.
Use `readiness.json` under `issues.sierra_difference` for the full list.

## Gas backlog

For HS-3, use each `conformance/corpus/<case>/program.cairo` with no
arguments. The second and third columns give an **observed transition**
to the ordinary status and return or panic data on each path. The last
column is one identical starting budget at which the two executions
disagreed in status or data. These edges need not be global minima.
A program can inspect its gas and behave non-monotonically.

| Case | Native edge | Reference edge | Reproduce at |
| --- | ---: | ---: | ---: |
| `account_multisig` | 225501 | 227681 | 225501 |
| `amm_swap` | 407630 | 448920 | 407630 |
| `byte_array` | 212470 | 212670 | 212470 |
| `bytes31_ops` | 320090 | 327560 | 320090 |
| `enum_payloads` | 26440 | 27700 | 26440 |
| `erc20_allowance` | 260464 | 260564 | 260464 |
| `erc20_supply_u256` | 64350 | 62790 | 62790 |
| `felt_compare` | 36750 | 37610 | 36750 |
| `insertion_sort` | 197900 | 191570 | 191570 |
| `keccak_u256` | 262352 | 265482 | 262352 |
| `multicall_calldata` | 77140 | 61630 | 61630 |
| `nested_arrays` | 88890 | 82860 | 82860 |
| `panic_message` | 86520 | 76220 | 76220 |
| `serde_roundtrip` | 83900 | 60070 | 60070 |
| `sha256_words` | 1806246 | 1801656 | 1801656 |
| `sha512_block` | 5019445 | 5281165 | 5019444 |
| `span_slice` | 23700 | 28210 | 23700 |
| `tx_nonce_hash` | 186573 | 187403 | 186573 |
| `u256_checked_math` | 231000 | 243060 | 231000 |

At 212470 gas, native `byte_array` returned 13130 and the reference
panicked. The older [compatibility report](BREADTH-status.md) measured a
different revision. Probing around final spend alone misses differences
at withdrawal. After [regenerating the native inputs](#source-gas-and-optimizer),
replay this pair directly.

```sh
"$runner" run "$out/native-programs/metered/corpus/byte_array/native.json" --available-gas 212470
"$runner" run conformance/corpus/byte_array/program.sierra.json --available-gas 212470
```

## Native source reproducers

These are valid upstream programs. Both native CLIs refused each one.
Both backends compiled the reference Sierra and all four strict
metered checks produced complete Lean receipts. The reproducer commands
below also let you repeat the test with the indexed corelib.

| Test | Reference value | Current native result | First fix |
| --- | ---: | --- | --- |
| `word` | 99 | `FE-SEM-0`, exit 3 | Resolve and lower `append_word_rev`. |
| `iter` | 294 | `FE-SEM-1`, exit 1, missing `IntoIterator` | Iterate the bytes including the pending word. |
| `collect` | 2 | `FE-SEM-1`, exit 1, inferred an array | Select the collection impl from the expected `ByteArray` type. |
| `coupons` | 42 | `FE-SEM-0`, exit 3, unresolved `Coupon` | Resolve the function-specific type and `__coupon__` argument when the project enables coupons. |

## Libfunc coverage

The pinned reference Sierra invokes **282** generic IDs. Only **278**
belong to the target's **282** entries in `all.json`. The corpus also invokes
`cheatcode`, `get_available_gas`, `get_unspent_gas` and `print` outside
that list. The direct Sierra suite supplies `coupon_buy`, `coupon_call`,
`coupon_refund`, `u96_limbs_less_than_guarantee_verify_v2` and the
out-of-list `dummy_function_call`. Together the suites exercise **287/287**
generic IDs at compile time. A call can sit on an unexecuted branch.
All 287 catalogue entries say `certified` for the specializations described
in their notes. See [the catalogue policy](../../libfuncs/README.md).

The **native metered** corpus invokes 279 IDs, of which 275 are on the
allowlist. The native compiler emits the v2 verifier for `circuit_failure`,
`circuit_inverse`, `circuit_modmul` and `circuit_shared`. Their pinned
Sierra uses `u96_guarantee_verify`, `u96_limbs_less_than_guarantee_verify`
and `u96_single_limb_less_than_guarantee_verify`. The reference also emits
`bounded_int_constrain` in `i128_math`, `i8_math` and `panic_message`.
These are concrete lowering differences to inspect in HS-4. The new
`coupons` reproducer reaches all three coupon IDs through the reference
source compiler and is outside the pinned corpus.

## Optimization

The readiness suite replays 22 unmetered builds and runs 104 VM comparisons.
The separate full run replayed **212 builds** with 276 VM comparisons.
All recorded base and intermediate lowerings were complete. Of the 212,
82 applied a rewrite, 106 had structured IR with no rewrite and 24 had
no structured IR. The latter keep the base artifact and skip the final
IR execution check in this suite.

For both front ends, that last group consists of `blake_blocks`,
`blake_guarantees`, `boxes_spans`, `circuit_failure`, `circuit_inverse`,
`circuit_modmul`, `circuit_shared`, `nullable_box`, `qm31_ops`,
`sha256_words`, `sha512_block` and `sn_cheatcode`. The catalogue still
marks all 287 costs and all 287 lower bounds `UNMEASURED`.

## Lean checks

The axiom audit and Lean test suite passed. The blocking case in
[`check_proof_scopes.py`](../../tools/check_proof_scopes.py) is
`tuple helper wrong pair type`. It was **rejected** with exit 1 for
`OBL-GLUE-ENTRY` instead of the expected `OBL-GLUE-HINT`. The test exits
before the rest of the suite runs.

A separate replay of 1,590 Sierra → CASM recipes accepted all 100 genuine
triples and rejected every one of the 1,441 edits to claimed sites.
Of 149 edits at unclaimed sites, 147 were rejected and 2 gas edits were
accepted. The [partial certificate policy](../../conformance/forgeries/README.md)
leaves those sites as assumptions. Re-test these edits against complete
metered registry claims in LN-1. The recipe runner's successful exit
does not demonstrate full class coverage.

## Upgrade snapshot

At `83ffc70` on `upgrade/cairo-2.22`, the recorded Cairo **2.22.0**
ecosystem evidence has **741 complete metered receipts** for 741 matched
inputs out of 743 distinct inputs. Two inputs have paired offset refusals.
Of the 741, 693 use external scopes. The saved report on `902d1b1` has
565 receipts for the same input inventory. The report validates saved
results on existing class inputs. It does not rerun the branch's compilers
or compare native Cairo source emission.

Reuse the dual-profile suites, reachable frame analysis, native project
work, contract sequence tests and metered optimization stages. Re-run
the baseline separately for each profile after integration. Do not
transfer the 2.19.6 counts to 2.22.0.

## Reproduction

Run from the repository root at `902d1b1` after `make setup`. Use one
shell for the blocks you select. Setup uses a fresh temporary directory.
The backend block writes `proof-gaps.json` for the source and readiness
block. The other suites can run independently after setup.

### Setup

```sh
set -eu
out=$(mktemp -d)
echo "$out"
bin=rs/target/release
hc="$PWD/$bin/hc"
oracle="$PWD/$bin/hc-oracle"
checker="$PWD/checker/.lake/build/bin/hc-check"
runner="$PWD/build/runners/release/o2-run"
unset HC_CORELIB HC_SCARB_METADATA
make hs rs lean runners check-corelib
make audit-axioms test-lean
hc_haskell_binary() { (cd hs && cabal list-bin --offline "$1"); }
hs=$(hc_haskell_binary hc-hs)
export HC_HS="$hs"
```

### Backend and strict receipts

```sh
"$bin/hc-conform" verify --corpus conformance/corpus
"$bin/hc-conform" differential --corpus conformance/corpus \
  --rust "$hc" --haskell "$hs" --checker "$checker" \
  --scratch "$out/differential" --expect conformance/expected-support.json
python3 -I tools/check_sierra.py "$oracle" "$hc" "$hs" "$checker"
python3 -I tools/check_gas.py "$oracle" "$hc" "$hs" "$checker" \
  --check-driver --report "$out/proof-gaps.json"
python3 -I bench/backend/run.py --upstream-fixtures --rounds 1 \
  --export-dir "$out/classes"
python3 -I tools/check_entry_costs.py --contracts "$out/classes" \
  --oracle "$oracle" --rust "$hc" --hs "$hs"
python3 -I tools/check_entry_proofs.py --contracts "$out/classes" \
  --oracle "$oracle" --rust "$hc" --hs "$hs" --checker "$checker"
```

### Source, gas and optimizer

Keep the full optimizer report separate. The readiness tool validates
the exact quick-suite inventory.

```sh
python3 -I tools/check_native.py "$oracle" "$hc" "$hs" "$checker" "$runner" \
  --strict --floor conformance/native-floor.json --gas-boundaries \
  --work "$out/native-programs" --report "$out/native.json"
python3 -I tools/check_compare.py "$oracle" "$hc" "$hs" \
  "$out/native.json" "$out/native-programs" --full
python3 -I bench/portfolio/gas.py "$out/native.json" \
  --floor bench/portfolio/results/gas.json --out "$out/gas.json"
python3 -I tools/check_budgets.py "$runner" "$out/native.json" "$out/native-programs" \
  --floor bench/portfolio/results/transitions.json --out "$out/transitions.json"
run_optimized_checks() {
  python3 -I tools/check_optimized.py "$hc" "$oracle" "$hs" "$checker" "$runner" \
    "$(hc_haskell_binary hc-opt:exe:hc-opt)" "$(hc_haskell_binary hc-o2)" "$(hc_haskell_binary hc-power)" \
    "$(hc_haskell_binary hc-unroll)" "$(hc_haskell_binary hc-fold)" "$(hc_haskell_binary hc-product)" \
    "$(hc_haskell_binary hc-superopt)" "$@"
}
run_optimized_checks --report "$out/optimized.json"
python3 -I tools/check_readiness.py --work "$out" --write --require complete
run_optimized_checks --full --report "$out/optimized-full.json"
```

### Project, generated and negative suites

```sh
python3 -I tools/check_syntax.py "$bin/hc-parse-dump" "$(hc_haskell_binary hc-syntax)"
python3 -I tools/check_starknet.py "$(hc_haskell_binary hc-syntax)" \
  --hs "$hs" --oracle "$oracle"
python3 -I tools/check_scarb.py "$oracle" "$hc" "$hs" "$checker" --jobs 2
python3 -I tools/check_native_generated.py --oracle "$oracle" --hs "$hs" --rust "$hc" --jobs 3
python3 -I tools/check_projects.py "$oracle" "$hs" --jobs 3
"$bin/hc-conform" forgeries --checker "$checker" --scratch "$out/forgeries" \
  --recipes conformance/forgeries/sierra-casm --corpus conformance/corpus
```

### Reproduce the native source failures

The loop prints the oracle result and the native refusal or execution for
each CLI. Repeat in a fresh directory with `HC_CORELIB` set to the pinned
`corelib/src` for the indexed path.

```sh
cat > "$out/word.cairo" <<'CAIRO'
fn main() -> u8 {
    let mut text: ByteArray = "";
    text.append_word_rev('abc', 3);
    text.at(0).unwrap()
}
CAIRO
cat > "$out/iter.cairo" <<'CAIRO'
fn main() -> u32 {
    let text: ByteArray = "abc";
    let mut sum = 0_u32;
    for b in text { sum += b.into(); };
    sum
}
CAIRO
cat > "$out/collect.cairo" <<'CAIRO'
fn main() -> u32 {
    let a = array![10_u8, 12];
    let text: ByteArray = a.into_iter().collect();
    text.len()
}
CAIRO
mkdir -p "$out/coupons/src"
cat > "$out/coupons/cairo_project.toml" <<'TOML'
[crate_roots]
meter = "src"
[config.global]
edition = "2024_07"
[config.global.experimental_features]
negative_impls = false
associated_item_constraints = false
coupons = true
user_defined_inline_macros = false
repr_ptrs = false
TOML
cat > "$out/coupons/src/lib.cairo" <<'CAIRO'
extern fn coupon_buy<T>() -> T nopanic;
extern fn coupon_refund<T>(c: T) nopanic;

#[inline(never)]
fn increment(x: felt252) -> felt252 { x + 1 }

fn main() -> felt252 {
    let unused: increment::Coupon = coupon_buy();
    coupon_refund(unused);
    let ticket: increment::Coupon = coupon_buy();
    increment(41, __coupon__: ticket)
}
CAIRO
export HC_CHECK="$checker"
for name in word iter collect coupons; do
  src="$out/$name.cairo"
  if [ "$name" = coupons ]; then src="$out/coupons"; fi
  "$oracle" compile "$src" -o "$out/$name.ref.json"
  "$oracle" run "$out/$name.ref.json"
  "$oracle" gas-costs "$out/$name.ref.json" -o "$out/$name.costs.json"
  "$hc" compile-sierra "$out/$name.ref.json" -o "$out/$name.casm.json" \
    --require-complete --costs "$out/$name.costs.json" --receipt "$out/$name.receipt.json"
  for cli in "$hs" "$hc"; do
    base="$out/$name.$(basename "$cli")"
    if HC_ORACLE=/unavailable "$cli" compile-cairo "$src" -o "$base.json" --frontend native; then
      "$oracle" run "$base.json"
    else
      code=$?
      echo "$name $(basename "$cli") refused with exit $code"
    fi
  done
done
```

### Extract the inventories and witnesses

Use the same `out` from the source run. This reads the pinned allowlist
from Cargo's registry cache and uses the existing comparison function.

```sh
python3 -I - "$out" <<'PY'
from pathlib import Path
from collections import Counter
import json, os, sys, tomllib
sys.path.insert(0, "tools")
from check_native import canonical
from check_sierra import CORPUS, invoked

out = Path(sys.argv[1])
def read(p):
    return json.loads(p.read_bytes())

registry = Path(os.getenv("CARGO_HOME", Path.home() / ".cargo")) / "registry/src"
pin = "*/cairo-lang-starknet-classes-2.19.6/src/allowed_libfuncs_lists/all.json"
allowed = set(read(next(registry.glob(pin)))["allowed_libfuncs"])
seen = set().union(*(invoked(read(p)) for p in CORPUS.glob("*/program.sierra.json")))
print("allowed, seen, both", len(allowed), len(seen), len(allowed & seen))
print("missing", sorted(allowed - seen), "outside", sorted(seen - allowed))
native = {p.parent.name: invoked(read(p))
          for p in (out / "native-programs/metered/corpus").glob("*/native.json")}
new = set().union(*native.values())
print("native metered, allowed", len(new), len(allowed & new))
for name, calls in sorted(native.items()):
    ref = invoked(read(CORPUS / name / "program.sierra.json"))
    if (ref - new) or (calls - seen):
        print(name, "only pinned", sorted(ref - new), "only native", sorted(calls - seen))
catalog = Path("libfuncs")
print(Counter(tomllib.loads(p.read_text())["status"] for p in catalog.glob("*/libfunc.toml")))
for kind in ("cost", "lower_bound"):
    print(kind, Counter(read(p)["status"] for p in catalog.glob(f"*/{kind}.json")))

rows = read(out / "native.json")
for mode in ("metered", "unmetered"):
    first = Counter()
    for name, item in rows.items():
        if not name.startswith("corpus/") or item[mode]["status"] != "pass":
            continue
        root = out / "native-programs" / mode / name
        ref = Path("conformance") / name / "program.sierra.json" if mode == "metered" else root / "base.json"
        a, b = [canonical(read(p), True, keep_names=True) for p in (root / "native.json", ref)]
        sections = ("type_declarations", "libfunc_declarations", "statements", "funcs")
        key = next((k for k in sections if a[k] != b[k]), "match")
        first[key] += 1
        if key == "statements":
            print("statements first", mode, name)
    print(mode, first)
print("unmetered only", [n for n, r in rows.items()
      if r["metered"]["renumbered"] and r["unmetered"].get("renumbered") is False])
for name, r in sorted(read(out / "transitions.json").items()):
    if r["changed_status_or_values"]:
        print(name, r["native"], r["reference"], r["changed_status_or_values"][0])
for path in ("optimized.json", "optimized-full.json"):
    builds = read(out / path)
    print(path, len(builds), "VM comparisons", sum(len(r.get("samples", [])) for r in builds.values()))
    print(Counter((r["structured"], bool(r["rewrites"])) for r in builds.values()))
    print("partial", sum("partial" in r["lowering"].values() for r in builds.values()))
    print("no IR", sorted(k for k, r in builds.items() if not r["structured"]))
PY
```

### Inspect saved upgrade evidence

This optional block requires the local upgrade commit. It reads a Git
archive in the temporary directory and leaves the checkout untouched.

```sh
python3 -I bench/ecosystem/report.py
mkdir "$out/upgrade"
git archive 83ffc70 bench/ecosystem | tar -xf - -C "$out/upgrade"
python3 -I "$out/upgrade/bench/ecosystem/report.py"
python3 -I - "$out/upgrade/bench/ecosystem/receipts.jsonl" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    print(sum(any(k.startswith("external_") for k in json.loads(line)["proof_scopes"]) for line in f))
PY
git log --oneline 902d1b1..83ffc70
```

### Reproduce the red gates

Run each command independently. Each exits nonzero on this snapshot.
The final command repeats the failing proof-scope test inside conformance.

```sh
python3 -I tools/check_readiness.py --work "$out" --require all
```

```sh
python3 -I tools/check_proof_scopes.py "$oracle" "$checker" "$hc" "$hs"
```

```sh
mkdir -p "$out/conform"
make conform SCRATCH="$out/conform"
```
