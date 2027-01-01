# Execution-guided Sierra search on SLH-DSA

[sierra_search.py](sierra_search.py) tries one more Sierra rule at a time. Every trial starts from the original contract and the currently selected set of rules. A rejected rule drops out of the next trial. Search order matters. The driver never optimizes CASM or takes a replacement CASM file.

A trial repacks the proposed Sierra with the original interface and runs `hc verify --contract --class` against the original. It requires the never-dearer comparison for every entry point, up to exhaustion of the original gas. This is a value-level Sierra claim under the checker's assumptions. It does not certify the signature algorithm or prove termination.

Foundry then executes both versions via `hc gas diff --run --replace`. The driver checks the test class against the original ignoring debug information. Use a clean build directory and give it the integration test artifact from this package. The runs must agree on the test identities, starting gas costs, profile and prices. Each call must succeed without a gas regression. The target is ranked by total gas over a fixed number of calls, then maximum observed gas, then Sierra program length in felts. The minimum mean saving is relative to the original. The original stays selected if nothing qualifies. Missing evidence aborts the run.

This is a bounded search over existing passes. The gas measurements guide selection between passes. The internal optimizer still uses its static estimate within each trial. Search and evaluation use different keys. Neither local set is the campaign's private workload.

## Reproduce

Use the [provably.fast SLH-DSA campaign](https://postquantum.provably.fast/slhdsa) at provably.fast commit `6a5b4ab13a282179d54c2dac0a2e03e1be632729`. Set SEASON to its absolute `research/slhdsa` path. Use Scarb 2.18.0, snforge 0.59.0, universal-sierra-compiler 2.9.1 and the hairy-cairo tools on PATH. The local experiment used hairy-cairo release commit `9e254d314c840b666c0b8250402b684308e3eb54` with the 2.22.0 checker profile. Foundry measurements used the campaign toolchain. Only run builds of sources you trust.

From the hairy-cairo repository root, use a fresh work directory. The first step fetches the upstream OpenZeppelin history. The published patch is odinfree's record in the board snapshot, building on earlier work by binharold and odinfree.

```sh
set -eu
tools="$PWD/bench/contracts"
work="$(mktemp -d)"
cd "$work"
python3 "$SEASON/scripts/baseline.py" --bundle baseline.bundle
git clone -b slh-dsa-128s-baseline baseline.bundle source
test "$(git -C source rev-parse HEAD)" = 7ab3ce3d3a68894fbcc95a1496671651ecdf93ca
curl -fsSL https://postquantum.provably.fast/api/participation/slhdsa/jobs/sj_747d11662a4a47828ffc1db636ad8b88/patch -o record.patch
echo '3d83cdc1227cb90fed8c5d68e4e30dc7c12ee77af3c30238613a20d27b7249af  record.patch' | shasum -a 256 -c -
git -C source apply ../record.patch
(cd source && scarb build -p pq_accounts)
base="$work/source/target/dev/pq_accounts_SlhDsa128sAccount.contract_class.json"
for split in public evaluation
do
    git clone source "$split"
    git -C "$split" apply ../record.patch
    pkg="$split/pq-accounts/contracts"
    mkdir -p "$pkg/tests"
    printf '\n[dev-dependencies]\nsnforge_std.workspace = true\n' >> "$pkg/Scarb.toml"
    printf '\n[profile.dev.cairo]\nunstable-add-statements-code-locations-debug-info = true\n' >> "$split/Scarb.toml"
    PYTHONPATH="$SEASON/evaluator" python3 "$tools/slh_dsa_cases.py" "$split" > "$pkg/tests/cases.cairo"
done
python3 -I "$tools/sierra_search.py" "$base" public/pq-accounts/contracts \
    public/target/dev/pq_accounts_integrationtest_SlhDsa128sAccount.test.contract_class.json \
    search --entry SlhDsa128sAccount.is_valid_signature --calls 8 --rules joins inline share
winner="$(python3 -c 'import json; print(json.load(open("search/selection.json"))["selected"])')"
if [ "$winner" != "$base" ]
then
    hc gas diff evaluation/pq-accounts/contracts --run --replace "SlhDsa128sAccount=$winner" --report evaluation.json
fi
```

Each numbered folder retains the optimizer bundle, class, verification receipt and paired gas report. Treat the selection file as a benchmark report. Replay the bundle against a separately trusted original before relying on a class. Run `python3 -I bench/contracts/test_sierra_search.py` for offline selection tests.

## Local measurements

Eight successful calls to `SlhDsa128sAccount.is_valid_signature` averaged 403,879,017.5 gas on the original. Sharing alone reduced every call by 100 gas and reduced Sierra length from 68,607 to 68,606 felts. On eight separate evaluation signatures, it reduced the mean from 405,272,936.25 to 405,272,836.25 and the maximum from 431,028,375 to 431,028,275. This is below the campaign's 3,000 gas record margin. The competition accepts Cairo patches. A compiled class alone is not eligible.

The first local run measured sharing separately and ran the greedy search on joins and inlining. The command above collects all three in one run. The generator uses the same deterministic public inputs as the experiment. Keys are for tests only.

| Rule tested alone | Sierra felts | Mean saving per account call |
| --- | ---: | ---: |
| Original | 68,607 | 0 |
| joins | 68,634 | 0 |
| inline | 68,622 | 0 |
| share | 68,606 | 100 |

The two zero-saving passes were rejected. A separate combined run with sharing, inlining and joins saved the same 100 gas at 68,648 Sierra felts. No transaction was submitted. The class hashes reported by the checker and Foundry differ. The replay binds the replacement to the verified file digest and compares class contents. This does not validate an on-chain hash.

## Decoder experiments for B through E

These are bounded prototypes for [#167](https://github.com/teddyjfpender/hairy-cairo/issues/167),
[#168](https://github.com/teddyjfpender/hairy-cairo/issues/168),
[#169](https://github.com/teddyjfpender/hairy-cairo/issues/169) and
[#170](https://github.com/teddyjfpender/hairy-cairo/issues/170). They generate Cairo variants
of one pinned function family before stock Sierra compilation. No CASM transformations are involved.
The generators do not discover arbitrary regions of a Sierra class.

* **B.** [slh_bits.py](slh_bits.py) builds a finite equality graph for an ordered stream of
  bits. An equivalence class denotes an exact interval with a known width. Concatenation and
  two-output splits add representations until the graph stops growing. Extraction B uses
  64-bit splits. This does not extend to general field algebra or arbitrary control flow.
* **C.** A shortest-path search over partitions of those intervals can split at other boundaries.
  It jointly prices both results of division. The weights are heuristic. An independent bit
  identity replay checks ordering and widths on the abstract plan. It does not prove the emitted
  Cairo, the fallback on narrow inputs or the compiler's lowering. Suffix 6 replaces words 1–6,
  suffix 7 only the final word and suffix all both, numbering from zero within each group.
* **D.** [slh_layout.py](slh_layout.py) changes the private batch interface from by-value
  groups to boxed slices of the signature. The generator preserves the count check, final six
  felts, decoder fallback and external ABI. H trials also compare a dynamic array with the
  fixed 17-lane message block.
* **E.** An ordered fold consumes 31 groups of eight felts and a separate tail. The generator
  varies the number of groups per helper and emits scalar leftovers. An extra pure felt252
  sum experiment checks sequential and chunked schedules at lengths 0, 1, 9 and 256. The
  eight-wide version took 520,520 versus 771,620 gas for 256 elements, including test setup.
  For one element it took 24,160 versus 21,820. This isolated result is not an account saving.

### Observed results

Positive numbers in the last column mean gas saved per successful account call. The first four
rows used the eight tuning signatures. E15 and E15 plus sharing also ran on the separate eight
evaluation signatures, where their savings were 2,800 and 2,900 respectively. The latter run
reused the evaluation set after E15, so the set is no longer blind for subsequent tuning.

| Trial | Sierra felts | Saving |
| --- | ---: | ---: |
| B6, fixed splits | 68,607 | 0 |
| C6, split before joining | 68,806 | −37,200 |
| D3, boxed groups | 68,473 | −12,240 |
| E15, two batches and one remaining group | 76,805 | 2,800 |
| E15 plus checked sharing, evaluation only | 76,804 | 2,900 |

Across 20 fixture trials, no faster generated source fit the campaign's 3,067,612-byte Sierra
record budget. E6 saved 700 gas at 3,120,204 bytes. E15 passed the 37 verifier tests but used
3,566,186 bytes. E31 saved 4,000 gas locally but exceeded Scarb's class limits and was rejected.
The measured budget uses Scarb's uninstrumented class file before repacking.

The original-to-variant comparisons with `hc same --entry is_valid_signature --no-search`
were undecided for all four representatives. The independent sharing certificate covers only
E15 to E15 plus sharing. Its starting point is **not** the original verifier. No B–E variant
qualifies for promotion. Keep the earlier original-to-share bundle as the checked comparator.

### Replay

Use the uninstrumented `source` and separate test workspaces from the instructions above.
Use a fresh directory for each run. The screen saves each generated decoder, class, build log,
paired fixture gas, class digest and operation plan. Leave off `--cases` to screen all 20.

```sh
python3 -I "$tools/test_slh_experiment.py"
python3 -I "$tools/slh_experiment.py" source experiment --cases B6 C6 D3 E15
rel=target/dev/pq_accounts_SlhDsa128sAccount.contract_class.json
cp "experiment/baseline/$rel" original.contract_class.json
for v in B6 C6 D3 E15
do
    cp "experiment/$v/$rel" "$v.contract_class.json"
    hc same original.contract_class.json "$v.contract_class.json" --entry is_valid_signature \
        --no-search --allow-unknown --report "$v-same.json"
    hc gas diff public/pq-accounts/contracts --run \
        --replace "SlhDsa128sAccount=$PWD/$v.contract_class.json" --report "$v-gas.json"
done
hc optimize E15.contract_class.json --contract --rules share -o e15-share
hc-oracle class-repack E15.contract_class.json e15-share/program.sierra.json \
    --pass-gas --compute -o e15-share.json
hc verify e15-share --class e15-share.json --against E15.contract_class.json --contract --rules share
for f in E15.contract_class.json e15-share.json
do
    hc gas diff evaluation/pq-accounts/contracts --run \
        --replace "SlhDsa128sAccount=$PWD/$f" --report "$f-evaluation.json"
done
```

## Native search and decoder experiments

The local Rust CLI now runs the checked search directly. With the workspaces above, run

```sh
hc tune "$base" public/pq-accounts/contracts --entry SlhDsa128sAccount.is_valid_signature \
    --calls 8 --trial share --trial joins --max-felts 68607 -o checked
```

The eight calls totaled 3,231,032,140 gas before and 3,231,031,340 after sharing.
The worst went from 419,891,265 to 419,891,165. Sharing took 68,606 Sierra felts.
Adding joins reached 68,633 and failed the size gate. These are local measurements.

The separate [experimental patch](slh_tail.patch) moves the existing 104-bit check
from the last decoder helper to the point where all 254 inputs have been unpacked.
The helper consumes the bounded value. This relies on the cold decoder rejecting the
same out-of-range tail. The class took 3,067,195 bytes and 68,728 Sierra felts.
All 37 verifier tests passed. The eight evaluation calls were unchanged. The four
encoding tests changed only the oversized final felt, from 13,070,070 to 593,340
gas. The early return avoids processing the prefix and retrying the cold decoder.
`hc same` was undecided for this change. Keep it separate from the checked selection.

```sh
git -C source apply "$tools/slh_tail.patch"
(cd source && scarb build -p pq_accounts && snforge test -p pqbench_slh_dsa_128s)
cp "$tools/slh_encoding.cairo" public/pq-accounts/contracts/tests/encoding.cairo
hc gas diff public/pq-accounts/contracts --run --test '::encoding::' \
    --replace "SlhDsa128sAccount=$base"
hc gas diff evaluation/pq-accounts/contracts --run --replace "SlhDsa128sAccount=$base"
```

On the verifier fixture, making the fast split handle narrow words directly added
67,400 gas. Using fixed 17-word arrays for the two repeated WOTS hash helpers added
5,019,850 gas and exceeded the class limit. Expanding the group helper by hand tied
the compiler. Continuing each batch after a failed group added 9,600 gas on valid input.

Run `hc advise "$tools/felt-sum" --run --measure --patches sum-patches` for the
separate generic reduction experiment. At 256 elements the 128-wide patch cost 62,910
versus 357,210 gas at the entry point. Each of lengths 0, 1, 7, 8 and 9 cost 2,340 more.
The six calls together saved 282,600 gas. This microbenchmark does not change SLH-DSA.

On the eight tuning calls, `hc gas` attributed a mean 394,188,239 gas to hashes,
9,596,928 to computation and 93,850 to storage (Starknet 0.14.2 pricing).
The hash category alone exceeds 100M if the same hash work and pricing remain.
This is a workload measurement, not a lower bound on all Sierra implementations.

## Hash-focused search on the original source

These experiments start at `7ab3ce3d3a68894fbcc95a1496671651ecdf93ca`, **before**
applying the record patch. The new [hash workload](hash_workload.py) copies the two
pinned byte-oriented helpers into a small test contract. It runs the native advisor,
measures individual and combined patches, builds the combined Sierra class and checks
all 28 calls by class replacement. Test inputs include empty, partial and multi-block
SHAKE256 messages with expected bytes generated independently by Python's hashlib.
The separate changing-input loop must keep its original cost.

On the verifier fixture, the original test cost 3,792,390,650 gas. Packing lanes brought
it to 1,449,281,143. Adding big-endian serialization brought it to 1,036,374,763.
Chunked byte copies and unrolled digest extraction reduced it to 854,786,193.
These raw test totals include 66,740 gas of setup. Each run used 2,189 Keccak rounds.

Matched `SlhDsa128sAccount.is_valid_signature` calls on eight public tuning inputs gave

| Implementation | Mean gas | Worst gas |
| --- | ---: | ---: |
| Original byte-oriented source | 3,748,253,055 | 3,894,967,230 |
| Five generated edits in two helpers | 845,876,964.25 | 876,840,793 |
| Published record | 403,879,017.5 | 419,891,265 |

All 36 original verifier tests passed. `hc same --entry is_valid_signature --no-search`
was undecided at a gas withdrawal versus a return. These are experimental source edits.
No improvement over the published implementation was found by these new rules.
On the record the eight calls made 17,062 Keccak invocations for 17,302 rounds.
The two WOTS chain hash sites accounted for 15,030 invocations. Their changing inputs
prevent reuse. Round charges alone averaged 371,359,314 gas on this workload.

In the separate harness, a 64-use invariant hash sum fell from 11,835,228 to 227,457 gas.
Folding the literal domain hash reduced 341,217 to 1,770. The 28 calls saved 57,697,571
gas in total, with no regression. A subsequent checked sharing trial on the six combined
hash calls tied at 5,098,370 total and was rejected. Its proof starts after the source edits.

### Replay the hash experiments

Use the tools and bundle from the reproduction section above with a local build of the
new CLI first on PATH. The script requires a fresh directory. The two copied files below
are the only edits to the original verifier. Use the same generated tests for both accounts.

```sh
git clone -b slh-dsa-128s-baseline baseline.bundle byte-original
python3 -I "$tools/hash_workload.py" byte-original hash-work
git clone byte-original byte-patched
cp hash-work/candidate/src/address.cairo hash-work/candidate/src/shake.cairo \
    byte-patched/crates/slh_dsa_128s/src/
(cd byte-patched && snforge test -p pqbench_slh_dsa_128s --detailed-resources)
for tree in byte-original byte-patched
do
    (cd "$tree" && scarb build -p pq_accounts)
    pkg="$tree/pq-accounts/contracts"
    mkdir -p "$pkg/tests"
    printf '\n[dev-dependencies]\nsnforge_std.workspace = true\n' >> "$pkg/Scarb.toml"
    cp public/pq-accounts/contracts/tests/cases.cairo "$pkg/tests/multi.cairo"
    (cd "$pkg" && snforge test --gas-report --tracked-resource sierra-gas)
done
rel=target/dev/pq_accounts_SlhDsa128sAccount.contract_class.json
hc same "byte-original/$rel" "byte-patched/$rel" --entry is_valid_signature --no-search --allow-unknown
```
