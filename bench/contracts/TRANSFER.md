# SHAKE gas across the provably.fast accounts

See [SLH-DSA](SLH_DSA.md) for the campaign revision, toolchain and proof boundary.
These measurements use public tests on local builds. Private leaderboard scores use other inputs.

## Frontier first

The table gives the published scores at the time of the refresh. The original
source experiments below use a different starting point. Each job links to
the exact patch by odinfree.

| Campaign | Published L2 gas | Record |
| --- | ---: | --- |
| Falcon-1024 | 48,346,968 | [fk_4eaab9b0fe7e4dbc999db7736ca6a080](https://postquantum.provably.fast/code?job=fk_4eaab9b0fe7e4dbc999db7736ca6a080) |
| Falcon-512 | 24,034,082 | [fj_3c7699ffa21c47dd9795dd876556b15d](https://postquantum.provably.fast/code?job=fj_3c7699ffa21c47dd9795dd876556b15d) |
| ML-DSA-44 | 167,164,688 | [mj_5f9afbdb589746fbb963e558dd2fe1ff](https://postquantum.provably.fast/code?job=mj_5f9afbdb589746fbb963e558dd2fe1ff) |
| ML-DSA-87 | 85,644,889 | [mk_f3fc007f94ee4c6c9b76fa3a16b20f86](https://postquantum.provably.fast/code?job=mk_f3fc007f94ee4c6c9b76fa3a16b20f86) |
| SLH-DSA-128s | 396,339,515 | [sj_747d11662a4a47828ffc1db636ad8b88](https://postquantum.provably.fast/code?job=sj_747d11662a4a47828ffc1db636ad8b88) |

### Falcon-1024 from the record

The [incremental patch](falcon1024_squeeze.patch) expands the first word reader
only when the final SHAKE block starts with at least 1,008 coefficients and
fewer than 1,024. It reuses the existing divisor and exits directly if the
low half fills the array. The high half still runs when needed. It retains
the original checked conversion and the same sample filters. This is an
experimental Cairo source change compiled to Sierra. Equivalence is unproved.

| Local measurement | Record | Candidate | Saved |
| --- | ---: | ---: | ---: |
| Campaign evaluator, four public signatures | 48,532,637 | 48,531,172 | 1,465 |
| One 16-block signature | 46,808,112 | 46,808,112 | 0 |
| Three 17-block signatures, mean | 49,107,479 | 49,105,526 | 1,953 |
| Public verifier fixture | 49,097,352 | 49,094,722 | 2,630 |
| Hairy-Cairo account call on that fixture | 52,195,022 | 52,192,392 | 2,630 |

The local evaluator used the benchmark fixture and three valid nonzero
messages as measurement inputs. It checked the valid zero message separately
because its subtraction harness requires a nonzero message. All 12 verdict
checks and all 21 package tests passed. The 1,465 mean saving falls short
of the campaign's 3,000 gas record margin. No private score was measured.

The audited build used 3,035,276 Sierra class bytes and 61,437 compiled
bytecode felts. That leaves three felts under the 75% bytecode cap. Whole
helper inlining exceeded the size budget. The code search changed only
Cairo source. Compiled bytecode length is a size check.

Use the toolchain in [SLH-DSA](SLH_DSA.md) and the same provably.fast checkout.
Set SEASON to the absolute research/falcon1024 directory. Populate the Scarb
cache with the baseline tests before running the evaluator offline. The replay
writes the complete candidate patch relative to the campaign baseline and
both JSON results. Use a new directory for the replay.

```sh
pvfast remote falcon1024 baseline --out "$PWD/falcon-1024"
(cd falcon-1024 && snforge test -p pqbench_falcon_1024)
pvfast remote falcon1024 patch fk_4eaab9b0fe7e4dbc999db7736ca6a080 --out record.patch
python3 -I bench/contracts/falcon1024_frontier.py falcon-1024 record.patch "$SEASON" replay
(cd replay/candidate && snforge test -p pqbench_falcon_1024)
```

## Pinned original sources

Run both sides with the same public fixture. Subtract the matching baseline from
the test's L2 gas. Falcon-512 uses the SHAKE fixture without the direct suffix.
ML-DSA-87 subtracts account setup on each side and measures validation.
The remaining three measure verifier functions.

| Family | Original | Candidate | Saved | Candidate tests passed |
| --- | ---: | ---: | ---: | ---: |
| Falcon-512 | 50,163,668 | 45,535,188 | 9.23% | 54 |
| Falcon-1024 | 144,846,064 | 136,110,064 | 6.03% | 17 |
| ML-DSA-44 | 618,101,153 | 542,199,367 | 12.28% | 117 |
| ML-DSA-87 | 401,268,185 | 394,906,615 | 1.59% | 115 plus 8 account tests |

[transfer.py](transfer.py) builds source candidates for the four pinned revisions.
It batches four consecutive rounds, narrows the internal permutation lanes and
uses constant divisors for rotations. Each input lane must fit in 64 bits.
For rotation by r, splitting at 2^(64-r) gives a remainder below 2^(64-r) and
a quotient below 2^r. The shifted remainder and quotient occupy disjoint bits.
The script retains checked conversions at the boundaries. These experiments
assume the verifier's lane invariant and have no whole-program equivalence proof.

Both ML-DSA candidates unroll byte extraction. Only ML-DSA-44 also uses the
SLH-DSA SHAKE syscall implementation for the 32-byte final challenge. That change
alone saved 27,951,576 gas. Streaming and longer outputs still need the sponge state.
All four account packages built locally. Network acceptance was not tested.

Use a clean checkout for each revision in `PINS` and new work directories.
The SLH source is the original checkout used by [hash_workload.py](hash_workload.py).

```sh
cd bench/contracts
python3 -I hash_workload.py "$SLH" "$WORK/short"
python3 -I transfer.py mldsa "$ML44" "$WORK/ml44" --short "$WORK/short/candidate/src/shake.cairo"
python3 -I transfer.py mldsa87 "$ML87" "$WORK/ml87"
python3 -I transfer.py falcon "$F512" "$WORK/f512"
python3 -I transfer.py falcon1024 "$F1024" "$WORK/f1024"
python3 -I keccak_sierra.py "$ML44" "$WORK/kernel"
```

## Compiler experiment

[keccak_sierra.py](keccak_sierra.py) expands five array method calls and two
compound assignments in the original ML-DSA-44 SHAKE contract. Scarb 2.18.0
produced identical 4,598-felt Sierra programs. This comparison only covers those spellings.

On the original kernel, `hc advise --run --measure` separately saved 951,640 gas
with `extract-word` and 201,420 with `batch-rounds` across the four tests.
Together with another existing advice rule they saved 1,168,812 gas.
The tests check 32 output bytes against Python hashlib at input lengths 0, 135,
136 and 137. The wrapper used the 0.14.5 price profile. These are source
suggestions. The lane narrowing and syscall selection in the replay script
still require manual review.

## Record snapshots

Each row uses odinfree's patch at the job ID returned by the corresponding
[provably.fast](https://postquantum.provably.fast/) participation results endpoint.
The last column uses the same subtraction as above, with SLH-DSA measured as a
verifier call. These are separate, more optimized starting points.

| Family | Job ID | Public fixture |
| --- | --- | ---: |
| SLH-DSA-128s | sj_747d11662a4a47828ffc1db636ad8b88 | 408,170,665 |
| Falcon-512 | fj_3c7699ffa21c47dd9795dd876556b15d | 24,682,649 |
| Falcon-1024 | fk_4eaab9b0fe7e4dbc999db7736ca6a080 | 49,097,352 |
| ML-DSA-44 | mj_5f9afbdb589746fbb963e558dd2fe1ff | 167,205,022 |
| ML-DSA-87 | mk_f3fc007f94ee4c6c9b76fa3a16b20f86 | 85,559,147 |

On the measured record account paths the advisor found no qualifying source
suggestion. The separate `hc tune --trial share` experiment uses 0.14.2 pricing.
For SLH-DSA, combine the [early tail experiment](SLH_DSA.md) with sharing by
adding the four encoding tests alongside the eight public calls and tuning the
early class with `--calls 12`. Sharing saved 100 gas per call. Against the unmodified
record, all eight held-out calls also saved 100 each. The malformed tail fell
from 13,070,070 to 593,240. Only sharing has a checked value-level Sierra
improvement relative to the early class. The early guard remains experimental.

The single account call on each other record tied after sharing. Falcon-512
used 26,267,959 gas, Falcon-1024 used 52,195,022, ML-DSA-44 used 169,533,942
and ML-DSA-87 used 85,463,347. These are entry-point measurements, separate
from the fixture subtraction above. A tie keeps the original.
