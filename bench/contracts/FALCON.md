# OpenZeppelin Falcon-512 accounts

This suite exercises the two [Contracts for Cairo presets](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45/packages/presets/src)
and ten [research accounts and targets](https://github.com/OpenZeppelin/cairo-pq-verifiers/tree/bece5c07eeea5784e570c01108ec000d2d04ae40).
The source revisions and release builds are pinned in [the ecosystem suite](../ecosystem).
Only public test fixtures are read. Setup injects the published message
as the transaction hash and the published signature into the local Cairo
runner before each validation. There is no network, fee transfer or signing.

For the SHAKE pair, the 29-felt public key, message, two salt felts and
29-felt signature polynomial are identical. Direct verification computes
the product. Hinted verification additionally takes 29 product felts and
checks them. Changing this interface is a separate account choice and
increases the signature from 31 to 60 felts. The BLAKE and Poseidon
research variants have different hash-to-point functions. Their results
cannot be used to claim a speedup of a SHAKE signature.

The preset scenarios include construction, invoke, declare, deploy and
ISRC6 calls, five rejection controls for the hinted variant, four for
direct, and a failed invoke for each. The research accounts use the same
ISRC6 controls, invoke checks and constructors. Each minimal target uses
only construction and its validation entry point. The 74 calls share four
pinned source fixtures, with the two SHAKE fixtures checked for equality.

## First measured comparison

On the published `BENCH_MSG` fixture with a starting budget of `2^40`, all
21 calls across the two release presets agreed on status, return values,
gas, ordered syscalls and builtin use. There were no additional memory
holes. The [layout-only replay](falcon-layout.json) and [checked arithmetic
replay](falcon-presets.json) use identical baseline lowering receipts.

| Valid invoke | Stock steps | Layout | Layout + arithmetic | Compiler saving | Runner gas on all three |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct, 31 felts | 322,271 | 320,585 | 310,119 | 3.77% | 43,631,725 |
| Verified product hint, 60 felts | 207,759 | 206,850 | 194,905 | 6.19% | 31,419,675 |

The [typed division rule](../../docs/adr/0044-metered-division.md) applies
at 293 sites in the direct program and 333 in the hinted program.
The reference PC trace visits those sites 10,466 and 11,945 times
respectively on the valid invoke. On this path the additional step savings
over layout exactly match those counts. There are 49,302 and 39,278 range
checks respectively. Both use 11,745 bitwise and 29 Pedersen builtin
instances on that input. Class sizes fell from 37,663 to 36,306 and from
32,758 to 31,587 words.

Comparing stock direct with optimized hinted gives a 39.52% step reduction.
The larger share is due to the change in account interface. The 28.0%
difference in runner gas between accounts is entirely present upstream.
The measurements exclude data availability, proving time and live fees.

## Additional public messages

[The expanded comparison](falcon-vectors.json) covers six published messages
and three distinct public keys from the preset, migration and key rotation
fixtures. All 126 calls agreed on results, gas and ordered effects and used
fewer VM steps. This includes the first comparison above. The 12 valid
`__validate__` calls alone give the following totals.

| Implementation | Stock steps | Checked steps | Reduction | Individual checked range |
| --- | ---: | ---: | ---: | ---: |
| Direct | 1,934,071 | 1,861,071 | 3.77% | 310,119–310,256 |
| Hinted | 1,246,687 | 1,169,553 | 6.19% | 194,905–194,955 |

Each message has the same result in the independent SHAKE implementation.
Calls with changed messages, wrong lengths, out-of-range salt and an
altered product in the hinted case returned zero from `is_valid_signature`.
Bad invoke messages panicked. All six valid messages are public test data.

## Reproduce

Use the [runner setup](README.md#reproduce) and the ecosystem source
checkouts as well as the release artifacts. No Ekubo checkout is required.

```sh
export HC_SUPEROPT="$(cd hs && cabal list-bin --offline hc-superopt)"
python3 -I bench/contracts/run.py --suite falcon --ecosystem "$work" \
  --stock-only --only preset-shake-hint --only preset-shake-direct \
  --profile --out build/falcon-profile.json
python3 -I bench/contracts/run.py --suite falcon --ecosystem "$work" \
  --save build/falcon-bundles --out build/falcon.json
python3 -I bench/contracts/run.py --suite falcon --ecosystem "$work" \
  --only preset-shake-hint --only preset-shake-direct --compact-arithmetic \
  --save build/falcon-checked --out build/falcon-presets.json
python3 -I tools/falcon_rounds.py --source "$work/src" --negative-controls \
  --report build/falcon-rounds.json
python3 -I tools/falcon_graph.py --source "$work/src" --negative-controls \
  --report build/falcon-graph.json
python3 -I bench/contracts/run.py --suite falcon-vectors --ecosystem "$work" \
  --compact-arithmetic --bundle-root build/falcon-checked --out build/falcon-vectors.json
```

[The Python cross-check](falcon_reference.py) independently decodes
base-12289 coefficients, reads a SHAKE-256 stream with the submission
message layout, performs the forward and inverse transforms and checks
the centered squared norm. It rejects the same message, length, salt
and product mutations tested by the account. This is one positive SHAKE
vector in the main suite. `--suite falcon-vectors` runs that vector and
five additional published messages from the rotation and migration tests,
under three distinct keys. Each case uses a fresh simulated address and
injects the reference hash. This exercises validation without executing a
key migration or a rotation. Neither the measurements nor the reference establish FN-DSA
conformance, implementation security or transaction costs.

## Formal scope

[The pinned source comparison](falcon-graph.json) checks the 6,912
arithmetic nodes in both generated forward transforms, all 512 outputs,
the shifts, bounded helper intervals, root tables and selected public
bindings. It rejects 22 altered sources in memory. This is a separate
Python structural check. The valid SHAKE fixture's squared norm is
29,666,975 against a limit of 34,034,726.

[The Lean model](../../spec/HairyCairoSpec/Verify/Falcon.lean) proves
`public_iff`, `public_sound`, `public_reject_wrong_hint` and
`public_exists_hint`. The direct and hinted predicates have equivalent
acceptance for a correct encoded product. Incorrect products fail the
modeled check. The proof bounds both centered-square implementations,
the 16-lane sums and 512-term accumulator without field wraparound and
includes the inclusive 34,034,726 boundary.

[The packing proof](../../spec/HairyCairoSpec/Verify/FalconPacking.lean)
derives decoder agreement, existence of a 29-felt encoding and uniqueness
of an accepted product suffix. It derives the two packed channels from
the same linear transform graph, field equations and bounds. The new
conclusions are `release_iff`, `release_exists_hint` and `release_unique_hint`.

[The fixed-instance proof](../../spec/HairyCairoSpec/Verify/FalconFixed.lean)
now derives all five transform laws. The kernel evaluates the interval
bounds for all 512 positions. For any common hash-to-point function, any
public key and any 31-felt body, `unique_extension_iff` proves that the
direct predicate accepts exactly when there exists a unique accepted
29-felt suffix. `acceptance` identifies it as the canonical encoding of
`inverse(forward(s) * keyNTT)`, with coordinate-wise multiplication.
A valid prefix with a changed suffix fails the hinted check.

[The round proof](../../spec/HairyCairoSpec/Verify/FalconRounds.lean)
derives agreement on every 25-lane input through the 24-round schedule.
[The tables](../../spec/HairyCairoSpec/Verify/FalconTables.lean) are
independently derived from the rotation walk and the round-constant
recurrence. [The sponge](../../spec/HairyCairoSpec/Verify/FalconSponge.lean)
connects the 72-byte message framing, 136-byte rate blocks, packed state
and big-endian words. `Sponge.common` discharges the shared stream premise
for this model. `Sponge.direct` and `Sponge.hinted` characterize acceptance
with the first 512 words below 61,445, compared with canonical reduction
before the norm test. They require a finite prefix witnessing success
and impose no retry cap. No theorem promises universal termination.

[The final packed model](../../spec/HairyCairoSpec/Verify/FalconPairs.lean)
proves the same result for 12 pairs and a last lane. Its `submission`
theorem covers arbitrary public messages, keys, bodies and suffixes,
including uniqueness across independently chosen finite prefixes.
[The registration proof](../../spec/HairyCairoSpec/Verify/FalconKey.lean)
also checks the key guard. Both models reject the all-zero key and
noncanonical encodings. With registration enforced, a valid direct body
has exactly one 29-felt extension accepted by the hinted model.

[The SHAKE source check](falcon-rounds.json) interprets 66 functions,
checks symbolic packed operations against the standard schedule, and
compares the resulting byte stream against `hashlib.shake_256`. It covers
four boundary examples and the six preset messages, and rejects 22 source
mutations. The Python tool checks selected Lean definitions and pins the
module digests. It depends on a separate parser and interpretation of
Cairo arithmetic. The Lean build and axiom audit run independently.

[The execution-cost proof](../../spec/HairyCairoSpec/Opt/DivisionCost.lean)
compares emitted instructions on two successful runs with the same typed
inputs, potentially different memory and no agreement assumption on VM
hints. It proves equal outputs, exactly seven versus six steps, and the
minimum over mixtures of these two local division algorithms.

The graph source check and the compiled-code receipts are separate
evidence. Lean does not derive its graph from the Cairo files or prove a
source-to-bytecode theorem for this account. The arithmetic theorem takes
a common challenge as a parameter. The sponge results instantiate it for
the transcribed SHAKE algorithm. They abstract account initialization,
failure timing, host behavior and transaction costs. Cryptographic
security and global optimality remain outside these results.
