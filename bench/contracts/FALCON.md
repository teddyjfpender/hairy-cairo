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
```

[The Python cross-check](falcon_reference.py) independently decodes
base-12289 coefficients, reads a SHAKE-256 stream with the submission
message layout, performs the forward and inverse transforms and checks
the centered squared norm. It rejects the same message, length, salt
and product mutations tested by the account. This is one positive SHAKE
vector. Neither the measurements nor the reference establish FN-DSA
conformance, implementation security or transaction costs.

## Formal scope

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

Inverse-transform laws, a shared challenge function and correspondence
between the concrete graph, decoder, SHAKE code and the model still
require justification. Compiler receipts check particular lowerings. They
do not prove the account implements the model or that its running time is
globally minimal.
