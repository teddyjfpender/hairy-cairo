# Authorize an ownership transfer on the original ERC20Upgradeable class

Use this client to review a release where losing the previous owner's permissions matters. It checks the original snake-case `transfer_ownership` entry at offset 226. It also constructs a failed publication after two tentative writes and checks the old owner can still call the contract.

## Run the client

Prepare the release pair, oracle and matching VM dependencies as in [the getter client](MeteredOZ.md). Set `CLASS` and `CASM` to the pinned Sierra and compiled files, `ORACLE` to the trusted release `hc-oracle`, and `VM_ROOT` to the prepared VM checkout. Run from the Hairy-Cairo root.

```sh
python3 -I -B tools/test_metered_oz_rotation.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" >rotation.json
```

Check the exit code before reading the result. A successful run emits `hc-metered-oz-rotation/v1` with status `proved_for_metered_transfer_ownership`, artifact digests, transitive axiom reports and `witness_checks.examples`. The command rechecks the compiler projection, checks theorems with the VM's Lean version and runs the client on that projection. Passing a standalone projection directly to Lean skips the artifact identity checks.

A caller with a private Lean work directory can reuse [the getter build](test_metered_oz.py). After `prepare`, `build_abi` and `test_metered_oz.build_proofs(lean, env, work, False)`, call `test_metered_oz_rotation.prove(args, lean, env, work)`. Supply paths in `args.source`, `args.casm` and `args.oracle`. This path compiles the rotation modules afresh. Keep the directory private and the toolchain and compiled dependencies trusted.

## What follows from acceptance

Import `MeteredOZRotationProgress` and open `MeteredOZ.Rotation`.

* [`rotation_all`](MeteredOZRotation.lean) takes a successful static `recognizes` check, one calldata word and `MeteredABI.accepts` for the selected entry. The theorem covers every such private witness, including arbitrary hints. A successful outcome returns no words. Its journal reads the live owner, checks the caller through the execution context, clears pending ownership, reads the same owner again, assigns the replacement and publishes one event. The keys are the `OwnershipTransferred` selector, old owner and replacement in that order. Event data is empty. A panic restores the full old world.
* `isolation` describes every storage lookup after that update. `preserves_supply` covers both limbs on every accepted outcome. `revoked` shows that after a distinct replacement, every accepted retry by the previous caller on the same class and resulting world panics and leaves that world unchanged.
* [`rotation_progress`](MeteredOZRotationProgress.lean) constructs an accepted typed and closed frame using public inputs alone. Specialize `target table cls track` to the route and proposed replacement before applying the theorem. It checks dispatch, the successful-path reader, memory bounds, System sites and symbolic CPU trajectory. Check `valid track query` for the actual call. The old owner, caller, contract address, gas, other storage and event history remain symbolic.

The construction requires a valid storage list, caller, address and live owner below 2^251, a nonzero replacement below 2^251 and a budget at most 2^63. The first binding for a storage key is live. Supply getter observations in the examples additionally require two valid u128 limbs.

| Constructed case | Caller | Budget | Minimum step limit | Remaining gas |
| --- | --- | --- | --- | --- |
| Success | Live owner | ≥ 98,220 | 156 | Budget − 98,210 |
| Event rejected after the writes | Live owner | 97,510 through 98,219 | 155 | Budget − 97,220 |
| Access denied | Different address | ≥ 82,510 | 76 | Budget − 82,510 |

These step counts, remaining gas and panic payloads belong to the constructed frames. The safety theorem does not require a funded trajectory and does not assert a unique gas value or a unique panic reason for all possible witnesses. The late failure preserves the counter at the attempted event. The preceding compiler refund explains the 290 gas left at the lower bound.

## Read the examples

The [Lean client](MeteredOZRotationCheck.lean) starts with owner 33, pending owner 65, a shadowed owner entry and two earlier events. These are chosen storage fixtures. The rows are chained using each checked final world.

| Call | Budget | Outcome | Live owner | Pending | Event count |
| --- | --- | --- | --- | --- | --- |
| 33 proposes 44 | 98,219 | Syscall out of gas | 33 | 65 | 2 |
| 33 proposes 44 | 98,220 | Success | 44 | 0 | 3 |
| 33 proposes 55 | 98,220 | Caller is not the owner | 44 | 0 | 3 |
| 44 proposes 55 | 98,220 | Success | 55 | 0 | 4 |

The client checks owner and both supply getters after each call. It also tests the two lower gas bounds, large addresses, nine altered frames, invalid input domains, altered instructions and a missing event site.

## Limits

The paired byte pins, compiler oracle and projection reader connect this Lean model to the release. Lean proves the properties for classes meeting the explicit static checks. The kernel does not prove file parsing or source-to-CASM correctness. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The storage model is a single-contract world under `cairoTesting222`. The caller is a public context input. The verifier does not authenticate a transaction, infer deployment identity, establish constructor reachability or cover the whole token. The proof uses no storage hash inversion or callback assumption. It gives no claim for allowances, transfers of balances, or the camel-case ownership alias.
