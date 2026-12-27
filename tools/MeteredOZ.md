# Proving the original OpenZeppelin ERC20 getters

Use this check when a release or toolchain change must preserve the live owner address and both limbs of total supply. It targets the original metered ERC20Upgradeable 4.0.1 class. It checks a supplied CASM and independently asks `hc-oracle` to lower the Sierra again. A class with changed debug information or serialization is outside this exact byte pin.

## Run the consumer

Start in the Hairy-Cairo root with the release `hc-oracle` available. Set `VM_ROOT` to [the matching Cairo VM Lean checkout](https://github.com/starknet-innovation/cairo-vm-lean/commit/b593422b1ea40b77bf76edc5851f33b8a2499483) or an identical pinned source closure. Prepare the VM's packages, Lean toolchain and upstream dependencies as described in [metered calls](../docs/spec/metered-calls.md). Each invocation builds its own VM and application modules in an empty temporary directory. It uses the VM's Lean version. It needs no previous Payment or getter build.

Set `CLASS` to the [OpenZeppelin 4.0.1](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45) release `openzeppelin_presets_ERC20Upgradeable.contract_class.json`. Use `CASM` for the corresponding compiled contract class. If you have only the pinned Sierra file, `"$ORACLE" class-casm "$CLASS" -o "$CASM"` reproduces the reviewed compiled file with the 2.22.0 toolchain. Verify the exact SHA-256 values from [the HC token fixture](../conformance/host/erc20-cells.json).

| Artifact | SHA-256 |
| --- | --- |
| Release Sierra class | `d47967231299940aa582bddb4b1af1891f09abe3428e53a7c4386f112a1f523b` |
| Metered compiled class | `1890d6660ec89195dbad571d8965c517f3674673955937eb9ab759028259ebec` |

The example uses a low limb of 42, high limb of 1 and an older binding of 123 for the same low slot. A preexisting event must survive unchanged.

```sh
work=$(mktemp -d)
ORACLE="$PWD/rs/target/release/hc-oracle"
cat >"$work/query.json" <<'JSON'
{
  "entry": "totalSupply",
  "caller": "33",
  "address": "777",
  "budget": "37850",
  "step_limit": 55,
  "cells": [
    ["482148859801725464274198147480840119334382080162606228723774290742111978842", "42"],
    ["482148859801725464274198147480840119334382080162606228723774290742111978843", "1"],
    ["482148859801725464274198147480840119334382080162606228723774290742111978842", "123"]
  ],
  "events": [[["6"], ["4"]]]
}
JSON
python3 -I -B tools/test_metered_oz.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" --query "$work/query.json" \
  --controls --json >"$work/getters.json"
```

Use the process exit code first. A zero exit with `--json` yields one object of format `hc-metered-oz-getters/v1`. A nonzero exit indicates a failed or unsupported check. The proof command keeps theorems, example receipts and the supplied query separate. Omit `--query` for just the proofs and three public examples. In the supplied case the numerical result is 2^128 + 42.

```sh
python3 -I - "$work/getters.json" <<'PY'
import json, sys
with open(sys.argv[1]) as source:
    report = json.load(source)
assert report["status"] == "proved_for_metered_getters"
assert report["artifact_status"] == "pinned"
assert report["controls"] == {"enabled": True, "rejected_frames": 20, "rejected_audits": 2}
query = report["query"]
assert query["entry"] == "totalSupply"
assert query["typed_frame_accepted"] and query["closed_frame_accepted"]
assert query["before"] == query["after"]
low, high = map(int, query["return_words"])
assert low + (high << 128) == (1 << 128) + 42
assert query["remaining"] == "2080"
PY
```

A caller already using [the HC ABI bridge](check_contract_vm.py) can invoke `test_metered_oz.prove(args, lean, env, work)` immediately after `prepare` and `build_abi`. Give it an isolated work directory with its matching environment and absolute paths in `args.source`, `args.casm`, `args.oracle`, optionally `args.query` and a boolean `args.controls`. A shared mutable cache is outside this workflow.

## Input domain and results

The query object has exactly the seven fields shown above. Except for `step_limit`, all numbers are canonical nonnegative decimal **strings**. The caller, contract address and storage keys are below 2^251. Cell values and event words are felts. The first cell for a key is live. Unspecified keys read zero. Earlier bindings and events remain in order. The getter calldata is empty. Selectors, offsets, ordered keys, limb widths, steps and prices appear in `bindings`.

| Entry | PC | Required live words | Minimum steps | Sufficient gas | Net gas spent | Range cells |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| `owner` | 115 | One 251-bit address | 33 | 19280 | 18480 | 4 |
| `total_supply` | 582 | Two u128s | 55 | 37850 | 35770 | 3 |
| `totalSupply` | 2463 | Two u128s | 55 | 37850 | 35770 | 3 |

The gas budget is at most 2^63 for construction. The stated minimum step limit is a JSON integer. The testing runner takes 10000 on entry and charges 5000 per read. The owner path returns 800 after the final read, and each supply path returns 2080. [The symbolic template](MeteredOZTemplate.lean) reuses a validator with an internal gas floor of 53920 by adding the same fixed offset to the internal budget and every debit. [The resulting theorem](MeteredOZProgress.lean) equates the generated public request and remaining counter to the unshifted inputs. This is testing-runner accounting.

## What carries proof status

* [`MeteredOZ.owner_all`](MeteredOZOwner.lean) covers any accepted execution of the exact owner entry. Storage and the event sequence are preserved. A success requires precisely the current value at `Ownable_owner`, within the address bound, returned as one word.
* [`MeteredOZ.supply_all`](MeteredOZSupply.lean) covers each supply alias. The CPU equations determine the first key and its successor. The ordered host journal links both reads to the same starting world. A success forces two u128 values and the public return span contains them in low, high order. Both laws include rollback on panic. Neither requires a presumed honest hint, a supplied expected output or the construction's funding bound.
* [`MeteredOZ.getter_progress`](MeteredOZProgress.lean) constructs an accepted typed and closed execution for every public input in the stated domain. It requires the live values of only the selected slots to fit the getter, with other storage arbitrary felts. For reuse, instantiate `target table cls`, use `target_exact` to recover each static check, and build the witness via `build cls query view`. The progress result includes exact remaining gas, step count, outcome, request and preservation of the entire world. This is an existence result.

The checked compiler projection covers 8604 code words, 19 dispatch signatures and 40 system sites including both AP and FP bases. The consumer pins original file bytes, derives storage keys independently from their names and records the projection digest. It relies on the compiler reader, its projection, the file checks, the Rust oracle and the Lean toolchain. Inspect `axioms` for every transitive assumption on the named theorems and their audited support lemmas. The logical assumptions are subsets of `propext`, `Classical.choice` and `Quot.sound`. This does not prove the compiler correct, establish the token supply invariant across mutations, authenticate storage against chain state, or cover other entries, deployment or transaction fees.

## Use the result in Lean

This consumer joins successful receipts from separate producers on the same class and initial world. The two invocations may have different callers, budgets and private memories. Each checks its own witness. Elaborate the example with the same imports and environment as the proof command.

```lean
import MeteredOZProgress
open CairoVM.Contracts.Metered MeteredOZ

example {table : Table} {a b : Request} {r t : Receipt} {w z : Witness}
    (classOK : target table a.cls) (sameClass : b.cls = a.cls)
    (sameWorld : b.before = a.before)
    (first : MeteredABI.accepts table a View.supply.entry r w)
    (second : MeteredABI.accepts table b View.alias.entry t z)
    (paid : r.outcome.panic = false) (alsoPaid : t.outcome.panic = false) :
    r.outcome.words = t.outcome.words ∧ r.after = t.after := by
  have aliasOK : recognizes b.cls .alias := sameClass.symm ▸ (target_exact classOK .alias).1
  obtain ⟨rState,lo⟩ := supply_all (target_exact classOK .supply).1 (by decide) first
  obtain ⟨tState,hi⟩ := supply_all aliasOK (by decide) second
  have rWords := (lo paid).2.2.1
  have tWords := (hi alsoPaid).2.2.1
  rw [sameWorld] at tState tWords
  exact ⟨rWords.trans tWords.symm,rState.trans tState.symm⟩
```

## Challenge the evidence

`--controls` exercises minimum budgets, the 2^63 budget boundary, missing keys, stale cells, duplicate events and out-of-domain inputs. It refuses changed instruction words, selectors, entry offsets and missing sites. Twenty altered frames include swapped reads, changed outputs, dropped prior events, incorrect remaining gas and changed requests. Two additional challenges remove a theorem audit or introduce an unexpected assumption.

The optional comparison below checks selected observations against a fresh stock Cairo runner. It uses the exact release pair with an empty state first, then initializes a second instance through its real constructor. It matches one unit below each budget, the successful boundaries and a larger budget. The three populated reads agree with the built-in Lean examples on caller, address, live keys, values, gas, steps, builtin usage and ordered responses. Their unrelated storage and prior logs differ. This test treats the supplied report as untrusted input, rejects a reversed read sequence and returns `proof_rechecked: false`. Always run the proof command itself to check the theorems.

```sh
python3 -I -B tools/test_metered_oz_live.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --runner build/runners/release/o2-run \
  --report "$work/getters.json"
```
