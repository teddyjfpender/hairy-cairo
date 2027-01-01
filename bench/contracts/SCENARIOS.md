# Call a local class

Use `build/runners/release/o2-run contract` to execute a sequence of ABI calls
in the Cairo testing VM. Run `make runners rs` once. With `hc-oracle` on your
path and `CLASS` pointing at a Sierra class, prepare the inputs and run a fixture.

```sh
hc-oracle class-inputs "$CLASS" -o decoded
hc-oracle class-casm "$CLASS" -o stock.json
build/runners/release/o2-run contract decoded/input.sierra.json \
  --class "$CLASS" --stock stock.json --entry-costs decoded/input.entries.json \
  --scenario calls.json
```

## Encode a call

The scenario has a nonempty `calls` array. For a class whose constructor
stores a `u256` and whose `amount` method returns it, save this as `calls.json`.

```json
{
  "include_effects": true,
  "calls": [
    {"name":"constructor","address":77,"caller":9,
     "calldata":["340282366920938463463374607431768211455",0],"expect":[]},
    {"name":"amount","address":77,"caller":9,"calldata":[],
     "expect":["0xffffffffffffffffffffffffffffffff",0]}
  ]
}
```

The low word comes first. The example stores `2^128 - 1` with a high word
of zero. For `address`, `caller`, `calldata`, `expect`, block and transaction
fields, and storage seed keys and values, each felt accepts a JSON integer
from 0 through 18446744073709551615 (`u64::MAX`). Use quoted decimal or
`0x` hexadecimal strings for larger values. A generator can quote every
felt to avoid rounding before it reaches the runner. Quoted magnitudes
must be below the field modulus. A leading minus sign on a decimal string
denotes field negation. A string like `"selector:amount"` computes a selector.

Each call needs a method `name` and an array of ABI words in `calldata`.
`expect` checks return data or panic data when supplied. The expected
`status` defaults to `"success"`. Set it to `"panic"` to require a panic.
A call with `"probe_status":true` observes either result and must omit
`expect`. A successful call normally commits its storage changes. A panic
rolls them back. To discard even a successful probe, set `"probe_only":true`
with `"probe_status":true` and an explicit integer `gas` budget.

## Check the execution context

Set `"include_effects":true` to obtain each call's ordered `effects` array
and its `execution_context` object. The object has format
`o2-execution-context/v1`. It applies to the whole call, including any
`GetExecutionInfo` requests. Read the four-element successful syscall row
as name, input gas, remaining gas and status. The `effects_keccak` digest
covers only the array. Check the context separately.

A successful `Keccak` row contains the name, input gas, input lanes, remaining gas, status, low limb and high limb. On failure the panic data replaces the limbs. The upstream Cairo host executes the syscall.

| Output | Source |
| --- | --- |
| `entry_point_selector` | Selector of the dispatched class row, including constructors |
| `contract_address`, `caller_address` | `address`, `caller` |
| `block_number`, `block_timestamp` | `block`, `timestamp` |
| `transaction_hash`, `signature` | `transaction_hash`, `signature` |

The output uses decimal strings, with an array of strings for the signature.
Omitted fixture values default to zero or an empty signature on each call.
Other block and transaction fields use the testing VM's zero or empty defaults.
The caller and transaction data are fixture inputs. This harness does no
signature or account validation.

The pinned test host leaves the selector at zero. Within each successful
`GetExecutionInfo` hint the runner checks the returned fields against the call,
then fills the selector cell in the newly allocated response before any VM
instruction can use it. It refuses an unexpected layout, a nonzero placeholder
or a cell already accessed by the VM. Stock and candidate use the same rule.
The [live regression](../../tools/check_runner_scenarios.py) checks the values
read by both programs across successive dispatches and a panic.

## Bind a callee

To run `CallContract` against a bound class, add a `registry` object and set `include_effects` to
true. The root uses the class and stock files on the command line. Each
other entry gives a `class` and `stock` file path, absolute or relative to
the scenario file. All bindings include the address and the lowercase SHA-256
of both files, including whitespace. For example, replace the labels in this
object with reviewed digests.

```json
{
  "format":"o2-registry/v1",
  "root":{"address":12345,"class_sha256":"VAULT_CLASS","stock_sha256":"VAULT_STOCK"},
  "contracts":[
    {"address":777,"class":"asset.json","stock":"asset.stock.json",
     "class_sha256":"TOKEN_CLASS","stock_sha256":"TOKEN_STOCK"}
  ]
}
```

The runner decodes each class, compares its stock artifact with a fresh
`class-casm` compilation and checks the root's decoded input and fixed entry
costs. It echoes the address and file hashes in the report. To compare a
previously verified root candidate with `--casm`, also supply the SHA-256 of
that IR file in `registry.root.casm_sha256`. Only calls to the root address
use the candidate. The other addresses use their bound stock classes in
both worlds. Verify the candidate separately with `hc verify`.

Each top-level call must specify its address. Initialize storage by calling
a constructor at the desired address or supply a call's `seed` as a list
of `[key,value]` pairs. A seed is applied before that call and shares its
rollback boundary. The local runner permits arbitrary top-level constructor
calls. It makes no deployment or authorization check.

The runner binds nested requests to the caller's contract address, inherits
the block and transaction fields, and accepts external entry points only.
A missing binding stops the run and names the address and selector. The
[implementation](../o2/runner/src/contract/registry.rs) limits each transaction
to 128 frames and a depth of 8 below the top-level call. Exceeding either
limit stops the run. The VM's existing step limit applies to each frame.

### Exercise a missing contract

Pass `--empty-deployments` to `o2-run contract` with
`"include_effects": true` and **no** `registry`. This selects the pinned
testing host's empty deployment map for every `CallContract` target,
including the root address. The root still runs with its own storage.
The flag rules out per-frame resource reports and applies to both the
stock run and any `--casm` run. Check `"empty_deployments": true` in the
top-level report and the `committed` field on each root result.

Below 61,000 gas at the syscall, the call preserves gas and returns
`Syscall out of gas`. Otherwise the call costs 61,000 and returns
`CONTRACT_NOT_DEPLOYED` followed by `ENTRYPOINT_FAILED`. In both cases
the failure flag is one and no child runs. Without the option an unbound
address still stops the runner. This test setup cannot establish that
an address is absent from a live network.

### Read a nested result

A `CallContract` effect has these fields in order.

| Index | Meaning |
| --- | --- |
| 0 | `"CallContract"` |
| 1 | Gas before the syscall |
| 2, 3, 4 | Callee address, selector and calldata |
| 5, 6, 7 | Gas remaining, failure flag and returned words as seen by the caller |
| 8 | Child object, or `null` for insufficient gas or an explicitly empty deployment map |

A child records its execution context, entry statement, status, return or
panic values, gas, direct syscall counts and ordered effects. When the child
panics, the caller receives its panic values followed by `ENTRYPOINT_FAILED`.
The effect list includes attempted writes and events on failed paths. A
change survives only if the frame and all its callers succeed and the
top-level `committed` field is true. A successful isolated probe has
`committed` set to false.

The outer step, builtin and memory-hole counts include descendant frames.
PC profiles and syscall counts remain local to each frame. The gas model
follows the pinned testing host. It has no fee or sequencer claim.

### Measure each frame

In a registry scenario set `"include_frame_resources": true` at the top
level, next to `"include_effects": true`. Run the same `o2-run contract`
command. The extra `frame_resources` object has format
`o2-frame-resources/v1`. Its `stock` array contains one row per attempted
frame. With `--casm`, `candidate` is another array for that execution.
Otherwise `candidate` is `null`. This also works with `--separate`.

| Field | Meaning |
| --- | --- |
| `call_index` | Zero-based position in the scenario's top-level calls |
| `path` | Empty at the root. Append the zero-based index among the parent's `CallContract` effects, counting attempts with no child |
| `address`, `selector` | Requested target and method as decimal strings |
| `status` | `success`, `panic` or `not_entered` |
| `committed` | True only when this invocation and every ancestor succeeded and the root committed |
| `exclusive` | Work in this frame's own VM |
| `inclusive` | Exclusive work plus inclusive work of all entered children, whatever the outcome |

Rows follow call order, parent before children. The first child of the
second child has path `[1,0]`. This identifies reentry and repeated calls
to the same address. For a call that ran out of gas before entering a
child, both sets of counters are `null`. A failed execution that entered
the VM has measured counters even though it did not commit.

Each set of counters gives `steps` inside the entry call, `builtins` as
instance counts by name and `memory_holes`. A missing builtin means zero.
The step count excludes the entry wrapper, as in the original root report.
Memory holes come from the VM's execution resources for the full frame,
including its wrapper. They are added across separate VMs and do not
measure peak memory. Candidate counts are recorded before any
`--compact-products` normalization of the root report.

The [scenario tests](../../tools/check_runner_scenarios.py) reconcile
each sum, including caught panics and outer rollbacks. These optional
measurements stay outside effects and their digests. They change no gas
charge or comparison and do not prove a CPU trace.

### Run the vault example

Use the release `ERC4626Mock` and `ERC20Upgradeable` classes from
[OpenZeppelin 4.0.1](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45)
built with Scarb 2.22.0. Set `VAULT` and `ASSET` to their Sierra class files.
The [fixture generator](vault_scenario.py) computes pins for the files you
supply. Review both identities before relying on the output.

```sh
hc-oracle class-inputs "$VAULT" -o vault-inputs
hc-oracle class-casm "$VAULT" -o vault.stock.json
hc-oracle class-casm "$ASSET" -o asset.stock.json
python3 -I bench/contracts/vault_scenario.py "$VAULT" vault.stock.json \
  "$ASSET" asset.stock.json > vault.calls.json
build/runners/release/o2-run contract vault-inputs/input.sierra.json \
  --class "$VAULT" --stock vault.stock.json --entry-costs vault-inputs/input.entries.json \
  --scenario vault.calls.json > vault.report.json
python3 -I bench/contracts/vault_scenario.py "$VAULT" vault.stock.json \
  "$ASSET" asset.stock.json --check vault.report.json
```

Add `--compact` to both Python commands to stop after `total_assets` changes
from zero to 250. The full scenario includes a deposit, a withdrawal and
rejected operations. It checks the allowance and token balance after a
token panic that follows an allowance write, then after a successful token
transfer followed by a vault panic. These are observations for the supplied
classes, caller and calldata.
