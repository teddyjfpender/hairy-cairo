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
