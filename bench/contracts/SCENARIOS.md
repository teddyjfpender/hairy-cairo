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
