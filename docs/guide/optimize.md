# Optimize for gas

`hc optimize` looks for a cheaper form of a compiled program. It keeps a change only if the checker accepts
it. `hc verify` checks the result again, for somebody who does not trust the optimizer.

Read this first, because the word "cheaper" has two meanings:

| | Steps | Gas |
| --- | --- | --- |
| What it is | What the Cairo virtual machine (VM) does, one instruction at a time | What the program charges to its own gas counter |
| Who pays | Whoever proves the run | The caller of a contract |
| What this build can lower | Steps, for programs that run **off-chain** | Nothing. See [Contracts](#contracts-and-never-dearer). |

Off-chain means that you run and prove the compiled code yourself. Starknet compiles a contract from its
Sierra and ignores other CASM. So the output of this page **cannot be deployed**, and it does not lower a
transaction fee.

## A program without gas

Run these commands from the root of the hairy-cairo checkout:

```sh
export PATH="$PWD/build/bin:$PATH"
mkdir -p build/guide
hc optimize bench/o1/workloads/felt_loop.cairo --no-gas --require-complete --require-rewrite \
  -o build/guide/loop 2> /dev/null | grep -o '"rewrites":[^]]*]'
```

```text
"rewrites":["o1-loop","o2","power"]
```

The [program](../../bench/o1/workloads/felt_loop.cairo) has one loop. Compare the steps before and after:

```sh
o2-run run build/guide/loop/base.sierra.json --arg 1000 | grep -o '"status.*'
o2-run run build/guide/loop/base.sierra.json --casm build/guide/loop/output.ir.json --arg 1000 \
  | grep -o '"status.*'
```

```text
"status":"success","steps":8011,"values":["1186455801316998552436353814639304052132229156694150005755800560588816111555"]}
"status":"success","steps":372,"values":["1186455801316998552436353814639304052132229156694150005755800560588816111555"]}
```

This loop is a very good case. Other programs can gain much less, or nothing. The new code is also longer, so for
a small input it can take *more* steps. Measure with your own inputs.

Check the result with the original source, which you choose yourself:

```sh
hc verify build/guide/loop --against bench/o1/workloads/felt_loop.cairo \
  --no-gas --require-complete --require-rewrite > /dev/null 2>&1 && echo verified
```

```text
verified
```

| Option | What it does |
| --- | --- |
| `--no-gas` | Compile without a gas counter. You must say so, because it is another program. |
| `--require-complete` | Fail if a step from Sierra to CASM is not proved completely |
| `--require-rewrite` | Fail if no change was accepted |
| `--reject-external` | Fail if a proof uses an assumption named `external_*` |

Use the same options for `hc optimize` and `hc verify`.

## A program that keeps its gas

With `--preserve-gas`, the Sierra and all of its charges stay as they are. Only the CASM gets shorter. You
give the table of gas costs, because the checker must not take it from the optimizer:

```sh
hc-oracle compile conformance/corpus/amm_swap/program.cairo -o build/guide/swap.json
hc-oracle gas-costs build/guide/swap.json -o build/guide/costs.json
hc optimize build/guide/swap.json --sierra --preserve-gas --costs build/guide/costs.json \
  --require-rewrite -o build/guide/swap > /dev/null 2>&1
hc verify build/guide/swap --against build/guide/swap.json --sierra --preserve-gas \
  --costs build/guide/costs.json --require-rewrite > /dev/null 2>&1 && echo verified
o2-run run build/guide/swap.json --available-gas 448920 \
  | grep -oE '"(gas_consumed|status|steps)":[^,]*'
o2-run run build/guide/swap.json --casm build/guide/swap/output.ir.json --available-gas 448920 \
  | grep -oE '"(gas_consumed|status|steps)":[^,]*'
```

```text
verified
"gas_consumed":"384120"
"status":"success"
"steps":3116
"gas_consumed":"384120"
"status":"success"
"steps":2984
```

The gas is the same and the steps are fewer. With one unit of gas less, both programs panic.

## What is checked, and what is not

* The step from Sierra to CASM of the *original* program is proved as in [`hc certify`](read-a-report.md#claims).
* Each change has its own check. Some of these checks compare the code with a fixed pattern. The pattern itself
  is trusted and not proved. [The optimizer reference](../reference/optimizer.md) says which.
* Nothing proves that the new program takes fewer steps. That is a measurement on your input.
* Some changes for programs without gas use more range checks, which also cost something to prove.

## When nothing changes

Without `--require-rewrite`, the command keeps the original code if it finds nothing better, and exits with 0. The
report then has `"rewrites":[]`. With the option it fails. Both are normal. The optimizer knows a
limited set of patterns, and your program may not have one of them.

## Contracts and "never dearer"

**This build does not have this option.** `hc optimize --contract` is in development. This part explains the
promise, so that you can judge if it is useful for you.

A contract can only get cheaper if its *Sierra* changes, because the network compiles the Sierra. The
command takes the Sierra of a class and the price of each entry point:

<!-- needs: hc optimize --contract -->
```sh
hc-oracle class-inputs my_contract.contract_class.json -o inputs
hc optimize inputs/input.sierra.json --contract --entry-costs inputs/input.entries.json -o cheaper
hc verify cheaper --against inputs/input.sierra.json --contract --entry-costs inputs/input.entries.json
```

"Never dearer" means: take any run of the new program. At every request to Starknet and at the end, it has at
least as much gas left as the old program has at the same place. This holds on every path, and not only for the
runs that somebody measured. A change that makes one path dearer is refused, even if it saves gas on others.

**The promise stops where the old program runs out of gas.** This means that the old program cannot pay for its
next part, or that a contract which it calls reports that it ran out of gas. The new program can have more gas
left there, so it can run on. After that point it can

* succeed where the old program failed,
* make calls that the old program never reached,
* fail later, and use *more* gas than the old program did.

So "never dearer" does not say that a failing call costs less. If your contract or its callers rely on a call
that fails for lack of gas, keep the original.

Other limits:

* The new class has another class hash. For the network it is another contract, with other limits for the gas
  that a call needs.
* The promise is about the meaning of the Sierra. The step from there to CASM is a separate proof, and nothing
  connects the two yet.
* It takes the prices of the official compiler as given.
* It assumes that a contract that you call with more gas answers the same and gives the extra gas back. A
  contract that reads its own gas can break this.
* A program that reads its remaining gas itself is refused.
* The gas of a program is not the whole fee of a transaction.
