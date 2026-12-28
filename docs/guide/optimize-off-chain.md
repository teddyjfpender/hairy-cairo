# Optimize an off-chain program

You get CASM that can take fewer steps in the Cairo virtual machine (VM), and a check of each change. The optimizer knows a limited set
of patterns, so it can also find nothing. **You cannot deploy the result.** It is for programs that you run and prove yourself. Starknet
compiles a contract from its Sierra and ignores other CASM, so nothing here lowers a transaction fee. For a contract, read [Look for a cheaper class](optimize.md).

`hc optimize` keeps a change only if the checker accepts it. `hc verify` checks the result again, for somebody who does not
trust the optimizer. **Use them only on projects whose build you would run.** For a Scarb project they start Scarb, and that
[can start programs](../reference/conventions.md#projects-from-somebody-else) that the project names.

## A program without gas

Run these commands from the root of the hairy-cairo checkout or of the unpacked [download](download.md):

```sh
export PATH="$PWD/build/bin:$PATH"
mkdir -p build/guide
hc optimize bench/o1/workloads/felt_loop.cairo --no-gas --require-complete --require-rewrite \
  -o build/guide/loop 2> /dev/null
```

```text
hc optimize: optimized, written to build/guide/loop
  proved     the CASM of the original program follows its Sierra, under the assumptions of the checker
  unknown    whether the new CASM does the same: a checker accepted each change, and no theorem covers a whole change
  size       98 words of CASM
  rules      loop (checked by o1-loop), o2 (checked by casm-o2), power (checked by casm-power)
Check it with hc verify and your own source. docs/reference/optimizer.md says what each check covers.
next: run your own inputs with both programs, because no check compares the steps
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
  --no-gas --require-complete --require-rewrite 2> /dev/null | head -n 1
```

```text
hc verify: build/guide/loop passes, optimized
```

`hc verify` ends with exit code 1 if a check refuses the files. `--json` prints the full report of both commands.

| Option | What it does |
| --- | --- |
| `--no-gas` | Compile without a gas counter. You must say so, because it is another program. |
| `--require-complete` | Fail if a step from Sierra to CASM is not proved completely |
| `--require-rewrite` | Fail if no change was accepted |
| `--reject-external` | Fail if a proof uses an assumption named `external_*` |

Use the same options for `hc optimize` and `hc verify`. With another source or other options, `hc verify` stops with
[`other-input`](../errors.md) and says what differs.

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

## Which front end to use

A front end turns the Cairo source into Sierra. `hc` has its own one, and it is the default for a Cairo file. **If gas
matters to you, start from the official front end, and then use the optimizer.** On random programs with much
arithmetic, our front end used about a quarter more gas than the official one, and it was never cheaper. The
optimizer does not promise to win that back. [The reference](../reference/coverage.md#status-reports) has the
numbers.

| Your input | What to do |
| --- | --- |
| A contract | Build it with Scarb, and optimize the Sierra of its class, as in [Look for a cheaper class](optimize.md). Scarb uses the official front end. |
| A Cairo file or a Scarb project with one target, with `--no-gas` or `--preserve-gas` | Add `--frontend upstream` to `hc optimize` and to `hc verify` |
| A program that our front end refuses | The same. Without the option, `hc optimize` stops and prints the command to use. |
| A Cairo file with `--contract` | This always starts from our front end, and "never dearer" compares with the output of *that*. The option `--frontend` is refused. |
| A Sierra file from `hc-oracle compile` | This is already from the official front end |

## What is checked, and what is not

* The step from Sierra to CASM of the *original* program is proved as in [`hc certify`](read-a-report.md#claims).
* Each change has its own check. Some of these checks compare the code with a fixed pattern. The pattern itself
  is trusted and not proved. [The optimizer reference](../reference/optimizer.md) says which.
* Nothing proves that the new program takes fewer steps. That is a measurement on your input.
* Some changes for programs without gas use more range checks, which also cost something to prove.

## When nothing changes

Without `--require-rewrite`, the command keeps the original code if it finds nothing better, and exits with 0. The
report then says `unchanged`. With the option it fails with exit code 1. Both are normal. The optimizer knows a
limited set of patterns, and your program may not have one of them.

Next: [the optimizer reference](../reference/optimizer.md) lists every rule, with its checker and its limits.
