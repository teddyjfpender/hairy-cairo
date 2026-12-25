# Certify your first program

In this page you compile a small program, read what is proved about it, run it, and see a refusal.
It takes about five minutes after [the installation](install.md) or [the download](download.md).

Run the commands from the root of the hairy-cairo checkout or of the unpacked download:

```sh
export PATH="$PWD/build/bin:$PATH"
mkdir -p build/guide
cd build/guide
```

## Certify a program

Save this program as `total.cairo`. It adds the numbers from 1 to 10.

```cairo file=total.cairo
fn main() -> felt252 {
    let mut total = 0;
    let mut i = 1;
    while i != 11 {
        total += i;
        i += 1;
    }
    total
}
```

`hc certify` compiles it and runs every check. The option `-o` keeps the compiled files in a new directory. If you
repeat this page, remove the old one first with `rm -r total`, because nothing is overwritten.

```sh
hc certify total.cairo -o total
```

The report has five parts. The first one is the answer:

```text
CERTIFIED: Sierra to CASM
  Claims: lowered-to-sierra, sierra-to-casm, typed-family, source-to-sierra
  The Cairo source is covered only up to Sierra, by a proof of its own.
  Note: hc made the code that was checked. It is in total. The code that Scarb or the
    official compiler makes from the same source is other code, and this report does not
    cover it.
  Note: The file was read with edition 2023_01, like the official compiler does for a single
    file. This edition ignores a missing `pub`, so a Scarb project can refuse the same code.
    Choose another one with --edition.
  Input: total.cairo (cairo file), Cairo 2.22.0
...
```

*Sierra* is the form of a program between Cairo and machine code. *CASM* is the machine code that the
Cairo virtual machine (VM) runs. So the main proof is about the second half of the compilation. This program is
simple, so there is also a proof about the first half: `source-to-sierra`. No theorem joins the two here, and with
a gas counter the first one needs a run that starts with enough gas. For most programs the report says that the
Cairo source is not covered.

The first note is important. `hc` compiled your file itself, and the report is about that code. If you deploy what
`scarb build` makes from the same file, this report says nothing about it.

The other parts are:

| Part | What it tells you |
| --- | --- |
| `What is proved` | Each *claim*, which is a fact that a check has proved, with its limits |
| `What the proofs assume` | Facts that the proofs use and do not prove |
| `Checks` | Every check, with the reason if it refused |
| `What this report does not cover` | What you must not read into the result |

[Read a report](read-a-report.md) explains every word that can appear there.

## Run it

`hc run` runs the certified code in the official Cairo VM:

```sh
hc run total
```

```text
total::total::main() = 55
  129 steps, 13570 gas
  This was the certified code in total. A run shows one case and proves nothing.
```

It also compiles and runs a file, without any check, which is quick while you write a program. A function with
parameters takes its values as in Cairo, and `--entry` names a function other than `main`. Save this program as
`shop.cairo`:

```cairo file=shop.cairo
fn checkout(prices: Array<u32>, coupon: bool) -> u32 {
    let mut total = 0;
    for price in prices {
        total += price;
    }
    if coupon {
        total - 5
    } else {
        total
    }
}
```

```sh
hc run shop.cairo '[10, 20]' true
hc run shop.cairo '[]' true; echo "exit code $?"
```

```text
shop::shop::checkout([10, 20], true) = 25
...
shop::shop::checkout([], true) panicked: 'u32_sub Overflow'
  raised in shop::shop::checkout
...
exit code 1
```

Neither command can know what you *want* the program to do. Write tests for that, and run them with `scarb test` or
Starknet Foundry (`snforge test`).

`println!("{x:?}")` shows a value inside a function while you look for a fault. It works for numbers, texts, arrays,
tuples, `Option`, `Result`, and your own types with `#[derive(Debug)]`.

The directory `total` has all the files:

```sh
ls total
```

```text
casm.json
cert.json
costs.json
gas.json
lir-cert.json
lir.json
program.cairo
report.json
sierra.json
```

## Check it again without the compiler

The proof does not depend on the compiler. Anybody who has the files can ask the checker alone:

```sh
hc-check sierra-casm-complete total/sierra.json total/casm.json total/cert.json \
  --meta total/gas.json --costs total/costs.json | grep -o 'accepted: [^;]*;'
```

```text
accepted: sierra-casm v1 (complete), 75 certified, 15 glue, 0 uncertified, 3 hint sites checked, proof scopes [gas_metadata=6, range_check=2, allocation=1];
```

`cert.json` is the *certificate*: notes from the compiler that tell the checker which piece of CASM belongs
to which Sierra statement. The checker does not trust them. It refuses a certificate that does not fit.

## See a refusal

Save this program as `wrong.cairo`. It returns a `felt252` where it promises a `u32`.

```cairo file=wrong.cairo
fn main(x: felt252) -> u32 {
    x + 1
}
```

```sh
hc certify wrong.cairo; echo "exit code $?"
```

```text
NOT CERTIFIED
  wrong.cairo: refused at Cairo to Sierra
  Input: wrong.cairo (cairo file), Cairo 2.22.0
  Help: docs/guide/read-a-report.md explains every part and every word.

Program: wrong.cairo, edition 2023_01
  Refused at Cairo to Sierra: FE-SEM-1: expected core::integer::u32, found core::felt252
      at wrong.cairo:2:5
      Look at this place first. If it is right, the fault can also be in the front end of
      hc, which does not know all of Cairo. The official compiler decides: hc-oracle
      compile wrong.cairo --edition 2023_01 -o wrong.sierra.json
...
exit code 1
```

## Ask for a stronger claim

For some simple programs, one proof goes from the Cairo source to CASM. Save
this one as `double.cairo`:

```cairo file=double.cairo
fn main(x: felt252) -> felt252 {
    x + x
}
```

With `--require`, the command fails if a claim is not reached:

```sh
hc certify double.cairo --require source-to-casm-exact
```

```text
CERTIFIED: Cairo source to CASM (exact)
  Claims: lowered-to-sierra, sierra-to-casm, typed, typed-family, source-to-sierra,
    source-to-casm-honest, source-to-casm, source-to-casm-exact
...
```

*Exact* means that a run exists for every input and gives the result of the source. The report also names the
functions that the claim covers, here `double::double::main`.
[Read a report](read-a-report.md#strengths) explains the other strengths.

The first program does not get that far. The checker proves its results only up to the addresses of new
memory, so `typed` fails and `typed-family` holds:

```sh
hc certify total.cairo --require typed-family > /dev/null; echo "exit code $?"
hc certify total.cairo --require typed | head -n 2
```

```text
exit code 0
NOT CERTIFIED
  total.cairo: the required claim typed was not reached
```

## Next

* [Certify a contract](certify-a-contract.md)
* [Use hc certify in CI](ci.md)
* [Optimize for gas](optimize.md)
