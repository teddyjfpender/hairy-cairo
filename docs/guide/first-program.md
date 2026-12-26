# Certify your first program

In this page you compile a small program, read what is proved about it, run it, see a refusal, and use the
official front end.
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

`hc run` runs the certified code in the official Cairo VM. It compares the files with the report in the directory, and it
trusts that report. So use a directory that only you can write.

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
      Correct the program. The official Cairo 2.22.0 compiler refuses it too: error[E2042]:
      Unexpected return type. Expected: "u32", found: "felt252". (at wrong.cairo:2:5)
...
exit code 1
```

The report names the place, the reason, and what the official compiler says about the same program.

## The official front end

`hc certify` uses a front end of our own to turn Cairo into Sierra. It does not support all of Cairo yet. For example, it
does not know `pow`. Save this program as `power.cairo`:

```cairo file=power.cairo
use core::num::traits::Pow;

fn main() {
    println!("{}", 2_u32.pow(10));
}
```

```sh
hc certify power.cairo; echo "exit code $?"
```

```text
NOT CERTIFIED
...
exit code 1
```

The official Cairo compiler accepts the program, and the indented line is the command to use. `hc` never does this
without the option, because you get less with it:

```sh
hc certify power.cairo --frontend upstream -o power
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm
  The Cairo source is NOT covered.
...
  Input: power.cairo (cairo file), Cairo 2.22.0
...
```

The official compiler made the Sierra, and everything after that is compiled and checked as before. So **nothing is proved
about your Cairo source**, and no option can change that for this command. The Sierra is the one that you trust with
Scarb too. Run it:

```sh
hc run power 2>&1 | head -n 1
```

```text
1024
```

The report also names the assumption `external_debug`: the checker does not look at what a program prints.

For a Scarb project, give the same option: `hc certify . --frontend upstream` in its directory. `hc` needs
[Scarb 2.22.0](install.md#build-a-scarb-project) for it.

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
