# Check a program with `hc certify`

`hc certify` compiles a Cairo program, runs every check that this build has, and says in
plain words what is proved and what is not. It works on three kinds of input:

<!-- not run: it names a file of yours -->
```sh
hc certify program.cairo
hc certify path/to/scarb/project
hc certify target/dev/my_contract.contract_class.json
```

`hc` uses its own front end for Cairo source. It does not support every program, for example none that calls `pow`. For
[such a program](#the-official-front-end) there is the option `--frontend upstream`.

[Install hairy-cairo](guide/install.md) first. A Scarb project also needs
[Scarb 2.22.0](guide/install.md#build-a-scarb-project). Only Cairo 2.22.0 is supported.

**Use it only on projects whose build you would run.** For a Scarb project it starts Scarb, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

This page is the reference: every option, check and field. [Certify your first
program](guide/first-program.md) is a shorter start, and [Read a report](guide/read-a-report.md) explains
each strength and refusal.

hairy-cairo is experimental. A certified program is not audited, and the report does not say
that it is safe to use.

## Words used here

| Word | Meaning |
| --- | --- |
| Sierra | The form of a program between Cairo source and machine code. |
| CASM | The machine code that the Cairo virtual machine (VM) runs. |
| checker | The program `hc-check`. It is written in Lean, and its rules are proved in Lean. |
| claim | One fact that a check can prove. Each claim has a name. |
| strength | How much an accepted check says about its claim. |
| assumption | A fact that a proof uses and does not prove. |
| admissible input | Arguments that fit the parameter types of a function, such as a number below 256 for a `u8`. A claim about them says nothing about other arguments. |
| stored file | One of a few source files that the checker knows by their exact text. We wrote a specification by hand for each one. |
| receipt | The answer of the checker, with the digests of the files that it read. |

## The answer

The first line is one of three results. Each has its own exit code.

| First line | Exit code | Meaning |
| --- | --- | --- |
| `CERTIFIED: ...` | 0 | The checker accepted the step from Sierra to CASM, and every claim that you required. |
| `NOT CERTIFIED` | 1 | The compiler or the checker refused the program, or a required claim was not reached. |
| `ERROR: this run proves nothing` | 2 | A tool is missing, crashed or ran out of time, or an answer did not fit the files. |

A refusal is a normal answer. Often the program is correct and the checker has no rule for it yet.
The report gives the reason, and the file, line and column if they are known:

```
Program: type.cairo
  Refused at Cairo to Sierra: FE-SEM-1: expected core::integer::u32, found core::felt252
      at type.cairo:2:18
```

The first line also names the range of the proof. `Sierra to CASM` means that **the Cairo source
is not covered**. Most programs have this range today. `Cairo source to CASM` is followed by the
strength of the proof. If two checks reached it, the line has both strengths, separated by a semicolon.

Places in the source help you to read a refusal. They come from the compiler. Nothing proves them.

A line that starts with `Note:` says which code the report is about. `hc` compiles your source itself, and the checks
are about the code that it made. `scarb build` makes other code from the same source, and the report does not cover
that code. The option `-o` writes the checked code to a directory, and [`hc run`](guide/first-program.md#run-it) runs
it. For a [contract class](guide/certify-a-contract.md) this is different: the Sierra is the one in your file.

A warning, such as an unused variable, does not stop a program. The report lists it. In a Scarb project with
`allow-warnings = false`, a warning is a refusal, as it is for Scarb.

### The edition of a file

A Scarb project names its edition of Cairo in `Scarb.toml`. A single file has none, so `hc certify` uses `2023_01`, as
the official compiler does. That edition ignores a missing `pub`. A program can therefore pass as a file, and Scarb can
refuse it in a project with a later edition. The reverse happens too: since `2025_12` a member that you read through a
snapshot has its own type, and before it was a snapshot, so `*point.x` is right in one edition and wrong in the other.
If a file is refused and it compiles in another edition, the report says so. Name the edition of your project to see what it would say:

<!-- not run: it names a file of yours -->
```sh
hc certify program.cairo --edition 2025_12
```

## The claims

Every certified program has `sierra-to-casm`. The other claims are extra.

| Claim | What it says | What it does not say |
| --- | --- | --- |
| `sierra-to-casm` | If a run of the CASM returns and meets the assumptions, its result is one that the Sierra function allows. The proof leaves one other case open: the Sierra run reaches an operation with a value of the wrong type. | That a run exists or ends |
| `lowered-to-sierra` | The Sierra matches the last form of the program inside the compiler | That this form matches the source |
| `typed` | Each Sierra function has exactly one result for each admissible input, and no value has the wrong type | That a run of the CASM exists |
| `typed-family` | The same, but addresses of new memory can differ. `typed` includes it. | Which addresses are used |
| `storage-safe` | Intermediate and return shapes for a paired class under `external_storage_gas` | Termination, uniqueness, or storage contents |
| `safe-typing` | Every value has the type that the Sierra program declares | That a result exists, or that there is only one |
| `source-to-sierra` | The Sierra follows the Cairo source | Anything about the CASM |
| `source-to-sierra-transfer` | A u128 transfer pays or panics with the exact debit or credit word | Other programs, memory that omits an append, or anything about CASM |
| `source-to-sierra-split` | A u128 [split fee](#check-a-split-fee-or-a-surcharge) debits the amount and deducts the fee from the payment | Other formulas, unrecorded array writes or CASM |
| `source-to-sierra-surcharge` | A u128 [surcharge](#check-a-split-fee-or-a-surcharge) adds the fee to the debit | Other formulas, unrecorded array writes or CASM |
| `source-to-casm` | The CASM follows the Cairo source in every accepted run, at the strength that the report prints | More than that strength |
| `source-to-casm-exact` | The same, with exact results | That the model of Cairo in the checker matches the official compiler |
| `source-to-casm-honest` | A weaker form of `source-to-casm`: only runs with an honest placement of memory. A report never has it alone, and shows it in a row of its own with its assumption `honest_placement`. | **Anything about other runs that a verifier accepts**, such as the packed runs of the official prover. It does not count as `source-to-casm`. |
| `finished-calls` | Take any call of the class, with any entry point, calldata, caller and gas, and any run of its CASM that ends and meets the assumptions. The Sierra program has a run with the same system calls in the same order, the same gas and the same result or panic. | That a call ends or succeeds, anything about messages from L1, or anything about the Cairo source |
| `finished-calls-listed` | The same, only for the entry points that the report lists | Anything about the other entry points |
| `contract-entry` | One selected metered entry under its stated assumptions and input restrictions | Other selectors or the history of the class |
| `contract-class` | An external class prover accepts every entry point of the class, alone and together, against its model of a Starknet call. This prover is off by default. | Anything about the Cairo source |
| `optimized-to-original` | Only with `--original`. The CASM of an optimized contract makes the same calls to Starknet as the **original Sierra** and returns the same result, and it always has at least as much gas left, up to where the original runs out of gas | **Anything after the original has run out of gas.** Also nothing about the use of builtins, the fee, the ABI or the Cairo source |

`optimized-to-original` is about two programs, and all other claims are about one. No other claim follows from it, and it
follows from none of them. It has one strength, `same calls and result, never dearer, until out of gas`.
If you proved a property of the original in Lean, [the guide](guide/keep-a-property.md) says when it
also holds for the optimized contract. That is no claim of a report.

The claims `finished-calls` and `finished-calls-listed` have the strength `calls that end`, and `contract-entry` and `contract-class` have `conditional`. The claims about the source have these strengths:

| Strength | Meaning |
| --- | --- |
| `exact` | The results are the same. For a claim down to CASM, a run exists for each input, and any other run that returns has the same result. |
| `exact, one run` | The same, for a program without input, whose only run was replayed. |
| `exact, stored file` | The same, but only because the file is a stored file. The meaning comes from its specification and not from a general reader. Any change of the file ends this proof. |
| `exact-words` | The same as `exact`, for a program that can panic. The words of the panic are the same too. |
| `panic-results` | The results are the same, but the data of a panic is not compared. Down to CASM, a run exists for each input. |
| `exact, no run shown` | Every accepted run has the result of the source, but the proof does not say that a run exists. |
| `exact-words, no run shown` | The same, for a program that can panic. The words of the panic are the same too. |
| `panic-results, no run shown` | The same, but the data of a panic is not compared. |
| `exact, honest placement` and the two others with these words | The row of `source-to-casm-honest`. The strength before the comma holds only for runs with an honest placement of memory. |
| `sound-only-words` | For a program with a gas counter. A result without a panic is the result of the source. A panic has the words of the source, or `Out of gas` where the source can run out of gas. Then the run started with less gas than the report's `gas_per_site` for each gas site up to there: each turn of a loop and each recursive call is one. A run with more gas has the result of the source. |
| `sound-only` | The same, but the words of a panic are not compared. |
| `recorded-transfer-words` | Every u128 triple has a Sierra run that records each array append. Every recorded run that returns gives the source result, including the word of a panic. |
| `recorded-split-fee` | Every input has a recorded Sierra run. Every recorded return gives the exact balances or first panic word and the range-check stop. |
| `recorded-surcharge-fee` | The same guarantee with the fee paid on top of the amount. |

Under each claim about the source, the line `Functions` lists the functions that it covers, by their full names in
the Sierra program. The check `source-names` found them: it reads the source and the Sierra, and each function of the
file must have exactly one Sierra function with its full name, and no other function of the file may be there. The
line `Other functions` names the rest of the Sierra program: loops, instances of generic functions, methods and
library code. They are told apart by their names alone, and the claim gives no result for them. In the JSON report these are the fields `functions` and
`parts`. For `source-to-sierra` the line `Runs`
says if the check also proved that every run stops. If not, the claim is only about runs that end.

## Which checks run

| Check | Runs for | Claim |
| --- | --- | --- |
| `second-backend` | every program | None. The Rust and the Haskell compiler must produce the same CASM. |
| `sierra-casm-complete` | every program | `sierra-to-casm` |
| `lir-sierra` | Cairo source | `lowered-to-sierra` |
| `sierra-casm-semantic` | Cairo source with gas | `typed` or `typed-family` |
| `sierra-casm-storage-safe` | Metered class and matching `--casm`, only on explicit request | `storage-safe` |
| `sierra-casm-safe` | Cairo source with gas, if the check above refuses | `safe-typing` |
| `sierra-casm-typed` | programs without gas, and contract classes | `typed` |
| `sierra-casm-outcomes` | the same, if the check above refuses | `typed-family` |
| `source-names` | one source file, without a module or a dependency | None. Without it, or if it names other functions, no claim about the source counts. |
| `source-check-metered` | one source file, with gas: a few simple forms, or a stored file | `source-to-casm-exact` |
| `source-check-open`, `source-prove`, `source-check` | one source file, without gas | `source-to-casm-exact` |
| `source-sierra` | one source file | `source-to-sierra` |
| `source-sierra-transfer` | one source file without gas, only on explicit request | `source-to-sierra-transfer` |
| `source-sierra-split` | one source file without gas, only on explicit request | `source-to-sierra-split` |
| `source-sierra-surcharge` | one source file without gas, only on explicit request | `source-to-sierra-surcharge` |
| `source-casm` | one source file | `source-to-casm-exact` for most programs that it accepts without a gas counter, and `source-to-casm` for the others |
| `finished-calls` | contract classes with a constructor or an external entry point, only on explicit request | `finished-calls`, or `finished-calls-listed` if some entry points are refused |
| `contract-entry` | contract classes, on request with `--entry` and `--casm` | `contract-entry` |
| `contract-class` | contract classes, only with an [external class prover](#the-claim-contract-class) | `contract-class` |
| `optimized-casm` | contract classes, with `--original` | `optimized-to-original` |
| `contract-source` | contract classes, only with [`--source`](#compare-a-contract-with-its-cairo-source) | None. It is experimental, and its reader of Cairo is tested and not proved. |

Each check has one of these states: `accepted`, `refused`, `not applicable`, `not available`,
`not run`, `failed` or `untrusted answer`.

`not available` means that this build of `hc-check` has no such check. For class and entry proofs there is
a separate program, which switches on when a program named `hc-class-check` is next to `hc`, or when
`HC_CLASS_CHECK` names one. See [the opt-in metered prover](spec/metered-calls.md#require-a-call-proof).

Use `--require contract-entry --entry KIND:0xSELECTOR --casm FILE` for one method.
Give `external`, `constructor` or `l1-handler` and a lowercase hex selector without leading
zeroes. Check the theorem and domain under `checks[id=contract-entry].receipt.entries[0]`.
The class prover must explicitly offer this claim on a row with an empty refusal reason,
`claim` equal to `contract-entry`, and nonempty `theorem` and `domain` strings.
A missing or refused row cannot grant the entry. A partial proof may accept a method
while refusing `contract-class`. The other rows and history verdict remain visible.
The metered adapter reports `scope: compiled-vm`. A VM call theorem does
not add either typed Sierra claim. Check `sierra-casm-typed` and
`sierra-casm-outcomes` separately for those compiler obligations.

### Calls of a contract

The check `finished-calls` runs only if you ask for it with `--require finished-calls` or `--require finished-calls-listed`,
because it takes time and needs more [assumptions](assumptions.md#calls-of-a-contract). It proves its claim entry point by
entry point. The theorem is `Certified.within` in
[the checker](../checker/HairyCairoChecker/Starknet/Sound.lean), and [chapter 26](spec/26-starknet-host.md#268-compiled-contract-classes)
explains it. The model of a call has the external entry points and the constructor, eleven system calls, the gas, and
the result or panic. It has no L1 handlers, so a class with one gets at most `finished-calls-listed`.

The status is `accepted` if at least one entry point is accepted. `reason` then names the refused ones, and each
entry of `entry_points` has its own answer. With `--require finished-calls` the run fails unless all are accepted.
With `--require finished-calls-listed` one is enough.

The claim is about every run that ends, and it needs no run as evidence. This command replays none.
`make test-contract-class` replays finished runs of the official test runner for contracts of ours.

### The claim `contract-class`

This is another and stronger claim, and `finished-calls` never counts as it. It needs a prover of its own for the whole
class, the program `hc-class-check` next to `hc`, or the one that the variable `HC_CLASS_CHECK` names.
Without that program the check says `not available`, and `--require contract-class` fails.
See [the opt-in metered prover](spec/metered-calls.md#require-a-call-proof) for the supported classes and domains.
[What you trust](#what-you-trust) has the rules for such a program.

`make require-contract-proofs` requires typed, outcome and whole-class acceptance together for every class.
Neither a selected entry nor `finished-calls` counts towards that gate, and `contract-source` does not either.

The command does not run `sierra-casm-funded` or the optimizer.

A certificate is about the CASM that `hc` makes. For a contract class the report also has the compiled class hash of this
code, as Starknet computes it since version 0.14.1 (`blake2s`) and before (`poseidon`). The hash covers more than the checks
do: the segments of the bytecode and the order of the entry points. So `hc-oracle` compiles the class with the official
library too, and the hash is only in the report if the bytecode and the entry points are the certified ones. The
[guide](guide/certify-a-contract.md#compare-the-compiled-class) says how to find this hash on the network.

To compare the compiled class of Scarb or of a node, give the file with `--casm`. The ordinary comparison checks the prime, the
bytecode, for each entry point the selector, the first word, the builtins and the order, and the segment lengths. This is a
comparison and not a proof. Hints and the version of the compiler are not compared, and no hash covers them. The proofs of
`hc-check` hold for any hints, but a class with other hints can fail to run.

In the ordinary receipt, `equal` and `not_compared` say how the file was compared with the certified code. That code has no segments, so
`not_compared` names the segment lengths. The field `official_class` says how the file compares with the class of the official
compiler: `segment_lengths` is `equal`, or `not compared` if that compiler did not make the certified code.

When you give `--entry`, require `contract-class` or a class prover supplies the class claim, `--casm` additionally compares
the entire metered image from `hc-oracle class-casm`, also with structured hints
and compiler version. Here `equal` includes hints, segment lengths and compiler version.
Only the legacy `pythonic_hints` rendering is ignored. This
profile never executes Python hints. A changed image cannot carry either call claim.
See [metered call evidence](spec/metered-calls.md) for replay and current limitations.

Use the compiled class as Scarb writes it. Its `prime` must be the Cairo field prime.
Words and selectors are unsigned `0x` strings below that prime. Uppercase hex digits and leading
zeros are fine. Offsets must be unsigned JSON integers. Signed decimal words belong to the compiler's
own intermediate file.
The comparison refuses repeated JSON keys, unknown kinds of entry point, and repeated selectors
within one kind. Violating one of these input rules gives exit code 2. Different code in a valid
file gives exit code 1.

## Check the panic words of a transfer

If a customer has too little money and the recipient is full, which error does the caller see?
Save this example as `send128.cairo`. Run the following commands from the root of a built checkout or of the
unpacked [download](guide/download.md).

```cairo file=send128.cairo
fn main(payer: u128, payee: u128, amount: u128) -> (u128, u128) {
    (payer - amount, payee + amount)
}
```

```sh
export PATH="$PWD/build/bin:$PATH"
hc certify send128.cairo --no-gas --require source-to-sierra-transfer -o transfer --json > report.json
hc-check source-sierra-transfer transfer/program.cairo transfer/sierra.json --no-gas --json > words.json
python3 - <<'PYTHON'
import json
with open('words.json') as f:
    receipt = json.load(f)
with open('report.json') as f:
    report = json.load(f)
checks = report['units'][0]['checks']
assert report['result'] == 'certified'
assert receipt['claim'] == 'HairyCairoChecker.V1.SourceSierra.Transfer.Exact'
assert receipt == next(c['receipt'] for c in checks if c['id'] == 'source-sierra-transfer')
print(receipt['policy'])
print(receipt['debit_panic'][0])
print(receipt['credit_panic'][0])
PYTHON
```

```text
recorded-transfer-words
39878429859763533771555484554338820190071
39878429859757942499084499860145094553463
```

The second command works with just your source and Sierra, before choosing any CASM.
It prints the digests, the function table and a receipt with policy `recorded-transfer-words`.
The full report includes the same receipt in the `source-sierra-transfer` row. It covers
each input from zero through 2^128 − 1.

* If the amount exceeds the payer's balance, the only panic word is `u128_sub Overflow`.
  This wins even when the other operation would also fail.
* Otherwise, if the recipient's new balance reaches 2^128, the only word is `u128_add Overflow`.
* Otherwise, the function returns the two new balances.

The receipt gives each word as a decimal felt in `debit_panic` or `credit_panic`.
The example also pins the full theorem name. The adapter checks the
`.V1.SourceSierra.Transfer.Exact` suffix, the fixed fields and the file digests.
A recorded run writes each appended word to its array. The ordinary Sierra relation
leaves that memory unspecified. The proof constructs a recorded run for every input
and covers every recorded run that returns. It requires this unmetered instruction
sequence, including the panic helpers. A different lowering can keep the ordinary
`source-to-sierra` claim and fail this check. No CASM claim changes.
See the [precise statement](spec/24-source-to-sierra.md#2422-the-transfer-claim).

### Check the Sierra file from Scarb

With the same function in a gas-disabled Scarb 2.22.0 library named
`send128`, run `scarb --offline build`. From the package directory run
`hc-check source-sierra-transfer src/lib.cairo target/dev/send128.sierra.json --no-gas --json`.
Keep the original IDs and debug information. The checker accepts the
three empty debug lists emitted by this Scarb version.

Compare `sierra_sha256` with the SHA-256 of that exact file. The receipt
from `hc certify` can have a different digest because the two compilers
number declarations differently. Each check proves the outcomes on its
own Sierra input. A successful comparison with `sierra-same` alone gives
no such result about the memory of an append.

### Use the result from Lean

Import `HairyCairoChecker.SourceSierra.Transfer.Observation`. In the
`HairyCairoChecker.V1.SourceSierra.Transfer` namespace,
`accept_public` takes a successful acceptance, the original parse
equality and the range-check base. It gives the public contract twice,
once for the Cairo source and once for the recorded Sierra returns.
[The contract](../checker/HairyCairoChecker/SourceSierra/Transfer/Public.lean)
uses only `Init`. A VM client on another Lean version can check the
same statement in its own environment. See [what to compare](spec/24-source-to-sierra.md#2423-public-transfer-observations).

## Check a split fee or a surcharge

An amount of 30 with a fee of 4 can mean two different payments.
If the payer spends 30, the recipient gets 26. If the payer spends
34, the recipient gets 30. Both credit 4 to the collector.

Save the first policy as `split128.cairo`.

```cairo file=split128.cairo
pub fn main(payer: u128, recipient: u128, collector: u128, amount: u128, fee: u128) -> (u128, u128, u128) {
    let remaining = payer - amount;
    let net = amount - fee;
    (remaining, recipient + net, collector + fee)
}
```

Save the second as `surcharge128.cairo`.

```cairo file=surcharge128.cairo
pub fn main(payer: u128, recipient: u128, collector: u128, amount: u128, fee: u128) -> (u128, u128, u128) {
    let gross = amount + fee;
    (payer - gross, recipient + amount, collector + fee)
}
```

Ask for exactly the policy you intend. Replay the check independently
on the original source and either compiler's original unmetered Sierra.

```sh
hc certify split128.cairo --no-gas --require source-to-sierra-split -o split --json > split.json
hc certify surcharge128.cairo --no-gas --require source-to-sierra-surcharge -o surcharge --json > surcharge.json
python3 - <<'PYTHON'
import json, subprocess
for name in ('split', 'surcharge'):
    with open(name + '.json') as f:
        checks = json.load(f)['units'][0]['checks']
    command = 'source-sierra-' + name
    receipt = json.loads(subprocess.check_output([
        'hc-check', command, name + '128.cairo', name + '/sierra.json', '--no-gas', '--json']))
    assert receipt == next(c['receipt'] for c in checks if c['id'] == command)
    assert receipt['claim'] == 'HairyCairoChecker.V1.SourceSierra.Fees.Exact'
    print(receipt['policy'], *receipt['operations'])
PYTHON
```

```text
recorded-split-fee payer-amount amount-fee recipient+net collector+fee
recorded-surcharge-fee amount+fee payer-gross recipient+amount collector+fee
```

For a Scarb build use `hc-check source-sierra-split src/lib.cairo target/dev/split128.sierra.json --no-gas --json`
or `source-sierra-surcharge` with the matching inputs. Compare the
receipt's `source_sha256` and `sierra_sha256` with the two files you
supplied. The adapter checks the suffix `.V1.SourceSierra.Fees.Exact`.
The example also pins the full theorem name. Local names may differ. The arithmetic, operand order and
tuple order must match the chosen example.

A caller sees three balances in argument order or the exact single
panic word of the first failure. A recorded Sierra return also gives
the number of attempted operations through its range-check pointer.
The source result alone can hide that distinction. Both claims stop
at Sierra and cover runs that record their array writes. See the
[Lean client and limits](spec/24-source-to-sierra.md#2424-fee-policies).

## Compare an optimized contract with the original

Give the new class, and the class from before the optimizer:

<!-- not run: it names a file of yours -->
```sh
hc certify cheaper.contract_class.json --original my_contract.contract_class.json
```

Choose the original yourself. The claim is about that file, so a wrong original makes it worthless. The run fails if
`optimized-to-original` is not reached. [The guide](guide/optimize.md#contracts-and-never-dearer) has a complete example.

The original must have Sierra 1.5 or later. The network compiles an older class with other settings, so its gas is not the
one that is compared here, and `hc` refuses the claim. The report shows the versions that the original names.

`hc` compares the entry points of the two classes: each selector must have the same kind and the same function. Then
`hc-check optimized-casm` compares the new CASM with the original Sierra. Its receipt has the digests of the original and
the new Sierra, of both tables of gas costs, of the CASM, its certificate, and the types of the operations. The two tables
must give each operation of the original the same price.

**The claim stops where the original runs out of gas.** There the original cannot pay for its next part, or a
contract that it calls reports `Out of gas`. After that place the new contract can succeed where the original fails,
make other calls, or use more gas.

The claim has [assumptions of its own](assumptions.md#original). One of them has places: at the statements of
`open_types` the checker has no rule for the type of a result or for its operands. The report names the operations and
functions. It also counts, for each entry point, how many of these statements it can reach. An entry point with none
needs no assumption about types inside the contract.

## Compare a contract with its Cairo source

**This is experimental, and it gives no claim.** With `--source FILE`, `hc certify` also compares the entry points of a class with the
contract as you wrote it in Cairo. It gives `hc-check contract-source` the same Sierra, CASM, certificate, gas costs and entry points
that the other checks got.

Take an entry point that is accepted, and a call of it that ends and meets the [premises](assumptions.md#calls-of-a-contract) in its row.
The CASM then does what our reader of Cairo understood from the source. That step is proved in Lean. **That the reader understands Cairo as
the official compiler does is trusted and tested, and not proved.** An accepted answer is no defence against somebody who writes a source to
deceive you.

Try it with the counter of the [guide](guide/certify-a-contract.md), from the root of the checkout or of the download:

```sh
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
cp -R docs/guide/examples/counter counter
(cd counter && "$HC_SCARB" --quiet build)
hc certify counter/target/dev/counter_Counter.contract_class.json --source counter/src/lib.cairo \
  --source-entry get,increase --json > counter.json
python3 - <<'PYTHON'
import json
with open('counter.json') as f:
    report = json.load(f)
found = report['units'][0]['contract_source']
print(report['result'], report['source_covered'], found['proved'])
for entry in found['entries']:
    print(entry['kind'], entry['name'], entry['accepted'], entry['reason'])
PYTHON
```

```text
certified False False
external get True None
external increase True None
```

If the source says something else, the exit code is 1, and the report names the entry point and the reason:

```sh
sed 's/self.value.read() + amount/self.value.read() - amount/' counter/src/lib.cairo > other.cairo
hc certify counter/target/dev/counter_Counter.contract_class.json --source other.cairo --source-entry get,increase > other.txt \
  || echo "exit code $?"
head -n 4 other.txt
```

```text
exit code 1
NOT CERTIFIED
  counter/target/dev/counter_Counter.contract_class.json: not accepted from the source:
  external increase: sierra: statement 208: system call `StorageWrite` differs from the one
  of the source
```

| Option | Effect |
| --- | --- |
| `--source FILE` | Require the comparison to accept every entry point of the class and the source. For a contract class only, with or without `--original`. |
| `--source-entry NAME` | Limit the requirement to the named entry points. Repeat it, or separate names by commas. An empty name is an error (exit code 2). |
| `--source-contract NAME` | The contract, if the file has several. |
| `--source-at NAME` | The module of the file, such as `my_package::token`. A file that uses `crate` paths or components needs it. |
| `--source-module NAME=VALUE` | Another file that the contract uses, such as a component: its module, `=` and the file. Repeat it. |

Without `--source-entry`, exit code 0 requires a certified class, a nonempty comparison and **every entry point accepted**.
`hc` matches the kind and selector of each row to the class and checks the selector against the name. A refused entry,
a missing entry on either side, an L1 handler or an unread component gives exit code 1. An inconsistent checker answer,
such as a repeated row, gives exit code 2.

With `--source-entry`, exit code 0 requires a certified class and acceptance of every named entry. Other rows may be
missing or refused. Use this for a narrower review, such as checking only `get` while working on `increase`.

A name that the source does not have, or that has a refused entry point, gives exit code 1. So does a checker without this check. A file that
is missing gives exit code 2. The reader refuses parts of Cairo that it does not know, and it knows no L1 handlers. That is no fault in your
contract. [Section 24.8](spec/24-source-to-sierra.md#248-entry-points-of-contracts) says what it reads.

With `--original`, the same class must also fit the original, or no entry point is accepted. This command does not ask the official
compiler whether it reads the source in the same way. The tool
[`cross_check_contract.py`](../tools/cross_check_contract.py) does that for a class that is not optimized.

Without `--source` the report has none of this. With it, each entry of `units` has the field `contract_source`:

| Field | Content |
| --- | --- |
| `status` | Whether this request passed. The row in `checks` keeps the original `hc-check contract-source` receipt. That checker can accept a partial comparison that `hc certify` refuses. |
| `requested_scope` | `every-entry-point` by default, or `named-entry-points` with `--source-entry` |
| `complete` | True only if the checker accepted the comparison of all entries and left no component unread. This says how much was compared. The source reader is still trusted. |
| `experimental`, `proved` | Always true, and always false |
| `meaning`, `help` | What an accepted entry point says, and for a refusal what to look at, as text |
| `files`, `contract` | The files with `module`, `path` and `sha256`, and the name of `--source-contract` or `null` |
| `entries` | The entry points of the source: `kind`, `selector`, `name`, `accepted`, the `reason` against it, its `premises`, and the `summary` if the source is one with a [proved summary](guide/properties.md#start-from-the-cairo-source-instead). The reader calls each function `external` that is no constructor, also an L1 handler |
| `required` | Each `name` of `--source-entry`, and whether it is `accepted` |
| `not_in_source` | Entry points of the class that are not shown to be in the source, such as L1 handlers |
| `unread` | Parts of the source that the reader left out, with the reason |

The check offers no claim. `claims`, `source_covered` and `proved` are as without the option.

## The official front end

A front end turns Cairo source into Sierra. The one of hairy-cairo, `hc-hs`, is the default. It refuses programs that use
a part of Cairo which it does not know, such as `pow`.

After such a refusal, `hc` gives the same files to the official Cairo 2.22.0 front end in `hc-oracle`. If that one accepts
them, the report has the exact command to use it. If it refuses them too, the report shows its first error. The result is
`NOT CERTIFIED` in both cases: `hc` never changes the front end alone.

<!-- not run: it names a file of yours -->
```sh
hc certify program.cairo --frontend upstream
```

With this option:

* Every claim starts at Sierra. **No claim is about the Cairo source**, and none is about the lowered form. The checks
  for these claims do not run. `--require` with such a claim is an error.
* The official front end gets the text that `hc` read. It opens no file except the core library.
* Warnings do not stop it, and the report lists them.
* Everything after the Sierra is the same as for our front end: both of our compilers, the certificate and the checker.

Without a Scarb project, a file is compiled for the edition `2023_01`, like with the official `cairo-run`, or for the one
that you give to `--edition`. In a project, the edition, the version, the dependencies and the features come from Scarb.

## Use it in CI

Name the claims that you need. The exit code is 1 when one of them is not reached:

<!-- not run: it names a file of yours -->
```sh
hc certify . --require typed-family --report certify.json
```

[Use hc certify in CI](guide/ci.md) has a complete example file. For a contract, start from
[examples/contract.yml](guide/examples/contract.yml).

| Option | Effect |
| --- | --- |
| `--require CLAIM` | Fail when the claim is not reached. Repeat it, or separate names by commas. |
| `--original FILE` | Compare the contract class with this one, from before it was optimized. This also requires the claim `optimized-to-original`. |
| `--source FILE` | Experimental: also compare the class with the [Cairo source](#compare-a-contract-with-its-cairo-source). This gives no claim. The options `--source-*` belong to it. |
| `--reject-external` | Fail when the proof uses an assumption named `external_*`, such as the replies of system calls. |
| `--edition NAME` | The edition of a single file: `2023_01` (the default), `2023_10`, `2023_11`, `2024_07` or `2025_12`. |
| `--frontend FRONTEND` | `native`, which is the default, or `upstream` for the [official front end](#the-official-front-end). Not for a class. |
| `--no-gas` | Compile without a gas counter. This is another program. More checks can accept it. |
| `--casm FILE` | For a contract class, also compare this compiled class (`*.compiled_contract_class.json`) with the code that was checked. A difference gives exit code 1. The [metered call comparison](#the-claim-contract-class) also checks structured hints and compiler version. |
| `--entry KIND:0xSELECTOR` | Select one method with `--require contract-entry` and `--casm FILE`. |
| `--json` | Print the report as JSON. |
| `--report FILE` | Also write the JSON report to a file. |
| `-o DIR` | Write the compiled files, the certificates and the report to a new directory. Nothing is written if the program is not certified. |
| `--timeout SECONDS` | Stop each tool after this time. The default is 600. |
| `-p PACKAGE`, `--profile NAME` | Choose packages and the profile of a Scarb project. |
| `--allow-stale` | Accept a class file that is [older than its source](errors.md#a-class-file-that-is-older-than-its-source), with a warning. |

A Scarb project can have several targets. All of them must be certified, and the claims of the report
are the ones that every target has. Libraries and executables are supported, without any other compiler plugin. To
check a Starknet contract, build it with Scarb and give the class file to this command.

For an executable, the report covers the functions of your source. Scarb adds a function around each one that has the
attribute `#[executable]`. That function is **not** part of the program that is checked.

A failed extra check does not change the result unless you require its claim. The report still shows
it as `failed`.

## The JSON report

The field `format` is `hc-certify/v1`. The name changes when a field is removed or gets another
meaning. New fields can appear without a new name, so ignore the ones you do not know. Absent facts
are `null`.

| Field | Content |
| --- | --- |
| `format`, `hc`, `cairo` | The version of this format, of `hc` and of Cairo |
| `input` | `path`, `kind` and `original`, which is the path of `--original` or `null`. `original_versions` has the versions that the original names. For a class, `versions` has the versions of `sierra` and `compiler` that the class names. Nothing checks them. `identity` has the `class_hash` and the `file_sha256` of the class. `source_check` says [whether the class file still belongs to its source](errors.md#a-class-file-that-is-older-than-its-source). |
| `programs` | The programs `hc`, `hc-check` and `hc-oracle` of this run, each with its `sha256`, and the `commit` of `hc` if the build knew it |
| `overrides` | The variables such as `HC_CHECK` or `HC_HOST_RUN` that replaced a program or the core library in this run, each with `name` and `value` |
| `frontend` | `native` or `upstream`. `null` for a class. |
| `result`, `exit_code` | `certified` and 0, `not-certified` and 1, or `error` and 2 |
| `reasons` | Why the program is not certified, as text |
| `notes` | What to know before the result: which code was checked, and which edition the file was read with |
| `code`, `next` | For an error, its [code](errors.md) and the next step as text. A refusal has a `next`, too, if there is advice for it. |
| `suggestion` | `null`, or a `text` and a `command`. It is there if our front end refused a program and the official one accepts it. |
| `claims` | The claims that every program in the input has |
| `required` | Each required `claim`, whether it was `reached`, and the selected `entry` for `contract-entry` |
| `reject_external` | Whether that option was used |
| `source_covered` | True when one of the claims is about the Cairo source |
| `production` | Always false. No result of this command is meant for production. |
| `units` | One entry for each program |
| `not_covered` | What the report does not say, as text |

Each entry of `units` has these fields:

| Field | Content |
| --- | --- |
| `name`, `metered` | The program, and whether it has a gas counter |
| `edition` | The edition of the Cairo source. `null` for a class. |
| `warnings` | The warnings of the front end, each with `text` and `place` |
| `refusal` | `null`, or the `stage`, `reason`, `help` and `place` of a refusal by the compiler |
| `functions`, `statements` | The size of the Sierra program |
| `entry_points` | For a class: `kind`, `selector`, `name`, `false_name`, the index of the Sierra `function`, `function_id`, `statement`, `offset`, `finished_calls`, `reason` and `open_assumptions`. `function_id` and `statement` are the ID and the entry statement in Sierra, and `offset` is the word offset in CASM. `finished_calls` says whether the check `finished-calls` accepted this entry point, and `reason` why not. It is `null` if nobody asked for that check, or if it gave no answer. It says nothing about the claim `contract-class`. A `name` always has this selector, because the selector is a hash of the name. A `false_name` is one that the class gives the function although its hash is another selector. `open_assumptions` counts, for each assumption, the places that are not closed in the functions that this entry point can reach by calls. |
| `official_refusal` | For a contract class: why the official compiler makes no compiled class of it, or `null`. Then nobody can declare the class if the network compiles it in the same way, and the report starts with a warning. The claims are still true for the functions. |
| `compiled_class_hash` | For a contract class: the hash that the network has for the certified code, as `blake2s` and `poseidon`. `basis` is `compared`, or `unknown` with a `reason`. Null for other inputs |
| `sources`, `sha256` | SHA-256 digests of the source files and of the compiled files. The source files are all that the `mod` lines lead to, also a file that `#[cfg(test)]` leaves out. |
| `proved` | For each accepted check, with a second row for `source-to-casm-honest` if the check gives that claim: `claim`, `strength`, `checked_by`, `proved`, `limits`, `premises`, `functions`, `headroom`, `gas_per_site`, `runs`, `theorem`, `entry_points`. `premises` names the assumptions that only this claim needs. `entry_points` lists what a claim about calls covers. |
| `assumptions` | For each assumption: `name`, `external`, `text`, and for one with places also `count`, `closed` and [`places`](#the-places-of-the-assumptions) |
| `checks` | For each check: `id`, `status`, `reason`, `help`, `place`, `claims`, `offers`, `receipt` |
| `contract_source` | Only with `--source`: the [comparison with the Cairo source](#compare-a-contract-with-its-cairo-source). It is no claim. |

A `place` has `file`, `line`, `column`, `function` and `inside`. Lines and columns start at 1.
`inside` names a library function when the place is a call to it.

### The places of the assumptions

An assumption with a `count` belongs to single operations of the program. Each row of `places` has:

| Field | Where it comes from |
| --- | --- |
| `count`, `statements` | **The checker.** It lists the Sierra statement of each assumption, and `hc` compares the list with the counts in the receipt. |
| `closed` | **The checker proves it.** At so many of these places the program itself makes sure of the assumption, so nobody else has to. Only `deferred` can be closed. Theorem: `HairyCairoChecker.V1.Discharge.deferred_discharged`. |
| `operation`, `function_index` | Read from the Sierra program that was checked |
| `function`, `file`, `lines` | The debug data of the program or class. **Nothing checks them.** They are null or empty if the class has none. |

A row that is not closed is an assumption of the proof. It is not a fault in the program. `open_assumptions` of an
entry point follows the calls in the Sierra program, whether or not a run can take them.

A wrong option also ends with exit code 2, but it prints a usage message in place of a report. With `--json` that
is an [error as JSON](errors.md#for-programs).

## What you trust

The report repeats a claim only if the receipt is, byte for byte, the one that the checked files must
give. A forged, old or incomplete receipt gives an error. So does an acceptance with any warning next
to it. [The tests](../tools/test_certify.py) replace each tool with one that lies, crashes or hangs.

These limits remain:

* You trust the program `hc-check`. A changed `hc-check` can lie. Use programs that you built, and unset
  the variables whose names start with `HC_`, because they replace the installed programs. The report names each
  one that was set, but it cannot say what the other program does.
* Some facts in a receipt cannot be compared with anything, because only the checker knows them. The
  counts of the assumptions and the names of the theorems are examples.
* For a contract class, you trust that `hc` reads the Sierra program and the entry points correctly.
  `hc-oracle` reads the class too, with the code of the official compiler. If the two differ, the run is an
  error. The checker sees only the Sierra and the table of entry points that `hc` read, so its receipt has the
  digests of these files and not of the class. The report has all digests, and names this assumption `class`.
* The class hash comes from `hc-oracle`. It covers the text of the ABI, and a class file from Scarb has the ABI only as
  JSON. The hash is for the text that `sncast` writes. A tool that writes it in another way declares another hash.
* The gas costs come from `hc-oracle`, which contains the official compiler. Nothing proves them.
* The optional external class prover is trusted. Its metered `hc-class-check/v2` result must
  bind the exact class, Sierra, CASM, certificate, gas metadata and cost files by SHA-256.
  Each entry names the kind, selector, function ID, statement and word offset. These checks
  detect stale answers. They establish neither prover correctness nor deployment identity.
  Legacy accepted receipts are rejected. The prover receives `--class`, `--sierra`, `--casm`,
  `--certificate`, `--gas` and `--costs`. Its `sha256` map uses the six corresponding report
  filenames. It must set `charged` to true, provide a list of global assumptions in `always`
  and a list of `premises` for each entry. Each name must be nonempty with no
  leading or trailing whitespace. `--reject-external` checks both lists as well as the
  Sierra proof scopes. Acceptance requires a successful exit and no non-whitespace
  output on standard error.
* The receipt of `optimized-casm` has the digests of the Sierra programs, and not of the classes. `hc` read them from the
  two classes, whose digests are in the report. It does not compare the ABI, which is a description for callers.
* With `--source`, you trust our reader of Cairo. Tests compare it with the official compiler, and nothing proves it.
* The report lists the assumptions of the proof by name. [Assumptions](assumptions.md) explains each
  one. The [trust base](spec/02-trust-base.md#runtime-and-host-contracts) has the exact definitions.
