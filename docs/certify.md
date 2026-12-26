# Check a program with `hc certify`

`hc certify` compiles a Cairo program, runs every check that this build has, and says in
plain words what is proved and what is not. It works on three kinds of input:

<!-- not run: it names a file of yours -->
```sh
hc certify program.cairo
hc certify path/to/scarb/project
hc certify target/dev/my_contract.contract_class.json
```

[Install hairy-cairo](guide/install.md) first. A Scarb project also needs
[Scarb 2.22.0](guide/install.md#build-a-scarb-project). Only Cairo 2.22.0 is supported.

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
| `source-to-casm` | The CASM follows the Cairo source in every accepted run, at the strength that the report prints | More than that strength |
| `source-to-casm-exact` | The same, with exact results | That the model of Cairo in the checker matches the official compiler |
| `source-to-casm-honest` | The CASM follows the Cairo source in runs with an honest placement of memory (assumption `honest_placement`) | **Anything about other runs that a verifier accepts**, such as the packed runs of the official prover. It does not count as `source-to-casm`. |
| `contract-entry` | One selected metered entry under its stated assumptions and input restrictions | Other selectors or the history of the class |
| `contract-class` | The checker accepts every entry point of a contract class against its model of a Starknet call | Anything about the Cairo source |

The claims about the source have these strengths:

| Strength | Meaning |
| --- | --- |
| `exact` | The results are the same. For a claim down to CASM, a run exists for each input, and any other run that returns has the same result. |
| `exact, one run` | The same, for a program without input, whose only run was replayed. |
| `exact, stored file` | The same, but only because the file is a stored file. The meaning comes from its specification and not from a general reader. Any change of the file ends this proof. |
| `exact, honest placement` | A run exists for each input and the results are the same, but only for an honest placement of memory. |
| `exact-words, honest placement` | The same, for a program that can panic. The words of the panic are the same too. |
| `panic-results, honest placement` | The same, but the data of a panic is not compared. |
| `recorded-transfer-words` | Every u128 triple has a Sierra run that records each array append. Every recorded run that returns gives the source result, including the word of a panic. |
| `panic-results` | From source to Sierra: the results are the same, but the data of a panic is not compared. |
| `sound-only-words` | For a program with a gas counter. A result without a panic is the result of the source. A panic has the words of the source, or `Out of gas` where the source can run out of gas. From there on the claim does not say if the gas was really too low. |
| `sound-only` | The same, but any panic can stand there, with any words. |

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
| `source-casm` | one source file | `source-to-casm` with gas, `source-to-casm-honest` without |
| `contract-entry` | contract classes, on request with `--entry` and `--casm` | `contract-entry` |
| `contract-class` | contract classes | `contract-class` |

Each check has one of these states: `accepted`, `refused`, `not applicable`, `not available`,
`not run`, `failed` or `untrusted answer`.

`not available` means that this build has no such check. For class and entry proofs there is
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

The command does not run `sierra-casm-funded` or the optimizer. It also does not compare an optimized contract
with the original: [`hc verify`](guide/optimize.md#contracts-and-never-dearer) does that. Give the new class to
`hc certify` to check its step from Sierra to CASM.

A certificate is about the CASM that `hc` makes. To learn whether the compiled class of Scarb or of the network is the
same code, give that file with `--casm`. The command compares the bytecode and, for each entry point, the selector,
the first word and the builtins. The ordinary lowering comparison leaves hints and segment lengths unchecked.
When you require `contract-entry` or `contract-class`, or a class prover supplies it, `--casm` additionally compares
the entire metered image from `hc-oracle class-casm`, including structured hints, segment
lengths and compiler version. Only the legacy `pythonic_hints` rendering is ignored. This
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
Save this example as `send128.cairo`. Run the following commands from a built checkout.

```cairo file=send128.cairo
fn main(payer: u128, payee: u128, amount: u128) -> (u128, u128) {
    (payer - amount, payee + amount)
}
```

```sh
build/bin/hc certify send128.cairo --no-gas --require source-to-sierra-transfer -o transfer --json > report.json
build/bin/hc-check source-sierra-transfer transfer/program.cairo transfer/sierra.json --no-gas --json > words.json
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
build/bin/hc certify split128.cairo --no-gas --require source-to-sierra-split -o split --json > split.json
build/bin/hc certify surcharge128.cairo --no-gas --require source-to-sierra-surcharge -o surcharge --json > surcharge.json
python3 - <<'PYTHON'
import json, subprocess
for name in ('split', 'surcharge'):
    with open(name + '.json') as f:
        checks = json.load(f)['units'][0]['checks']
    command = 'source-sierra-' + name
    receipt = json.loads(subprocess.check_output([
        'build/bin/hc-check', command, name + '128.cairo', name + '/sierra.json', '--no-gas', '--json']))
    assert receipt == next(c['receipt'] for c in checks if c['id'] == command)
    assert receipt['claim'] == 'HairyCairoChecker.V1.SourceSierra.Fees.Exact'
    print(receipt['policy'], *receipt['operations'])
PYTHON
```

```text
recorded-split-fee payer-amount amount-fee recipient+net collector+fee
recorded-surcharge-fee amount+fee payer-gross recipient+amount collector+fee
```

For a Scarb build use `build/bin/hc-check source-sierra-split src/lib.cairo target/dev/split128.sierra.json --no-gas --json`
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

## Use it in CI

Name the claims that you need. The exit code is 1 when one of them is not reached:

<!-- not run: it names a file of yours -->
```sh
hc certify . --require typed-family --report certify.json
```

[Use hc certify in CI](guide/ci.md) has a complete example file.

| Option | Effect |
| --- | --- |
| `--require CLAIM` | Fail when the claim is not reached. Repeat it, or separate names by commas. |
| `--reject-external` | Fail when the proof uses an assumption named `external_*`, such as the replies of system calls. |
| `--no-gas` | Compile without a gas counter. This is another program. More checks can accept it. |
| `--casm FILE` | For a contract class: also compare this compiled class (`*.compiled_contract_class.json`) with the code that was checked. Another bytecode or entry point gives exit code 1. |
| `--json` | Print the report as JSON. |
| `--report FILE` | Also write the JSON report to a file. |
| `-o DIR` | Write the compiled files, the certificates and the report to a new directory. Nothing is written if the program is not certified. |
| `--timeout SECONDS` | Stop each tool after this time. The default is 600. |
| `-p PACKAGE`, `--profile NAME` | Choose packages and the profile of a Scarb project. |
| `--allow-stale` | Accept a class file that is [older than its source](errors.md#a-class-file-that-is-older-than-its-source), with a warning. |

A Scarb project can have several targets. All of them must be certified, and the claims of the report
are the ones that every target has. Only library targets without compiler plugins are supported. To
check a Starknet contract, build it with Scarb and give the class file to this command.

A failed extra check does not change the result unless you require its claim. The report still shows
it as `failed`.

## The JSON report

The field `format` is `hc-certify/v1`. The name changes when a field is removed or gets another
meaning. New fields can appear without a new name, so ignore the ones you do not know. Absent facts
are `null`.

| Field | Content |
| --- | --- |
| `format`, `hc`, `cairo` | The version of this format, of `hc` and of Cairo |
| `input` | `path` and `kind`. For a class, `versions` has the versions of `sierra` and `compiler` that the class names. Nothing checks them. `identity` has the `class_hash` and the `file_sha256` of the class. `source_check` says [whether the class file still belongs to its source](errors.md#a-class-file-that-is-older-than-its-source). |
| `programs` | The programs `hc`, `hc-check` and `hc-oracle` of this run, each with its `sha256`, and the `commit` of `hc` if the build knew it |
| `overrides` | The variables such as `HC_CHECK` that replaced a program or the core library in this run, each with `name` and `value` |
| `result`, `exit_code` | `certified` and 0, `not-certified` and 1, or `error` and 2 |
| `reasons` | Why the program is not certified, as text |
| `code`, `next` | For an error, its [code](errors.md) and the next step as text. A refusal has a `next`, too, if there is advice for it. |
| `claims` | The claims that every program in the input has |
| `required` | Each required `claim`, and whether it was `reached` |
| `reject_external` | Whether that option was used |
| `source_covered` | True when one of the claims is about the Cairo source |
| `production` | Always false. No result of this command is meant for production. |
| `units` | One entry for each program |
| `not_covered` | What the report does not say, as text |

Each entry of `units` has these fields:

| Field | Content |
| --- | --- |
| `name`, `metered` | The program, and whether it has a gas counter |
| `refusal` | `null`, or the `stage`, `reason`, `help` and `place` of a refusal by the compiler |
| `functions`, `statements` | The size of the Sierra program |
| `entry_points` | For a class the fields include `kind`, `selector`, `name`, `false_name`, `function_id`, `statement` and `offset`. The last two are the entry statement in Sierra and the word offset in CASM. A `name` always has this selector, because the selector is a hash of the name. A `false_name` is one that the class gives the function although its hash is another selector. |
| `sources`, `sha256` | SHA-256 digests of the source files and of the compiled files. The source files are all that the `mod` lines lead to, also a file that `#[cfg(test)]` leaves out. |
| `proved` | For each accepted check: `claim`, `strength`, `checked_by`, `proved`, `limits`, `premises`, `functions`, `headroom`, `runs`, `theorem`. `premises` names the assumptions that only this claim needs. |
| `assumptions` | For each assumption: `name`, `count`, `external`, `text` |
| `checks` | For each check: `id`, `status`, `reason`, `help`, `place`, `claims`, `offers`, `receipt` |

A `place` has `file`, `line`, `column`, `function` and `inside`. Lines and columns start at 1.
`inside` names a library function when the place is a call to it.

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
  error. The checker sees only the Sierra that `hc` read, so its receipt has the digest of that Sierra and not of
  the class. The report has both digests, and names this assumption `class`.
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
* The report lists the assumptions of the proof by name. [Assumptions](assumptions.md) explains each
  one. The [trust base](spec/02-trust-base.md#runtime-and-host-contracts) has the exact definitions.
