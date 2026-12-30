# Read a report

*Step 6 of [the path for a contract](README.md). You can also open this page at any time with a report next to it.*

You get the meaning of every word that a report of `hc certify` can use. **Do not read this page from top to bottom.** Read these five
things in your report, and look up only what you do not know:

1. The [first line](#start-at-the-first-line): certified, not certified, or an error.
2. The line `Claims:`. Look up each [claim](#claims) and its [strength](#strengths).
3. The line under it about the Cairo source. For most programs and for every contract, the source is **not** covered.
4. `What the proofs assume`. [Somebody has to accept](#what-the-proofs-assume) each name there.
5. `What this report does not cover`, at the end.

If something was refused, find its text under [Refusals](#refusals).

## Start at the first line

| First line | Exit code | What to do |
| --- | --- | --- |
| `CERTIFIED: Sierra to CASM` | 0 | The machine code follows the Sierra. The Cairo source is not covered, or a line below says that a proof of its own covers it up to Sierra. Read the claims and the assumptions. |
| `CERTIFIED: Cairo source to CASM (...)` | 0 | The proof starts at your source. The words in brackets are the [strength](#strengths). |
| `NOT CERTIFIED` | 1 | The compiler or the checker refused, or a claim that you required is missing. Go to [Refusals](#refusals). |
| `ERROR: this run proves nothing` | 2 | Something broke. Go to [Troubleshooting](troubleshooting.md). |

The lines below it that start with `Note:` say which code the report is about. The usual one is that `hc` made the
code. The code that `scarb build` makes from the same source is other code, and the report says nothing about it.

*Sierra* is the form of a program between Cairo and machine code. *CASM* is the machine code that the
Cairo virtual machine (VM) runs.

## Claims

A claim is one fact that a check has proved.

| Claim | In plain words |
| --- | --- |
| `sierra-to-casm` | If the CASM returns, its result is one that the Sierra allows. One other case stays open: the Sierra reaches an operation with a value of the wrong type. Every certified program has this claim. |
| `typed-family` | The case that `sierra-to-casm` leaves open (an operation with a value of the wrong type) cannot happen for [admissible inputs](#admissible-inputs). The possible results of each function are known exactly, and they differ only in the addresses of new memory. |
| `typed` | The case that `sierra-to-casm` leaves open (an operation with a value of the wrong type) cannot happen for [admissible inputs](#admissible-inputs). Each function has exactly one result for each of them, and it is known exactly. It includes `typed-family`. |
| `storage-safe` | All invocations and returns satisfy the checked shapes under `external_storage_gas`. Some shapes give cell counts only. [Check the conditions](../reference/storage-safe.md). |
| `safe-typing` | No value has the wrong type. It does not say that a result exists, or that there is only one. |
| `lowered-to-sierra` | The Sierra matches the last form of the program inside the compiler. That form is not compared with your source. |
| `source-to-sierra` | The Sierra follows the Cairo source. The line `Runs:` says if this includes that every run stops, or only speaks about runs that end. |
| `source-to-sierra-split` | [Subtract a fee](../certify.md#check-a-split-fee-or-a-surcharge) from the amount, then credit the two recipients. This proof ends at Sierra. |
| `source-to-sierra-surcharge` | [Add a fee](../certify.md#check-a-split-fee-or-a-surcharge) to the payer's debit. This proof ends at Sierra. |
| `source-to-sierra-transfer` | A [u128 transfer](../certify.md#check-the-panic-words-of-a-transfer) returns both new balances or one exact panic word. The debit check comes first. This proof ends at Sierra. |
| `source-to-casm` | The CASM follows the Cairo source, at the strength that the report prints. It covers every run that a verifier accepts and that meets the assumptions. |
| `source-to-casm-exact` | The CASM follows the Cairo source with exact results, at the strength that the report prints. It covers every run that a verifier accepts and that meets the assumptions. |
| `source-to-casm-honest` | A weaker form of `source-to-casm`, **only for runs with an [honest placement of memory](#honest-placement)**. A report has it only next to `source-to-casm`, in a row of its own. |
| `finished-calls` | Take any call of the contract that ends and meets the assumptions. The Sierra program has a run with the same system calls in the same order, with the same gas, and with the same result or panic. This holds for every entry point, all calldata and every caller. |
| `finished-calls-listed` | Only for the entry points that the report lists under the claim: take any call of one of them that ends and meets the assumptions. The Sierra program has a run with the same system calls in the same order, with the same gas, and with the same result or panic. This holds for all calldata and every caller. `finished-calls` includes this claim. |
| `contract-entry` | The selected metered call in the stated domain of the entry proof |
| `contract-class` | A prover for whole classes accepts every entry point of the class against its model of a Starknet call. This is another claim than `finished-calls`. It needs a separate prover, which is off by default. |
| `optimized-to-original` | The machine code of an optimized contract does what the **original** Sierra does, and never costs more gas, **up to where the original runs out of gas**. You get it only with `--original`. |

The claims `finished-calls` and `finished-calls-listed` start at the Sierra program of the class, and not at your Cairo source. A report has them
only if you ask with `--require`. **They do not say that a call ends or succeeds**, and `hc certify` runs no call. They compare with a model of Starknet that we wrote.
[Certify a contract](certify-a-contract.md#what-the-result-covers) says what is left out.

Both `contract-entry` and `contract-class` require a [separate class prover](../spec/metered-calls.md#require-a-call-proof).
Their strength is `conditional`. Check the theorem, domain and premises in the receipt.
A proof of one entry can coexist with a refusal for the class.

<a id="admissible-inputs"></a>An *admissible input* is a list of arguments that fit the parameter types of the
function. For example, an argument for a `u8` is a number below 256. The claims say nothing about other
arguments. CASM does not check the arguments that a caller puts in place.

<a id="honest-placement"></a>An *honest placement* of memory keeps the code, the stack and the memory for range
checks apart, with much room for the last two. The official runner starts like this. Before a proof it packs the
memory closer together, and a verifier accepts that and other placements. So `source-to-casm-honest` does not cover
the run that somebody really proves. `source-to-casm` does: it holds wherever the run puts its memory. Where a
strength says that a run exists, it is a run with an honest placement.

A claim about the source has the line `Functions:`. **Check that your functions are there.** The claim covers these
and says nothing about others. The checker found them by reading your source and comparing the full names with the
compiled program. If the names do not fit, the report has no claim about the source.

Under each claim, the line `Limits:` says what it leaves out. The limit that is easiest to miss: except where
the report says otherwise, **no claim says that a run exists or ends**. A proof about results says nothing
about a program that loops forever.

## Strengths

The word in brackets after a claim is its strength.

| Strength | Meaning | Good enough for |
| --- | --- | --- |
| `same calls and result, never dearer, until out of gas` | For `optimized-to-original`: the same calls to Starknet, the same result, and at each of these places at least as much gas left. All of this ends where the original runs out of gas. | Replacing a contract by its optimized form, if nobody relies on a call that fails for lack of gas |
| `conditional` | For `sierra-to-casm` it holds for each run that returns and meets the assumptions, with one case left open: the Sierra reaches an operation with a value of the wrong type. For `contract-entry` and `contract-class` the theorem, domain and premises come from the separate class prover. | Trusting the step to machine code, or the metered call proof in its stated domain |
| `safe-typed-returns` | Values keep their types. Nothing about how many results there are. | Ruling out the case that `sierra-to-casm` leaves open: an operation with a value of the wrong type |
| `exact-up-to-allocation` | All possible results are known. Only addresses of new memory can differ. The contents of panic data can be left out. | Most programs that use panics, loops or arrays |
| `deterministic` | Exactly one result for each admissible input | Programs whose result must be unique |
| `exact` | For a claim about the source: a run exists for each input, and every run that returns gives the result of the source. For `source-to-sierra`, see the line `Runs:`. For `lowered-to-sierra`: the two forms match. | The best that this tool gives |
| `exact, stored file` | For a program that the checker knows: a run exists for each input, and every run that returns gives the result of a specification that we wrote by hand for this one file. The checker knows a few files by their exact text. It did not work out the meaning of your source. | Examples of ours. After any change of the file, also of a comment, this proof is gone. |
| `exact, one run` | The program has no input. Its only run was replayed and has the result of the source. | Programs without input |
| `recorded-split-fee` | Every input has a recorded run. Every recorded return gives the exact balances or first panic word and the range-check stop. | Unmetered split fees |
| `recorded-surcharge-fee` | Every input has a recorded run. Every recorded return gives the exact balances or first panic word and the range-check stop. The fee is paid on top of the amount. | Unmetered surcharges |
| `recorded-transfer-words` | A Sierra run that records each array append in memory exists for every input. Every such run that returns shows the exact success data or panic word. | The unmetered u128 transfer only |
| `exact-words` | As `exact`, for a program that can panic. A panic has the same words as in the source. | The best that this tool gives for a program that can panic |
| `panic-results` | The same results as the source. If one panics, the other one panics, but the panic data is not compared. For a claim down to CASM, a run exists for each input. | Programs whose callers do not read panic data |
| `exact, no run shown` | Every run that a verifier accepts gives the result of the source. The proof does not say that such a run exists, because the checker does not know how a prover finds all values. | Trusting a result that somebody proved. Run the program once to see that it can be proved. |
| `exact-words, no run shown` | For a program that can panic. Every run that a verifier accepts gives the result of the source, and a panic has the same words as in the source. The proof does not say that such a run exists, because the checker does not know how a prover finds all values. | Trusting a result that somebody proved. Run the program once to see that it can be proved. |
| `panic-results, no run shown` | Every run that a verifier accepts gives the result of the source. If one panics, the other one panics, but the panic data is not compared. The proof does not say that such a run exists, because the checker does not know how a prover finds all values. | Trusting a result that somebody proved, if nobody reads the panic data. Run the program once to see that it can be proved. |
| `exact, honest placement`, `exact-words, honest placement`, `panic-results, honest placement` | The strengths of `source-to-casm-honest`. They hold only for runs with an [honest placement of memory](#honest-placement). The claim `source-to-casm` in the same report covers the other runs too. | Nothing more than the claim `source-to-casm` in the same report |
| `sound-only-words` | For a program with a gas counter. A result without a panic is the result of the source. A panic has the words of the source's panic, or the words `Out of gas` if the run started with too little gas for the places of the source that ask for gas. | Trusting a result and the words of a panic. With enough gas, also `Out of gas` |
| `calls that end` | For the claims `finished-calls` and `finished-calls-listed`. Every call that ends and meets the assumptions is a call of the Sierra program. | Trusting that the compiler added no behavior to the calls. It says nothing about whether the contract is right. |
| `sound-only` | A result without a panic is the result of the source. A panic can stand for any panic of the source, or for a run that has no gas left. | Trusting a successful result, and nothing about a failed one |

**How much gas is enough.** The source has no gas prices, so both `sound-only` strengths use one bound. The
report prints it as `Gas for one gas site`. Each turn of a loop and each recursive call is a gas site. A run that starts
with this amount for each site that the source passes ends as the source does. With less, it may panic with
`Out of gas`, and the claim does not say if it really needed more. The report also prints the `Gas headroom`
of each function: the claim holds only if the gas counter stays that far below its limit. This is the assumption [`gas_headroom`](../assumptions.md#always).

The line `Also assumes:` under a claim names an assumption that only this claim needs.

"The source" means the model of Cairo inside the checker, or for a stored file the specification of that file.
We wrote both. Tests compare the model with the official compiler on examples. Nothing compares them for your
program.

## What the proofs assume

Each name in this list has a row in [Assumptions](../assumptions.md). `(6x)` counts the operations that need it, and
`In:` names the most frequent ones. The checker makes this list, and `hc` only shows it.

- `Closed: the checker proves it for all of these places` means that the program itself makes sure of it. You can leave
  this assumption out of your own list.
- Otherwise somebody has to accept the assumption: read its row, and decide who is responsible.

For a contract class, each entry point also says which assumptions it can reach. Start with the entry points that you
review. With `--report FILE` or `--json` you get the function and the lines of [every
place](../certify.md#the-places-of-the-assumptions). Names and lines come from debug data that nobody checks.

## Front end

A *front end* turns Cairo into Sierra. `hc` has its own one. The line `Front end: official Cairo 2.22.0` says that you chose
the official one with `--frontend upstream`. Then every claim starts at Sierra. Nothing compares that Sierra with your source.
The report still has the digests of your source files, but they only say which files the front end was given.

If our front end refuses a program, `hc` asks the official one too. If that one accepts it, the report prints the command
for it. The result stays `NOT CERTIFIED` until you run that command yourself.

## Files, versions and replaced programs

For a contract class, the lines `Class hash:` and `File sha256:` say which class the report is about. The last lines of every
report have the digests of `hc`, `hc-check` and `hc-oracle`. **Keep them with your notes.** Somebody who gets the same
digests has checked the same file with the same programs. The class hash belongs to the ABI as `sncast` writes it.

`Entry points of the class` lists every selector. A name stands there only if its hash is the selector. A line `WARNING:`
under it says that the class file gives the function a name with another selector. The network does not look at
such names, but a reader can be misled.

For a contract class, the line `Versions:` repeats the versions of Sierra and of the compiler that the class names.
Anybody can write them there, and nothing checks them. The checks always use the rules of Cairo 2.22.0.

A line `Set in the environment: HC_...` says that a variable replaced one of the installed programs, or the core
library. If you got the report from somebody else, ask what that program was. `HC_SCARB` is normal for a Scarb project.

## Warnings

A list `Warnings of the front end` has things that look like a mistake, such as `unused variable`. They do not change
the result. The official compiler has the same warnings, and Scarb shows them too.

## States of a check

| State | Meaning | What to do |
| --- | --- | --- |
| `accepted` | The check proved its claim. For a contract, a text below it can name entry points that it refused. | Nothing, or see [Refusals](#a-call-of-a-contract-was-refused) |
| `refused` | The check looked at the program and could not prove its claim | See [Refusals](#refusals). In a certified report it only means one claim less. |
| `not applicable` | The check is for another kind of input, such as one single source file | Nothing |
| `not available` | This build has no such check | For `contract-class` and `contract-entry`, check the [external prover](../spec/metered-calls.md#require-a-call-proof). |
| `not run` | An earlier check already decided the result | Look at the first refusal |
| `failed` | The check gave no answer: it crashed, took too long or could not start | See [Troubleshooting](troubleshooting.md) |
| `untrusted answer` | The answer does not belong to these files | Do not use the result. See [Troubleshooting](troubleshooting.md). |

## Refusals

**A refusal is not a verdict on your program.** Most refusals say that the checker has no rule yet. Find the
text of your report in the first column. A place such as `at total.cairo:3:5` comes from the compiler and
helps you to look. It is not proved.

### The compiler refused

These stop the run. There is no CASM and no claim.

| Text | Why | What to do |
| --- | --- | --- |
| `FE-SYN-*` | The text is not valid Cairo | Correct the place that the report names |
| `FE-SYN-6: the file ... does not exist` | A line such as `mod helper;` asks for a file that is not there. Often the command got a file that is not the first one of the program. | Give the first file, which is often `src/lib.cairo`, or the directory of the Scarb project |
| `FE-SEM-1` | A name, type or ownership rule is broken, or our front end does not know something that is right | Correct the program. If the report says that the official compiler accepts it, please report a gap in ours. |
| `This file compiles in edition ...` | `hc certify` read a single file with an edition in which it is wrong. The front end of `hc` accepts it in the edition that the text names. | Give the `edition` of your `Scarb.toml` with `--edition` |
| `E3003: this member is behind a snapshot` | Since edition `2025_12`, `s.name` has the type of the member also if `s` is a snapshot, so reading it needs a copy | Write `@s.name` to look at it, or `s.name.clone()` |
| `E3001: use after move` | A value without `Copy` is used again. The place is the second use, and the text names the first one, which moved the value. | Use `@value` or `value.clone()` at the first place |
| `(a warning, accepted with --allow-warnings)` | `Scarb.toml` has `allow-warnings = false`, and the program has a warning | Correct it, or remove that line |
| `FE-SEM-0: no non-generic free function`, `the program has no function without generic parameters` | There is nothing to compile: the program is empty, or it has only types, traits, methods or generic functions. The compiler compiles those only where another function calls them. | Add a function without generic parameters that calls your code with concrete types |
| `FE-SEM-0`, `FE-LOW-0` | Our front end does not support this part of Cairo yet | Use the [command that the report prints](first-program.md#the-official-front-end), or write it in another way |
| `error[E...]` | A message of the official compiler, after `--frontend upstream` | Correct the program. The complete messages are above the report. |
| `FE-LOW-1` | Our compiler accepted the types and then could not go on | This is most often a fault in our compiler. Please report it, with the program. |
| `extern types and functions outside core` | The program declares an `extern` function, which Cairo reserves for its core library | Use the public function of the core library |
| `OBL-PROJECT-PLUGIN` | The Scarb target needs a plugin. The text ends with its name. With `starknet` it is most often a contract. | [Build it and check the class file](certify-a-contract.md) |
| `OBL-PROJECT-TARGET` | The Scarb target is neither a library nor an executable | Move the code to a `[lib]` target, or choose another package with `-p` |

### The step from Sierra to CASM was refused

Without this step the program is not certified.

| Text | Why | What to do |
| --- | --- | --- |
| `OBL-IMPROVE` | Only with `--original`. The checker did not find that the new contract never costs more than the original. | Give the class that you optimized as the original. If you did, keep the original contract. |
| `OBL-JOIN` | Only with `--original`. The checker cannot compare this CASM with the original Sierra. | Check that both classes belong together. If they do, use `hc verify` on the Sierra. |
| `OBL-COMPLETE` | The compiler has no proof rule for one or more operations. The report lists the first ones. | Avoid the operation, or wait for a rule |
| `OBL-GLUE-*`, `OBL-LF-*`, `OBL-CERT-SHAPE`, `OBL-SOUND` | The CASM or the certificate does not fit the Sierra | This is a fault in our compiler. The checker caught it. Please report it, with the program. |
| `OBL-META-*`, `OBL-ENTRY` | The amounts of gas do not fit the program or the table of costs | This is a fault in our compiler. The checker caught it. Please report it, with the program. If you gave your own table of costs, make it again from this exact Sierra. |
| `OBL-SIERRA-*` | The checker cannot read this form of Sierra | For a contract class this is expected, but only from the checks `sierra-casm-typed` and `sierra-casm-outcomes` |

### A claim about results or types was refused

The program can still be certified. Read the result of each check separately, including `storage-safe` if you required it.
The check of the strongest claim runs first, so a report can show one refusal for `typed` and then
`accepted` for `typed-family`.

| Text | Why | What to do |
| --- | --- | --- |
| `no typing rule`, `unknown libfunc or unresolved call` | The checker has no rule for this operation of Sierra. The text names it. | Nothing is wrong. If you need the claim, move the operation out of the program that you check. |
| `unsupported parameter or return type`, `unsupported signature` | The checker has no rule for a type in the signature of a function | Try simpler types in the signature: `felt252`, integers, `bool`, tuples |
| `callee return type` | An inner function returns a type that the strongest check does not know. Often it is a function that can panic. | See if the report also has `typed-family`. It is the claim for such programs. |
| `unsupported result layout`, `only a terminal error wrap or a direct return is allowed` | The check for `typed-family` follows only some ways to return a panic | Nothing is wrong. Handling the error close to where it happens can help. |
| `incorrect inputs for`, `incorrect call arguments`, `incorrect return types` | An earlier value has no known type, so the checker cannot go on from here | Look at how the program makes that value. An array, a dictionary or a system call is a common reason. |
| `recursive call: needs gas measure` | The program has a loop, and the check needs a limit for it. The limit comes from the gas counter. | Leave out `--no-gas` |
| `OBL-SEMANTIC`, `OBL-AUTO-*` | The names of these checks. The text after them is the reason. The report joins two reasons by `/` if both the check for `typed` and the one for `typed-family` refused. | Find that text under [A claim about results or types was refused](#a-claim-about-results-or-types-was-refused) |

### A call of a contract was refused

You asked for `finished-calls` or `finished-calls-listed` with `--require`. The check `finished-calls` looks at each entry point. If it accepts some of them, the report has the claim
`finished-calls-listed` and names the others with the reason. The claim `sierra-to-casm` holds for the whole class
in any case.

| Text | Why | What to do |
| --- | --- | --- |
| `no known bound` | The code asks for gas after a system call returned the gas counter, most often in a loop that reads or writes storage. The checker finds no limit for the counter there. | Nothing is wrong. No change of the contract is needed. |
| `HOST-TYPE` | The checker cannot show that a value has the right type. Often it is an integer from the block, the caller or the transaction, whose range the checker does not know. | Nothing is wrong. No change of the contract is needed. |
| `HOST-CLASS: control flow` | The checker has no rule for a jump or a call somewhere in this code, for example before a table of constants. Then it refuses the whole class. | Nothing is wrong. No change of the contract is needed. |
| `HOST-CLASS` | The model of a call does not cover something in the class, such as a system call that it does not have, a dictionary, or a result type of its own. | Nothing is wrong. No change of the contract is needed. |
| `the model of a call has no messages from L1` | An L1 handler. The claims cover only external entry points and the constructor. | Nothing is wrong. No change of the contract is needed. |
| `OBL-BYTE-ENTRY` | The metadata selector, signature or code offset does not match the class. | Rebuild the dispatch table and witness from the same class. |
| `OBL-BYTE-RECEIPT` | A metadata request, reply, result or state transition differs from the testing host. | Check the first differing exchange and the state before the call. |
| `OBL-BYTE-ROUTE` | The constructor or component path could not be derived, the gas ceiling was exceeded or the System replies could not be linked. | Use the reported reason to check the Cairo operations, post-entry gas and ordered System cells. |
| `OBL-BYTE-SOURCE` | The metadata source was refused, a required component is absent or the source disagrees with dispatch. | Supply the original modules and verify the entry kind, selector and offset against the compiled class. |
| `OBL-METERED-IMAGE` | The minimal wrapper has a different frame size, invalid input or an invalid append on panic. | Check the argument widths, span bounds and panic payload in the supplied memory. |
| `HOST-IMAGE` | A concrete call fails dispatch, admission, host conformance or its instruction bounds. | Check the selected entry, gas, replies and execution trace against the compiled class. |
| `OBL-CLASS-TABLE`, `OBL-COST-BIND` | The table of entry points or the gas costs do not fit the class | This is a fault in `hc`. Please report it, with the class. |

### A claim about the Cairo source was refused

Few programs pass these checks today, and most reports have such a line. Several checks can try, and one that
accepts is enough. The program can still be certified without any of them.

| Text | Why | What to do |
| --- | --- | --- |
| `OBL-SRC-SCOPE`, `OBL-SRC-FRAGMENT` | The checker can read only a small part of Cairo, and it knows a few stored files by their exact text. Your program is neither. | Nothing is wrong. Functions on `felt252` without loops have the best chance. |
| `cannot list the functions of the source` | The file has a form that hides which functions it makes, such as a module of its own, a macro or an attribute like `#[test]`. Then nothing can compare the names, and no claim about the source is given. | Move the functions to a file without that form, if you need the claim |
| `OBL-SRC-NAMES` | The compiled program does not have exactly the functions of your source under their names | If your file is named `core.cairo`, give it another name. Otherwise your program is not at fault. Look for a line `Set in the environment: HC_HS`. Without one, report it. |
| `OBL-SRC-*` | The source and the compiled program do not fit the narrow form that the check expects | Nothing is wrong. If the check accepted an earlier build of the same source, report it. |
| `the source reader refuses the file` | The checker reads only a part of Cairo. The text ends with the first thing that it cannot read, such as a `for` loop, a string or a function of the core library. | Nothing is wrong. If you need the claim, move the logic into a file that avoids it. |
| `do not match the source arguments` | The check cannot compare a parameter of a function, such as an enum with several forms | Nothing is wrong. If you need the claim, move the logic into a file that avoids it. Types such as integers, `felt252`, `bool` and tuples have the best chance. |
| `OBL-TARGET*`, `OBL-CHARGED`, `OBL-NETWORK` | `source-casm` read the source, but one of its checks of the CASM or of the gas does not support the program. The report can still have `source-to-sierra`. | Nothing is wrong |
| `unsupported character`, `expected fn, found`, `expected inline, found` | The reader of the check without gas knows only simple functions, without `use`, types in angle brackets or strings | Nothing is wrong |
| `noncanonical word`, `incomplete instruction list` | The check does not read all instructions in this CASM | Nothing is wrong |
| `hints are outside the closed fragment`, `unable to construct a closed execution witness` | This check replays only programs without input whose run needs no help from the runner | Nothing is wrong |
| `unsupported charged program` | The gas proof of `source-casm` does not support this program | Nothing is wrong |
| `no known bound` | The gas proof of `source-casm` found no limit for the gas counter | Nothing is wrong |

## Reasons that you asked for

| Text | Why | What to do |
| --- | --- | --- |
| `is not the certified code` | You used `--casm`, and that compiled class has other words, entry points or segments. The text names the first difference. | The claims do not cover that file. A class from another compiler version often differs. Compile the same Sierra with Cairo 2.22.0 and compare again. |
| `the required claim ... was not reached` | You used `--require` and the program does not have the claim | Find the check of that claim in the report, and read its reason |
| `--reject-external refuses the assumption` | The proof uses an assumption whose name starts with `external_` | Read about it in [Assumptions](../assumptions.md). Leave the option out if you accept it. |
| `OBL-REPEAT` | Never in a report of `hc certify`. It comes from the Lean function `Improve.repeats`, which [carries a property of the CASM of the original](keep-a-property.md) to the optimized one. The original is outside the small class for which that is proved. The text after the code says why. | Prove the property about the Sierra of the original instead |
| `the checker did not accept the step from Sierra to CASM` | See [The step from Sierra to CASM was refused](#the-step-from-sierra-to-casm-was-refused) | |

Next: [Check a program with `hc certify`](../certify.md), the reference for all options and for the JSON report.
