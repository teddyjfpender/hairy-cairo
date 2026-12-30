# Changes

This file lists what changed for people who use hairy-cairo.

## Unreleased

### Changed

- `hc certify --source` requires a comparison for every entry point. Use
  `--source-entry` for an explicit subset. The comparison remains experimental.
- The [counter reader check](docs/spec/metered-counter-literal.md) checks
  all nine name equations in Lean. The v2 driver requires the original
  reader on the literal bytes as well as the four metered entry proofs.

## v1.0.0-rc-alpha

An early candidate for v1.0.0, as source code only. The complete check has not passed on it. [The release notes](docs/release-notes.md) say what was
checked and what remains.

### Added

- A first property of a real contract that is proved once and holds for the original and for the optimized code: `transfer` of an
  ERC20 contract writes only the two balances, with the right amounts. See
  [Keep a property that you proved](docs/guide/optimize.md#keep-a-property-that-you-proved).
- Summaries of `transfer`, `approve` and `transfer_from` of OpenZeppelin's `ERC20Upgradeable` 4.0.1: every check in its order, every
  storage cell, the events and the panic words. They are proved for the CASM of the original, and of each optimized class that `hc certify NEW
  --original OLD` accepts and that passes a second check. They have premises about the run, and one of them is that the data about the caller has
  its type. They are about one call, and not about a history of calls. See [State a property of a contract](docs/guide/properties.md), which has
  the command for your own class, the premises, and the format for your own properties.
- A small Lean project that uses these theorems from outside, at a fixed commit. See
  [Use the theorems in your own Lean project](docs/guide/lean-project.md). [A map of the Lean code](docs/reference/lean-map.md) lists the
  main theorems, and what to read to trust a result.
- The argument about the builtins across the calls of a contract is now a theorem with six conditions on the operating system
  of Starknet. [The assumptions](docs/assumptions.md) list them. Nobody has proved them for the deployed system.
- `make test-vm-agreement` compares our machine model with the one of cairo-vm-lean in Lean. It is optional and needs a
  checkout of that project. [Chapter 23](docs/spec/23-machine-models.md) says under which conditions the two agree.
- For compiled code that passes a check, every accepted run is also a run of cairo-vm-lean, under premises about its length
  and about some of its addresses. The check covers calls, loops, arrays and enums. The two machines remain unequal, and not
  every program passes. See
  [23.7](docs/spec/23-machine-models.md#237-programs-with-calls-loops-and-arrays). `make cell-kinds` measures it. No command
  uses it yet.
- `hc-check contract-source` compares the entry points of a contract, as you write them in Cairo, with its compiled class: the
  same calls to Starknet and the same result, for all calldata, callers and replies. It reads maps, events, the caller, and components from other
  files and packages. It covers most entry points of the example contracts of the Cairo compiler, and of `ERC20Upgradeable` of
  OpenZeppelin 4.0.1 all except the constructor, `name` and `symbol`. `ByteArray` is still missing. See [what it covers](docs/spec/24-source-to-sierra.md#248-entry-points-of-contracts).
  It is experimental: four reviews found thirteen sources that it accepted wrongly before the release, we found two more, and the fourth review a way round the tool for the cross-check; its reading of Cairo is tested and not proved, and a
  positive answer is no defence against someone who writes the source to deceive you. With `--official` it also compares the class that the official
  compiler makes from the same files, and accepts only what both classes do. `tools/cross_check_contract.py` makes that class.
- A property that follows from the Cairo source of an entry point holds for the CASM of a class at each entry point whose row `hc-check contract-source`
  accepts. The class can be an optimized one. `--original` adds the comparison with the original program in the same answer, and `--require` names entry points that must be
  accepted. The sources of `transfer`, `approve`, `transfer_from` and `transferFrom` of OpenZeppelin's
  `ERC20Upgradeable` 4.0.1 are proved to run the summaries above. This is experimental, like the reader of the source. See
  [From the source to optimized CASM](docs/spec/24-source-to-sierra.md#2485-from-the-source-to-optimized-casm).
- `hc certify CLASS --source FILE` runs this comparison on the files that it checks, also with `--original`. `--source-entry NAME` fails the run unless that entry
  point is accepted. The result is experimental and no claim, because our reader of Cairo is tested and not proved. The report has it in the new field
  `contract_source`, only with this option. See [Compare a contract with its Cairo source](docs/certify.md#compare-a-contract-with-its-cairo-source).
- `hc-opt known-calls` computes calls whose arguments are all constants, and the checker follows such a call itself. Few
  contracts have one. See [Optimize](docs/guide/optimize.md) and [the measurements](bench/contracts/REPRICE.md).
- `hc-opt unfold` and `tools/unfold_class.py` write entry points without loops as one tree, as a separate step
  from `hc optimize`. The unchanged checker compares the result with the original. A `transfer` of the pinned ERC20 of
  OpenZeppelin costs 173,800 gas in place of 196,330, if amounts and balances are below 2^128. The code of the class gets
  more than three times as long. Other classes save little or nothing, for two reasons: entry points with a loop stay as they
  are, and the checker refuses some others, such as `transfer_from` of the pinned ERC721. See [Optimize](docs/guide/optimize.md#entry-points-as-one-tree).
- An [example workflow for a contract](docs/guide/examples/contract.yml): it certifies the class, looks for a cheaper one and checks
  that against the first one. Our tests run its commands. We have not run it on GitHub.
- `hc explain CODE` says what an error, a refusal or a claim means and what to do. The text is the one of these pages, so it
  works without the repository and cannot differ from them. Many errors name the command to run in a
  line `help:`. The text report of `hc certify` has no such line, and it shows the code of an error only with `--json`.
- An error names what you probably meant: a command, an option, a file or an entry point that differs in a few letters. A wrong
  path, a wrong version of Scarb and a directory for results that is there already have codes: `missing-file`, `wrong-version` and
  `output-exists`. They had the code `other` before.
- `hc COMMAND --help` ends with examples for every command with a report.
- In a terminal, a command that works for more than 10 seconds says so, and names the program that runs. `hc advise --measure` says
  which patch it tries.
- `hc optimize --details`, also for `hc verify`.

### Changed

- The guide has [one path for a contract](docs/guide/README.md), from the installation to CI. Its pages now work one after another in
  one terminal, and a test runs them like that. [Off-chain programs](docs/guide/optimize-off-chain.md),
  [properties after the optimizer](docs/guide/keep-a-property.md) and [`storage-safe`](docs/reference/storage-safe.md) have pages of
  their own. The README has fewer numbers, and [What verification covers](docs/reference/coverage.md) has all of them.
- `class-entries.json`, which `hc certify -o` writes for a contract class, now also has the list `l1_handler`. So the file has another digest.
  `hc-check finished-calls` still reads files without this list.
- In a terminal, `hc optimize` and `hc verify` no longer print what the search tried and refused, because it looked like errors.
  `--details` shows it. A log has it as before.
- The text report of `hc same` starts with the number of entry points for each answer. The JSON is as before.
- `hc verify` with a wrong version of Scarb ends with 2 and not with 1: nothing was checked, so the answer is not no.
- In the Lean model of `optimized-to-original`, an array whose two pointers are in the wrong order was empty. Now its length is the
  difference of the pointers in the field, so it wraps round and is long. For all other arrays nothing changes. The change is in
  `Shape.content`, and the theorems about optimized contracts hold with the new meaning.

## v0.2.0

The first version with a [download](docs/guide/download.md), for macOS on Apple silicon. v0.1.0 was source code only.

Everything here is still experimental. Nobody has audited it, and no independent expert has reviewed
[the assumptions](docs/assumptions.md).

### Added

- `hc certify NEW --original OLD` compares the CASM of an optimized contract with the Sierra of the contract from before.
  The claim `optimized-to-original` says: the same calls to Starknet and the same result, with at least as much gas left,
  up to where the original runs out of gas. It has [assumptions of its own](docs/assumptions.md#original). For each entry
  point the report counts the statements at which the claim assumes a type. [Measured](docs/spec/25-improvement.md#entry-points)
  on public and example contracts, which also shows where the optimizer changed nothing.
- If you proved a property of a contract in Lean, theorems now say when it also holds for the output of
  `hc optimize --contract`. See [Keep a property that you proved](docs/guide/optimize.md#keep-a-property-that-you-proved).
- `hc certify` says where each assumption of a proof comes from: the operations, and in JSON the functions and lines. It
  says which ones the checker proves to be closed inside the program, and what each entry point can reach.
- `hc run` runs a function of a certified program, of a Cairo file or of a Scarb library in the official Cairo VM. It
  takes arguments and shows results as you write them in Cairo, such as `[1, 2]`, and a panic with its words. See
  [Run it](docs/guide/first-program.md#run-it).
- `hc certify --edition` chooses the edition of a single file, and the report names the edition. The fields `notes`,
  `edition` and `warnings` of the JSON report are new.
- `print!`, `println!` and `x.print()` compile, so the usual first program works. `{:?}` shows arrays, tuples, `Option`,
  `Result`, snapshots and types with `#[derive(Debug)]`, and `{}` shows a member of a snapshot.
- A refusal of `hc certify` names the edition, and says so if the file compiles in another edition.
- `hc run` names the function in which a panic began, and shows the text of an error value next to
  its number, such as `'too poor'`.
- `hc gas diff DIR --replace CONTRACT=FILE` runs your tests again with another class of a contract, for example from
  `hc optimize`, and compares the gas of each call.
- `hc gas` lists the gas of each function, with and without the functions that it calls.
- `hc advise` writes only the members of a stored struct that a function changes, reads a member only after an early
  return if that is possible, and handles variables with the same name in two blocks.
- `hc same` warns if an entry point goes on with something else when little gas is left. It proves loops whose
  variables have another order, and its search solves simple equations, such as a check for one caller.
- `hc upgrade-check` compares the storage that two versions of a contract declare, as the compiler reads their sources, and
  tells for each variable whether the new version reads what the old one wrote. It also reports removed entry points and a
  lost upgrade path. It is a comparison and not a proof. See [the guide](docs/upgrade-check.md).
- `hc review` joins `hc same`, `hc diff`, `hc upgrade-check` and `hc gas diff` in one page for a pull request. Each line says how
  it is known, a part that failed is on the page, and one file has the reviewed changes. See
  [Review a pull request with one page](docs/guide/review-a-pull-request.md).
- `hc facts` lists what each entry point of a contract can do: storage, calls, class replacements, events, messages, and the
  checks of the caller before them. `hc-check` proves which kinds of system calls an entry point never makes. `hc panics` lists how it can fail. See
  [the guide](docs/facts.md).
- `hc rule` aims inputs at each branch of the replaced operation, says which ones no run took, and asks an SMT solver
  that you have with [`--solver`](docs/optimization-lab.md#ask-a-solver).
- There is a download with all programs and the core library, for people who do not want to build. `make dist` builds and tests
  it. See [Download](docs/guide/download.md).
- `hc-oracle` finds a core library in `lib/` next to the directory of the programs, before it looks in the cache.
- `hc gas diff` marks calls that end with a panic, gives them a row of their own in the Markdown table and, with
  `--max-increase panics=LIMIT`, a limit of their own.
- `hc bound` names a loop by its number in the function, so an edit inside of the loop keeps the name in a script. It names
  a loop of a library by its file and its callers, says which setting adds the names of functions, and with `--compare`
  shows the gas of one repetition in both classes.
- `hc same` does not call versions different because of a stored value that a `bool` cannot have.
- `hc certify` proves more programs from the Cairo source to CASM: those that have no gas counter although they are compiled with
  gas, which is the default. A program without loops usually has none. The proof covers every run that a verifier accepts, wherever it puts its memory.
- The strengths `exact, no run shown`, `exact-words, no run shown` and `panic-results, no run shown` say that every accepted run follows the source,
  but not that a run exists. Before, most of these programs had no claim from the source to CASM.
- `hc certify CLASS --require finished-calls` proves something about calls of a contract that end: each one is a call of
  the Sierra program, with the same system calls, gas and result. It does not say that a call ends, and it covers no L1
  handler. `--require finished-calls-listed` accepts a contract of which only some entry points can be proved, and the
  report names them and the reasons for the others. The report lists what the proof assumes about Starknet, such as
  `class_replies`. Without the option, nothing about calls is checked. The checker has the new command
  `hc-check finished-calls`.
  It is not the claim `contract-class`, which needs an external prover for whole classes and which no class has yet.
- `hc certify --no-gas --require source-to-sierra-transfer` proves the exact result of one kind of transfer between two `u128`
  balances: both new balances, or the one word of the panic. If both checks would fail, the debit fails first. The claims
  `source-to-sierra-split` and `source-to-sierra-surcharge` do the same for a payment with a fee, which either comes out of
  the amount or is paid on top. Each covers only this form of program, ends at Sierra, and says nothing about CASM. `hc-check` also
  takes the original Sierra file from Scarb. See [the reference](docs/certify.md#check-the-panic-words-of-a-transfer).
- `hc certify CLASS --casm FILE --require storage-safe` checks the shapes of the intermediate values and results of
  every function in a contract. For some types, such as arrays and the system pointer, it checks only the number of
  cells. It refuses many contracts: of the four in `docs/guide/examples` it accepts only `counter`. It needs the new
  assumption `external_storage_gas`: a storage call never returns more gas than it got. It does not say that a call ends
  or what the storage holds. See [Check intermediate types](docs/guide/certify-a-contract.md#check-intermediate-types).
- `hc version --json` lists the claims and report formats of the program, and `--tools` finds the other programs with their digests.
  `hc-check capabilities --json` lists the checks for recorded Sierra runs in the installed checker, so a script notices an old one. See
  [Identify the installed tools](docs/reference/commands.md#identify-the-installed-tools).
- For the claim `contract-class`, which needs an external prover, `hc certify` now ties the answer to the exact class, compiled class,
  entry points and assumptions, and refuses an answer with a warning. No class has this claim today.
- `hc-check sierra-casm-run --trace` writes the registers and memory cells that a checked run uses, and `--expect-trace` compares them with
  those of another virtual machine.
- From a checkout only:
  - `make test-contract-coverage` records for every entry point of the example contracts what is missing for a proof of a whole
    call, and `make require-contract-proofs` fails until nothing is missing. **It fails today.**
  - With a checkout of Cairo VM Lean, whose repository is not public, `make test-contract-vm` compares recorded calls in two
    virtual machines. These are comparisons, and grant no claim. For one small contract, Lean files prove the exact result of
    every accepted run of its entry point. See [Metered contract evidence](docs/spec/metered-calls.md).
  - `o2-run contract` can bind the address of a called contract to a class, so that nested calls and their rollback run for
    real, and can count the steps of each call by itself. See [Bind a callee](bench/contracts/SCENARIOS.md#bind-a-callee).
  - `tools/storage_layout.py` connects the storage fields of a simple contract with their addresses, and checks the storage
    operations of recorded calls. See [Match storage fields to a class](docs/reference/storage-layout.md).
- For a program with a gas counter, `hc certify` prints how much gas is enough. A run that starts with
  `gas_per_site` for each turn of a loop and each recursive call gives the result of the source. Before, the proof allowed such a run to
  panic with `Out of gas`, whatever it started with.
- `hc certify` can prove programs that divide felts with `felt252_div`.
- `hc certify` follows `u256` and `u512` from the source: arithmetic, comparisons, conversions, wide products, long division,
  square roots, and the functions of `core::math` for inverses and products modulo a number. It still refuses `&`, `|` and `^` on integers.
- `hc advise` finds a function that reads a whole stored struct and uses only some of its members, as `unused-members`.
- `hc gas`, `hc gas diff` and `hc advise` name the class hash of each class that the tests ran, and `hc bound` that of its class.
- `hc same --ignore-reads` proves on request a weaker claim, `same apart from reads`, for a change that removes storage
  reads or puts them in another order. The report gives the assumption that it needs.
  See [A version that reads less](docs/same.md#a-version-that-reads-less).
- `hc gas diff base.json .` compares with a report that `hc gas --report` saved, so the tests of the old version do not run
  again. Totals and limits work, and causes need the old package. See [Without the old version](docs/gas.md#without-the-old-version).
- `hc same` names the storage variable, the keys of a map and the entry points in a difference, if the hash of the name fits.
  It shows the first call, event or message that differs. See
  [Names of storage and entry points](docs/same.md#names-of-storage-and-entry-points).
- The search of `hc same` runs the code behind the check of a Stark signature. It signs with a key of its own, and the report
  says so. See [Behind the check of a signature](docs/same.md#behind-the-check-of-a-signature).
- `hc same --ignore-panic-data` proves on request a weaker claim, `same apart from panic data`, for a change of an error text. So you
  learn whether the text is the only change. See [A version with other error texts](docs/same.md#a-version-with-other-error-texts).
- `hc same --ignore-out-of-gas` proves on request a weaker claim, `same apart from running out of gas`, for a class from another
  compiler version, which asks for gas at other places. See [A version from another compiler](docs/same.md#a-version-from-another-compiler).
- `hc same` lists what changed in the code of an entry point without a proof, because the proof often stops behind the edit in code that
  nobody changed. If only one version makes a library call, it says that nobody ran the code behind it and names the class that
  may have it.
- `hc diff` warns if a class comes near the size limit of Starknet, and `--max-casm` gives an exit code for it. See
  [Size](docs/diff.md#size).
- `hc same` answers at once if both classes have the same Sierra program, with the basis `compared`.
- The Markdown summary of `hc gas` and `hc gas diff` names failed tests, in the title too. Before, it said `no change`.
- `hc same` goes on after the first difference and lists the kinds of differences that it met, for example `only the new version
  fails` and `the storage`. Before, new panic data could hide a change of the money. If both versions fail, it repeats the input with
  calls that work, so a check that is gone shows as a call that now succeeds.
- `hc certify --frontend upstream` compiles with the official Cairo 2.22.0 front end, for programs that ours does not support,
  such as one that calls `pow`. The claims then start at Sierra, and none is about the source. Our front end stays the
  default. If it refuses a program that the official one accepts, `hc certify` and `hc optimize` print the command to use.
  The JSON report has the new fields `frontend` and `suggestion`. See
  [the reference](docs/certify.md#the-official-front-end).
- `hc certify` accepts executables of Scarb, such as a new project from `scarb new`. The function that Scarb adds around an
  executable is not covered, and the report says so.
- If a plain Cairo file has a contract, the report of `hc certify` says that it does not cover the contract class.
- `hc certify -o` stops at once if the directory exists, and not after the checks.
- `hc optimize --frontend upstream` accepts a Scarb project, a file with modules, and a program with warnings.
- `hc optimize` and `hc verify` say what to give in place of a missing file, a contract class, a Sierra file without `--sierra`,
  a directory without a project, or a workspace with several packages.
- After a refusal, the report says what the official compiler thinks of the same program. It has clearer texts for a missing
  module file, a contract given as source, a project without a function and a missing dependency.

### Changed

- Most programs without a gas counter get `source-to-casm` or `source-to-casm-exact` again. The weaker claim
  `source-to-casm-honest` still has its own row and its assumption `honest_placement`, which the stronger ones do not need.
- `hc certify` prints the compiled class hash of the certified code, which you can compare with the network. `--casm`
  compares a compiled class from Scarb or a node with this code, and refuses a class with another hash. The receipt says
  in the new field `official_class` whether the segment lengths were compared.
- `hc certify --casm` reads the compiled class strictly: a repeated JSON key or selector, an unknown kind of entry point, another prime, or a
  number that is negative or too large is an error with exit code 2.
- Commands that check, compare or change a contract class refuse one with an unknown kind of entry point, or without one
  of the three lists. Before, they ignored the unknown entry points and did not say so.
- A warning such as an unused variable no longer stops `hc certify`, `hc optimize` and `hc verify`. The report or the
  standard error lists it. `hc compile-cairo` and `hc-oracle compile` still refuse it, and have the new option
  `--allow-warnings`.
- An error comes before a warning. Before, a misspelt name was reported as an unused variable at another place.
- `use after move` is reported at the second use, with the name of the value and the place of the move. Before, the place
  was the first use, which is correct on its own.
- The report of `hc certify` says at the top that `hc` made the checked code, and that the code of `scarb build` is not
  covered. For a file with a Starknet contract it says that the report is not about the class.
- For the executable that `scarb new` makes, `hc certify` and `hc build` say how to make a library of it.
- `hc certify` reads the files of all targets before it starts any program except Scarb, and compares them after the
  last one. Before, a front end that wrote to the files of another workspace member could get a claim about a text that
  it had removed again. A stray file is excused only below the directory in `HC_CORELIB`, no longer below every
  directory `corelib/src`.
- `hc-check source-sierra` and `hc-check source-casm` read each file once, so the digests in a receipt always belong to
  the text that was checked.
- Warnings of Scarb about a manifest no longer stop `hc certify` and `hc build`. They appear on standard error. The
  error for a Scarb project with `HC_CORELIB` says what to do.
- If `scarb` has another Cairo version than a class, the error names both and not a change of the source. The build that
  looks for old class files leaves `Scarb.lock` as it was.
- The Markdown summary of `hc same` has the class hashes, the digests, the programs, every warning of the report and the lines that no
  input ran. The summary of `hc diff` has the class hashes and digests. Before, a summary could look better than the report.
- `hc same` proves a harmless change after several hashes, and names the changed line of a harmful one there. Before, it stopped at the
  check of a signature in both cases.
- The input of a difference in `hc same` lists only answers of other contracts that one of the versions asked for.
- `hc same` no longer says `different` for a stored value that the types of the contract exclude, for example a `bool`
  of 2. Its search also starts from states that calls of the old class make, and then the report lists these calls.
- `hc same` warns if it cannot connect a new class with a source, for example in a directory that Scarb did not make. A
  directory from `--target-dir` is compared with its project, so an old class there is refused.
- `hc same` says which entry points are the same but call a contract that can call a changed entry point back. Before, `same`
  could be read as no change for a user. See [Calls of other contracts](docs/same.md#calls-of-other-contracts).
- `hc same` first tries one answer of the other contract if the two versions call it with other arguments, and says so if a
  difference needs two answers. Before, two answers that the search made up could look like a change of your code.
- A fuzz test no longer makes the report of `hc gas` and `hc gas diff` `unknown`. Foundry saves no trace of it, so the report
  counts it as not measured. If there are only fuzz tests, the report is still `unknown`.
- If `hc same --expect` stops with an error, the files of `--report` and `--markdown` have the error. Before, they kept the
  result of the last run.
- `hc same` compares the ABIs as `hc diff` does. It marks each entry point whose arguments or results have other names or
  types, and `next` names them. Before, two parameters that changed places gave `same` and only `The ABIs are not equal`.
  In the JSON, `classes[].abi.result` is `changed` and was `not equal`.
- `next` in the report of `hc same` is a command with the files and options of this run. An error about a missing
  `snforge` or `scarb` says how to install it.
- Errors of `hc gas` and `hc advise` have more exact [codes](docs/errors.md): `missing-traces` if no test run is saved, which was
  `unsupported`, `foundry-failed` with the messages of Starknet Foundry if it ran no test, and `unknown-test`.

### Fixed

- `hc advise` could suggest edits that change the result: a read whose key can panic moved out of a loop, a value
  kept over a call of a stored dispatcher, and one division for two different variables with the same name. It also used
  the traces of another copy of a project.
- `hc op` could say `proved` for a wrong operation, if an input had the name of an output cell or of a shipped
  function, or if a proof file changed the goal. An output outside its declared type is wrong now.
- `hc same` compared classes that Starknet refuses, and `--ignore-reads` accepted reads in any address domain.
- In edition `2025_12` a member that is read through a snapshot has its own type, as in the official compiler.
  Before, `hc` refused correct programs, and it could choose another trait implementation.
- `hc op` and `hc rule` could accept a Lean proof that rests on an imported module with an unchecked proof. Now a proof can
  import only modules of Lean and of `HairyCairoSpec`, and each operation has a directory of its own. A proof file is still a
  program that runs with your rights, and [the page](docs/operation-workbench.md#the-lean-goal) says what the check cannot prevent.
- `hc op -o` refuses the directory of `--proofs`, because it would write over the proofs.
- `hc run` reads and shows texts with the escapes of Cairo, as the official compiler does. Before, `'a\n'` was another
  number. It also reads `0o` and `0b` numbers, and refuses a zero for each type `NonZero`.
- `hc run` compiles a Scarb project also if the project has a file `report.json`.
- `hc same` could say `different` for a write that moved to the other side of a class replacement, although nobody can see it.
- `hc diff --max-casm` judges all classes also with `--entry`. Before, a class without this entry point could be too large
  without a word.
- `hc certify` says at the top if the official compiler refuses a contract class, and has the field `official_refusal`. Before,
  the report said that this is no fault of the class.
- `--report` and `--markdown` of all commands refuse to replace an input, a saved test run, a file of a bundle or a Lean file.
- The pages of the commands that read a Scarb project say that Scarb [can start programs](docs/reference/conventions.md#projects-from-somebody-else)
  that the project names.

### Known limits

These replace the limits of v0.1.0 about gas counters and contracts.

- With a gas counter, a proof from the source says when a run has enough gas, but the bound is not tight: a run that
  starts with less may still panic with `Out of gas` although it had enough.
- The claims about calls of a contract do not say that a call ends or succeeds. They do not cover L1 handlers, and the
  model of a call is ours. Many entry points of larger contracts are refused, for example because of a loop that uses
  storage. A contract from `hc optimize --contract` can have fewer covered entry points than the original.

## v0.1.0

The first release, as source code only.

Everything here is experimental. It supports Cairo 2.22.0, and only macOS on Apple silicon is tested.

### Added

- `hc bound --compare` also lists the entry points that only the old class has.
- `hc op` says that a Lean proof does not cover an output marked `owed(..)`.
- `hc certify` compiles a Cairo file, a Scarb library or a contract class, runs every check of the build, and
  reports what is proved, what is assumed and what is not covered. It has a JSON report and exit codes for CI.
  See [the reference](docs/certify.md). It reads a contract class itself and stops if the official code in
  `hc-oracle` reads another program.
- `hc certify` can prove some programs from the Cairo source to CASM, with the exact words of a panic. The checker reads
  the source. It does not have to know the file.
- `hc optimize --contract` rewrites the Sierra of a contract so that it never costs more gas, up to the point
  where the old program runs out of gas. `hc verify` checks the result again. See
  [Optimize for gas](docs/guide/optimize.md#contracts-and-never-dearer).
- `hc gas` gives the gas of Starknet Foundry tests to source lines, and `hc gas diff` names the edits behind a
  change. See [Find where gas goes](docs/gas.md). These are measurements and not proofs.
- `hc advise` proposes patches that save gas in those tests. See [Make a contract cheaper](docs/advise.md).
- `hc bound` gives an upper limit of the gas of an entry point for all inputs. See
  [Limit the gas of an entry point](docs/bound.md), which says what is proved.
- `hc same` tells for each entry point of two contract classes whether the behaviour is the same. See
  [the guide](docs/same.md). For an entry point without a proof, the report says how many inputs came to the change, and
  warns if none did. The search also chooses the account, the block, the signature and all other fields of the
  transaction, and tries constants that only one version has.
- `hc verify --class` compares the class that you will declare with the verified program and with the original class.
  `hc optimize --contract` and `hc verify --contract` take a contract class directly, without `hc-oracle class-inputs`.
- `hc certify --casm` compares a compiled class from Scarb or the network with the code that was certified.
- The reports of `hc certify` and `hc same` have the class hash and the digest of each class, and the digests of the
  programs that made the report. `hc version` prints the commit.
- `hc diff` lists what changed between two versions of a contract: the entry points that reach other code, the ABI with
  the effect on callers, and the size. It is a comparison and not a proof. See [the guide](docs/diff.md).
- `hc op` tests a new Sierra operation, and `hc rule` a rewrite rule. See the
  [operation workbench](docs/operation-workbench.md) and the [optimization lab](docs/optimization-lab.md).
  `hc optimize --contract` has two new rules for operations on constants and repeated operations, and takes your own
  rules with `--pattern`.
  `hc op` looks for inputs without any run, says in the report what a proof does not cover, and with `--on`
  estimates [what an operation would save](docs/operation-workbench.md#is-it-worth-it) on recorded calls. `hc rule` tests a
  rule that no program has a use of on uses made from its text, says why it does not rewrite a use, and with
  `--lean` writes and proves [the equation behind a rule](docs/optimization-lab.md#prove-a-rule).
- All commands with a report have the same exit codes, options, JSON fields and words. See
  [Conventions](docs/reference/conventions.md). [Which command do I need?](docs/guide/README.md) and a shorter `hc --help`
  lead to the right one.
- `make install` checks the toolchains, builds only the tools that a user needs, and tries them once.
  `make doctor` runs only the check. See [Install](docs/guide/install.md).
- A guide for users, with a page for [each task](docs/README.md), an
  [explanation without Lean](docs/how-it-works.md) and a list of [assumptions](docs/assumptions.md).
- An [example workflow](docs/guide/examples/certify.yml) for GitHub Actions. We have not run it on GitHub.

- `hc certify` separates proofs from the Cairo source that hold only for an honest placement of memory, as the new
  claim `source-to-casm-honest`. It names the assumptions `honest_placement` and `gas_headroom`, the variables
  such as `HC_CHECK` that replaced a program, and the versions that a contract class states.
- `hc certify` checks that the compiled functions are the functions of the source with the same names, and lists them
  under each claim about the source. Before, a faulty front end could exchange or drop functions and still get such
  a claim. The check is `source-names`.
- The report of `hc optimize --contract` names the entry points that it did not compare, in `not_compared`.
- `hc-hs` reads, moves and assigns the members of a tuple, as in `q.0`.
- Errors have a [code and a next step](docs/errors.md), and with `--json` they are JSON on the standard output. The reports
  have the field `next`, too.
- A page for [scripts and coding agents](docs/guide/agents.md).
- `hc advise` has one patch for all suggestions that go together, `together.patch`. The file of a patch that breaks stored
  data says so in its name.
- `hc advise` names the entries of a map that several functions of one call read.
- `hc same --expect FILE` reads which entry points a pull request changes on purpose. The exit code tells about the
  others. `hc gas diff --max-increase` can be given again for one entry point, as in `Token.transfer=20000`.
- `hc same` and `hc gas` write their JSON report and a short Markdown table to files with `--report` and `--markdown`. See
  [Check what a pull request changes](docs/guide/ci.md#check-what-a-pull-request-changes).
- `hc gas --run --release` measures the release build, and the report names the Scarb profile.
- `hc same` proves callers of a recursive function that take its result apart and build it again, where compiler
  versions differ. See the [measurement](docs/spec/29-same-behaviour.md#296-measurements) with Cairo 2.18 and 2.22.
- `hc bound` has a second name for each parameter that stays the same when lines move, and `conditional` in the JSON.
- [What stands behind each claim](docs/spec/30-claims-of-commands.md) of `hc gas`, `advise`, `bound`, `op`, `rule`,
  `same`, `diff`, `optimize` and `verify`. A test fails if one of them prints a claim or writes a JSON field that the page does not explain.
- `hc bound` says how strong each limit is: `limit_basis` in the JSON, and the first line of each entry point.
- `hc bound CLASS --compare OLD` gives one line for each entry point with the limits of two classes, for example before and
  after `hc optimize`.
- `hc bound` warns if the saved Foundry run of the package has the prices of another Starknet version, and says what the
  last run of a loop adds.
- `hc advise` reads a value once before an `if` or a `match` if every way needs it, lists the places where it cannot, and
  lists storage variables of the type `u256` with the gas of the second slot.
- `hc advise` knows all functions of the core library that cannot reach storage.
- `hc-oracle class-repack` accepts classes of older compilers, from Sierra 1.5 on, and keeps their version. `hc optimize`
  refuses an older class at once.
- The JSON of `hc advise --measure` has the measured L2 gas alone, as `l2_gas_saving`, and the tests that passed without
  gas to compare, as `passed_without_gas`.

### Changed

- `hc-check` starts about four times faster and is a sixth of its size, because the Lean compiler is no longer in it.
  `hc certify` starts it eight times or more, so it takes about half of the time on a small program.
- `hc certify` and `hc same` show a name for an entry point only if its hash is the selector. Before, a class file could show
  any name. A name that does not fit is now a warning.
- The counts of `hc same` include the entry points of a class that only one version has.
- `hc certify` and the other commands for classes accept a class from the network, whose ABI is text.
- `hc gas` and `hc advise` stop with exit code 2 if the source changed after the tests ran. Before, they gave the gas of
  the old program to the lines of the new one, with a warning. An `--entry` that no call has is an error, too.
- `hc gas`, `hc gas diff` and `hc advise` name the tests that fail, and end with exit code 1. Before, a change that broke
  tests could pass `--max-increase`. A saved run that was stopped is `unknown`.
- The mean and the lines of an entry point in `hc gas` leave out calls that end with a panic, and say so.
- `hc gas --run --test TEXT` runs only these tests in Foundry.
- `hc advise` no longer suggests the value that was written in place of a read if the type has its own form in storage, and
  no longer reads once around a write if a function reads storage by a system call. Both patches could change results.
- A test call of an entry point that does not exist costs 0 gas in `hc gas`, and no longer makes the report `unknown`.
- `hc gas diff` names the declaration that was edited. Before, it could name another one with the same name.
- Most programs without a gas counter no longer get `source-to-casm` or `source-to-casm-exact`. **A script that uses
  `--require` with one of them has to ask for `source-to-casm-honest`**, which is a weaker claim.

- The strength `exact, if a run returns` is now `exact`, because the theorem also gives a run for each input. In the
  same way, `exact, stored file, if a run returns` is now `exact, stored file`.
- `hc certify` finds the files of a program itself, from its `mod` lines and from Scarb. Before, a faulty front end could
  leave out the first file of a Scarb project and get a claim about another file. A list from the front end that does not
  fit is an error now, and a project with a dependency gets no claim about the source.
- `hc certify` accepts a core library in any directory that `HC_CORELIB` names, and can prove a file named `lib.cairo`
  from its source. The report names the functions that are only parts of others.
- `hc certify` refuses a program that reads a file outside its directory through a symbolic link.
- The README is short. Its longer parts moved to [reference pages](docs/README.md#look-something-up) and to
  [Contributing](CONTRIBUTING.md).
- An error about a missing tool or core library names what is missing.
- `hc same`, `hc bound` and `hc certify` refuse a class file if its source changed after the build. Before, they gave an
  answer about the old code without a warning. `--allow-stale` accepts it.
- `hc bound` no longer says `for all inputs` about a limit that depends on a value of `--set`. A limit with loops, events
  or calls of other contracts is called `estimated`, and the limits say `if the call returns`.
- `hc advise --measure` no longer adds estimated storage gas to the line `measured`, and gives `tests fail` if a fuzz test
  does not pass any more. The report says which amounts are means.
- `hc op` calls the cost of a branch `estimated`, names what it did not compare, and says `unknown` if it did not search
  for dishonest runs. It no longer accepts an unfinished proof by hand if the file prints the axioms of a finished
  lemma before. `hc rule` says that `never more gas` is about Sierra and ends where the old code runs out of gas.
- `hc same` proves that every entry point that it supports is the same as itself, and as one with equal code in another
  class. Before, a function with several ways to return could stay undecided.
- `hc gas --run` and `hc advise --run` show the error of the compiler if the project does not build. Before, they
  replaced the last gas report and said that it names no test.
- `hc verify` says why a bundle does not belong to the source: the front end, the mode, or another program. If a front
  end refuses or does not support the source, it gives an error (exit code 2 or 3) and no longer says `refused`.
- `hc optimize` and `hc verify` say `unknown` if the CASM of an off-chain program is not proved to follow its Sierra, and
  that no theorem covers a whole change of CASM. The estimated gas of a contract says that it predicts no call.

### Fixed

Faults of versions of `main` before this release:

- `--report` and `--markdown` could replace a source file of your program, for example a module that the input
  names. They now refuse every existing Cairo file, manifest and input.
- `hc same` could prove two functions the same that differ, if one uses `bounded_int::trim_max` on a type
  whose greatest value is the field prime minus one.
- `hc advise` could suggest leaving out the second of two equal calls that emit an event or send a message
  to L1.
- `hc advise` could change a result if a name means something else at the second place: a division whose operand
  is declared again, a name of the contract state that is declared again, a closure with the name of a function, and two
  suggestions with `let (quotient, remainder)` in `together.patch`. A struct with a member that is read through a
  variable is no longer suggested for packing.
- `hc gas`, `hc gas diff` and `hc advise` accepted old traces after an edit in a path dependency that has only
  constants or types. They now follow the path dependencies of the manifests. The check of old class files reads each
  form of a path in a manifest.
- `hc rule` called a rule tested if each run left before the operation that the rule replaces. Such runs no longer
  count, and the report says how many there are (`inputs_left_early`). If no run came there, the exit code is 3.
- `hc same` and `hc diff` ignored a wrong name in `--entry` next to a right one. `hc same` answered `same` for two
  classes without entry points, and now says `not decided`.

### Removed

- Support for Cairo 2.19.6. Every tool accepts only 2.22.0.
- The separate optimizer programs and the option `--through`. Use `hc optimize` with `--rules`.

### Known limits

- For most programs, the proof starts at Sierra and does not cover the Cairo source.
- With a gas counter, a proof from the source allows a run to panic with `Out of gas` wherever the source can run
  out of gas, also if there was enough.
- A contract gets only the claim `sierra-to-casm`. No check covers a whole Starknet call.
- The promise "never dearer" of `hc optimize --contract` stops where the old program runs out of gas. It is about
  the meaning of the Sierra, and no theorem connects it with the CASM yet.
