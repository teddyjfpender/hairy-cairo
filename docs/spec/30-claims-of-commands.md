# 30. What each command claims

This chapter lists each text, word and JSON field of `hc gas`, `hc advise`, `hc bound`, `hc op`, `hc rule`,
`hc same`, `hc diff`, `hc facts`, `hc panics`, `hc optimize`, `hc verify` and `hc run` that states a proof, a limit, a measurement or a
saving. It says what is behind it, and what it does not say. `hc certify` has the same in [Read a report](../guide/read-a-report.md).

The list comes from the source code. `tools/test_claims.py` is a part of `make lint`. It reads the texts in the code
again, and fails

- if one has a claim word that no row here explains,
- if a report has a field that is neither in a table nor in the [list of plain fields](#fields-without-a-claim),
- if a row explains a text that nothing prints,
- if a row names an option, file, function or theorem that does not exist,
- if a row has the basis `proved` and names no theorem, or
- if a new command writes a report and has no table.

It cannot judge whether a row is right. A reviewer has to compare the row with what it names. In the tables:

- `…` stands for a value.
- The basis is a word of the [conventions](../reference/conventions.md#how-a-part-is-known). `-` stands where a text is
  no result, such as an option.
- A single word in small letters is a field or a value of the JSON report.
- Paths in the third column start at the root of the repository or at `rs/hc-cli/src`.
- A text that stops the command with an error is not listed.
- `hc bound`, `hc rule`, `hc same`, `hc facts`, `hc optimize` and `hc verify` run `hc-check` and read its answer. They trust the program that `HC_CHECK` names.

## All commands

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `proved` | proved | `hc-check` or Lean accepted this part in this run. The table of the command names the theorem. | That the whole report is proved. It covers one part, under the assumptions of the theorem. |
| `measured` | measured | A run or a saved trace, now or in your tests | Anything about other inputs |
| `compared` | compared | Two files, programs or numbers that the command read | That either of them is right |
| `estimated` | estimated | A calculation or a rule on the text, `rs/hc-cli/src/report.rs Basis` | That it is a limit, unless the text says so. It can be wrong. |
| `reported` | reported | A price table of Starknet, Starknet Foundry or the input | That it was checked |
| `unknown` | unknown | A reason stands next to it | Yes or no. It says nothing about your program. |
| `complete` | - | Every part has an answer, `docs/reference/conventions.md` | That a part is proved, or that there is something to improve |
| `finding` | - | A call or a limit is too high, a check of an operation failed, or a run speaks against a rule | That the rest is fine |
| `Exit with 0 and not with 3 if something is unknown` | - | The option changes the exit code only | That the unknown part is fine |
| `The same seed gives the same inputs` | - | The random numbers come from the seed alone | That a search with a time limit tries equally many |
| `at most this many` | - | An option for the length of the report, or for the work | - |
| `cannot write to standard output` | - | A warning. The exit code does not depend on it. | - |
| `source_check`, `current`, `no source file is newer`, `scarb build makes the same class of the source as it is now`, `nothing shows that … is your source as it is now: …` | compared | `fresh.rs`, for `hc bound` and `hc same`: the times of the files, or a new build | With `no source file is newer`, that anything compared the contents. Copied files can have wrong times. |
| `the file is not in the target directory of a Scarb project`, `--allow-stale: nothing compared the file with its source`, `Nothing compared them, so this report might not be about the source as it is now`, `newer` | unknown | `fresh.rs`. Without `--allow-stale` a file that is older than its source is an error. | That the file is old |
| `prices`, `starknet`, `source` | reported | `gas/prices.rs`: the table of a Starknet version, with the place that it was copied from | That the network uses this version now |

## `hc gas` and `hc gas diff`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `compared: the number of calls and their least, greatest and mean gas agree with the gas report of Starknet Foundry` | compared | `gas/foundry.rs agrees`, for each test and entry point: number, least and greatest exactly, mean and deviation to 1 gas. A difference is an error, `tools/test_gas.py`. | That the total of each single call was compared. Foundry prints none. With more than three calls, errors in two of them could cancel out. |
| `total`, `old`, `new`, `change` | compared | `gas/project.rs price`: the resources of the trace times the prices, checked as in the row above. In `hc gas diff`, `change` is `new` less `old`. | The gas of the transaction around the call |
| `measured: the gas of each line, from the saved traces`, `measured: from the machine trace, and the sum was compared with the total`, `inclusive`, `gas` | measured | `gas/walk.rs`: each step, builtin and withdrawal of the trace, with the prices of the Starknet version. `gas/project.rs price` stops if the lines do not add up to the total. | What another input costs. Which line gets gas for code that the compiler joined is what the compiler wrote into the class. |
| `functions`, `function`, `own`, `inclusive`, `with calls`, `… more functions` | measured | `gas/report.rs Functions`: the gas of the lines, summed for the function whose text is around the line. A line that a function calls counts for both in `inclusive` | That the rows add up: a caller has the gas of what it calls. Gas of lines that did not run is not in it. |
| `measured: paid by the call for lines that it did not run. If the call gets a part back, a rule of this report takes the same share from each of these lines`, `not_run` | measured | The sum is measured. `gas/walk.rs shrink` divides it. | That one of these lines alone is the reason |
| `unknown for …: …`, `… could not be measured`, `unknown: test …:`, `unknown: … more tests`, `untraced` | unknown | The reason follows. Exit code 3 | That these calls cost nothing. They are not in the sums. |
| `Foundry saved a call that failed in place of the test`, `Foundry saved no trace`, `Foundry saves no trace of a fuzz test, and there is no other test`, `the trace has an unknown layout` | unknown | `gas/project.rs`: what is in the trace file | - |
| `not measured: …. …`, `fuzz test`, `Foundry saves no trace of a test with many inputs`, `fuzz_tests` | reported | Foundry's gas report gives a number of runs for these tests. The exit code does not depend on them. | That an entry point which only they call costs nothing, or that its gas did not change. It is not in the report. |
| `it was measured in Cairo steps. Use --tracked-resource sierra-gas` | unknown | The trace has no Sierra gas | - |
| `measured_calls`, `of_failed_calls` | measured | The number of calls that the sums and the mean are about: the calls with known gas that succeed or, if none does, those that end with a panic. `of_failed_calls` is then true. | The number of all calls. `calls` has that. |
| `failed`, `ENDS WITH A PANIC`, `calls that end with a panic`, `, … of them end with a panic`, `, and all of them end with a panic` | measured | The trace of the call ends with a panic. In `hc gas diff`, that of at least one of the two calls. Null if there is no trace of its steps. | That the test wants something else. A test can expect the panic. |
| `failed_tests`, `test_failed` | reported | Foundry says `[FAIL]` for the test. It gives no gas for it. Exit code 1, and in `hc gas diff` only for the new version | Why it fails. That a passing test checks enough |
| `the saved run has not all tests. A filter left out … of them` | reported | Foundry's last line, `Tests: …` | Anything about these tests |
| `correct the tests in failed_tests or the change that broke them, and run all tests again` | - | The result and the exit code choose this text. It is advice and no result. | That the change is the reason |
| `measured: on the edited lines` | measured | `gas/cause.rs`: both versions have the gas of these lines | That each edit there costs something |
| `measured: the called contract costs another amount` | measured | The totals of the called contract in both traces | Why. `the largest cause in` leads there. |
| `the largest cause in`, `through` | - | The cause with the greatest change in the called entry point, with a basis of its own | That it is the only one |
| `estimated: an edited condition decides about this line`, `estimated by name: this line uses an edited declaration`, `estimated: this line chooses between branches with an edit`, `uses` | estimated | `gas/cause.rs`: the line has no edit, and a rule on the source text links it to one | That the edit is the reason. The change of the line is measured, the link is not. |
| `measured: the causes add up to the change of the measured calls`, `causes, added up over all calls:`, `causes` | measured | `gas/diff.rs`, `tools/test_gas.py` | Anything about calls whose causes are unknown |
| `causes unknown for some calls:`, `known` | unknown | One of the two calls has no gas by line | That the total is unknown |
| `a test makes another number of calls, so the pairs of old and new calls can be wrong:` | - | Calls are paired by test, entry point and number | - |
| `not compared: … … calls`, `not compared: … calls in tests that fail in the … version`, `new_calls`, `removed_calls`, `Not compared: … new and … removed calls.` | - | A call that only one version makes. It changes no exit code. | That it is cheap |
| `the two versions have no call in common, so nothing was compared` | unknown | No test, entry point and number is in both versions. Exit code 3 | That the versions are alike |
| `compared: the old totals come from a saved report. It has no source, so no causes are known`, `saved_report` | compared | `gas/saved.rs`: the totals of a report that `hc gas --report` wrote. They were checked when it was written. | That the file was not changed since, or that it belongs to the version before this change |
| `compare with the package directory of the old version to see the causes, or accept the calls over the limit with a higher --max-increase` | - | The result and the exit code choose this text. It is advice and no result. | That the change is worth its gas |
| `the new version has no call of the entry point …, and the old one has. It was removed or has another name, so there is nothing to compare` | compared | The calls of both versions. Exit code 2 | That the contract has no such entry point. Perhaps only no test calls it. |
| `the tests of the two versions ran with different Scarb profiles, and that can change the gas of any line` | - | A warning. The profile is the directory of the class file. | How much of the change comes from it |
| `measured: the tests of this package ran again with the class of --replace. It has no source lines, so no causes are known`, `replaced`, `contract`, `file` | measured | `gas/replaced.rs`: the tests ran in a copy of the package, where Foundry got the file in place of the class that Scarb made. The trace names the class of each call, and its bytes were compared with the file. The class that Scarb made was compared with the one of the first run | That the new class behaves as the old one in other calls |
| `class size (compared)`, `compared: the sizes were counted in both classes. The limit is reported: a constant of the Starknet version`, `sierra_felts`, `casm_felts`, `max_class_felts` | compared | `gas/class.rs`: felts of both classes. `gas/prices.rs` has the limit. | That Starknet accepts the class. It has other limits too. |
| `class hashes`, `not known without an ABI`, `class hash … in both versions`, `class hash … -> …`, `classes`, `class_hash` | compared | `identity.rs hash`: the official library in `hc-oracle` computes the hash of the class file that Foundry's trace names. It is null for a class without an ABI | That a deployed contract has this class |
| `above the limit` | compared | The new class has more CASM felts than the limit | - |
| `OVER THE LIMIT`, `… over the limit`, `no call over a limit`, `Limit`, `limit`, `over_limit`, `calls_over_limit` | compared | The growth of the call is above `--max-increase`. A limit with a name comes before the limit for all. Exit code 1 | That the other calls did not grow. Without `--max-increase` there is no limit. |
| `none` | - | A class that only one version has, or an entry point without a limit | - |
| `equal call` | compared | Calls of an entry point with the same old and new total are one row | That they did the same |
| `Measured in Starknet Foundry tests, Scarb profile …, prices of Starknet …. The number of calls and their least, greatest and mean gas agree with its gas report` | measured | The Markdown file, from the same report as the JSON | - |
| `Dearest line`, `Largest change`, `Largest cause` | measured | `gas/markdown.rs`: the first line, call and cause of each entry point. A call over its limit comes before a larger change. | That the cause explains the whole change. Its basis stands in the cell. |
| `ran` | reported | False if the trace has no class and no gas, for example because the entry point does not exist | - |
| `is not a limit. Write 5000 for gas` | - | The value of `--max-increase` cannot be read. Exit code 2 | - |
| `saved traces`, `use the gas of Starknet Foundry tests, or compare versions` | - | What the command reads and does | - |
| `Fail with exit code 1 if a call costs more than this above the old version: 1% or 5000. Give it again for an entry point with a limit of its own: Token.transfer=20%, or for the calls that end with a panic in both versions: panics=20%.`, `limit`, `limit_of_panics` | - | An option | - |
| `look at the edits in causes of each call over the limit, or accept them with a higher --max-increase`, `read the reasons after unknown. --test and --entry leave out what cannot be measured, and --run makes new traces` | - | The result and the exit code choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That an edit is wrong, or that new traces make an unknown part known |
| `no test run is saved: … is missing`, `run hc gas … --run. It runs the tests with Starknet Foundry and saves the run`, `correct this, and run the command again` | - | `gas/project.rs`, `gas/foundry.rs failure`: a file is not there, or Foundry stopped before a test ran. Exit code 2, and no gas was read | That the next run succeeds |
| `no change`, `… no change in …` | measured | Every pair of measured calls has the same total | Anything about calls that were not measured. They are named. |
| `… ran no code and cost no gas, for example because this entry point does not exist` | measured | The trace has the call, without a class and without gas | - |
| `failed: test … does not pass…, so it has no gas here`, `no gas need`, `statement … has no gas need`, `this trace has no gas data` | unknown | Why a call or a test has no number | That it costs nothing |

## `hc advise`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `Propose patches that save gas in Starknet Foundry tests` | estimated | The rows below | That a call which no test makes gets cheaper |
| `estimated: rules on the source text found the places, and each saving comes from the measured gas of the lines`, `Nothing is proved, and no file was changed`, `estimated: rules on the source text found it. Nothing is proved`, `place` | estimated | `gas/advise/rules.rs`, `gas/advise/suggest.rs`, `gas/advise/flow.rs`: names and declarations in the source text. `tools/test_advise.py` has places where the edit would be wrong. | That the edit keeps the behaviour. Read `safe if`, and compare with `hc same`. |
| `estimated: from the measured gas of the lines that the edit removes`, `estimated: … of … gas in a call of`, `(mean of the … calls that get cheaper)`, `saving`, `estimate`, `all_calls` | estimated | `gas/advise/cost.rs`: the gas of the lines in the saved traces, less what the new lines should cost. In the test package each estimate is within 15% of the measurement. | An upper or a lower limit. The compiler can inline in another way after the edit. |
| `best_call` | estimated | `gas/advise/cost.rs best`: the most that one call saves which does not fail, or 0 if the calls together get dearer | That each call saves as much. `entries` has the mean of the calls that get cheaper. |
| `failing_calls` | measured | The calls that fail in the tests. `best_call`, `entries` and `dearer_calls` leave them out, `all_calls` has them. | - |
| `total` | compared | As in `hc gas`, as a mean of the calls that get cheaper | - |
| `estimated: … of the calls get dearer, by a mean of … gas`, `dearer_calls`, `dearer_by` | estimated | The same calculation | That no other call gets dearer |
| `estimated: also … gas less in a transaction that stores a new value`, `estimated: the slots that the rule saves, times the price of the protocol for a slot that was empty`, `new_slot` | estimated | The number of slots by the rule, times the price of a new slot | That the slots were empty |
| `measured`, `measured: the edit was built, and the project's tests ran on a copy`, `measured: … gas less`, `and … L1 data gas less`, `l2_gas_saving`, `l1_data_saving` | measured | `gas/advise/measure.rs run`: the gas that Foundry prints for each test, before and after the edit. If a test that passed does not pass any more, the result is `tests fail`. | Anything about calls that no test makes. Foundry prints the gas of a test with `~`, as an approximate number. |
| `passed`, `of them without gas to compare`, `passed_without_gas` | measured | `passed` counts all tests that passed with the edit. The others are the fuzz tests among them, for which Foundry gives a range. | That they got cheaper |
| `estimated: … of it in their calls` | estimated | The estimate for the traced calls of these tests, next to the measurement | - |
| `fewer new storage slots`, `estimated: the measured saving that the lines do not explain, divided by the price of a slot. saving leaves out the gas of these slots`, `new_slots_saving` | estimated | `gas/advise/report.rs new_slots`: the rest is rounded, and L1 data gas limits it | A count of slots. No trace has one. |
| `estimated: what a rule needs to be safe, and safety is the kind of the rule`, `assumes`, `safety`, `safe if:` | estimated | The rule itself. Where the text says that a rule or the compiler checked something, it did. The rest is for you to check. | That it is safe |
| `Safe`, `same-value` | estimated | The rule replaces an expression by one with the same value, if the assumption holds | That it is proved |
| `No later line uses the variable. A rule on the source text checked that, and the compiler refuses the program otherwise` | estimated | `gas/advise/rules.rs`. A use after a move is a compile error. | - |
| `Nothing between these lines writes this variable or calls another contract`, `The function only reads, and nothing between these lines writes what it reads or calls another contract`, `The key does not change between these lines. A rule on the source text checked that`, `The storage is read and written as before`, `The loop writes no variable with this name and calls no other contract. A rule on the source text checked that`, `A rule on the source text checked that by names` | estimated | `gas/advise/effects.rs` and `gas/advise/flow.rs`: names, and what a function that is not known could do | That two names with one storage address are seen, such as an address that is computed by hand |
| `A loop that runs zero times gets dearer by one read` | estimated | The read moves in front of the loop | - |
| `The declared types of the factors are right. The compiler checks that. The product is the same and cannot overflow` | estimated | Two values below 2^128 have a product below 2^256 | - |
| `The gas limit is high enough. With too little gas the call still fails, but later. A call that runs this code can pay a little more. Code that must not panic cannot use this` | - | What `withdraw_gas` does in a branch | How high the limit has to be |
| `The answer is the same during one call of an entry point` | reported | The caller, the block and the time are fixed for a call by the protocol | - |
| `new code cannot read the old data`, `a deployed contract cannot read its old data after this change` | - | The storage layout changes, `gas/advise/rules.rs` | That a new contract is affected |
| `If the key is the same and the value cannot change in between`, `If it cannot change in between`, `It is the same in the whole call, so if the functions can take it` | unknown | Nothing checked it. The text asks you to. | - |
| `the call on … has the same result on`, `nothing in the loop changes it`, `nothing uses it after line`, `in fewer slots:` | estimated | The reason of a suggestion, by the rules above | - |
| `… read… all … storage slots of the struct, and the function uses … of them`, `The slots of the other members hold values of their types, as the code of this contract writes them. If one does not, the old code panics and the new code does not` | estimated | `gas/advise/members.rs`: the declaration of the struct, and each place in the text of the function that names the variable | That no other contract code or old class wrote a value that does not fit |
| `unchanged-members`, `… read… or write… all … storage slots of the struct. The function changes … of them, and uses …`, `Nothing between the read and the write writes this variable or calls another contract. A rule on the source text checked that by names. …` | estimated | `gas/advise/flow.rs` and `members.rs`: a walk through the text of the function, with the names of the storage variables that each called function can write | A proof that nothing changes the struct in between |
| `the unchanged members of …`, `the write gives all members the values of an earlier read, and …. If the other members cannot change there, write only the ones that this function changes` | estimated | `gas/advise/flow.rs`: the first line between the read and the write that can change the struct. The gas is that of the write | That the write is wrong, or that the members can change |
| `a value of type … cannot be used twice`, `functions with this name have different types`, `a write to the same variable` | - | Why there is no edit | That an edit by hand is impossible |
| `Not suggested, because it may be unsafe or is not known:`, `gas`, `skipped` | unknown | The reasons follow, the dearest place first | That these places are unsafe |
| `The second slots cost one call an estimated …` | estimated | `gas/advise/wide.rs values`: half of the storage gas of these lines in the measured call that pays most for them | That a value fits in a `u128`. What the checks and conversions then cost. |
| `No suggestion saves enough gas in the measured calls`, `more suggestions (--limit, --min-saving)`, `not_shown` | estimated | The two options and the rules | That nothing can be saved |
| `other places were not run by a measured call`, `not_run` | - | No trace has gas there, so there is no estimate | - |
| `changes the same text as`, `overlaps` | compared | Two edits overlap | - |
| `Leave out suggestions that save less gas than this`, `on a copy of the project: build it, run all tests, compare the gas`, `and the one for all together`, `with the saved traces` | - | What an option or the command does | - |
| `unknown: ……: …`, `unknown: test …:`, `unknown: …:`, `broken_files`, `untraced` | unknown | Calls, tests or files that could not be read. Calls with the same reason are in one line. Exit code 3 | - |
| `failed_tests` | reported | As in `hc gas`. Exit code 1. The suggestions are from the other tests. | - |
| `builds`, `compared: the compiler of scarb accepted a copy with the common patch`, `compared: the compiler accepts a copy with this patch. No test ran with it` | compared | `gas/advise/measure.rs Checker`: `scarb check` on a copy, if this command also ran the tests of the project. With `--measure` they ran on the copy, and `measured` has the result. | That a test passes, or that the behaviour is the same |
| `not tried: nobody built this patch. --measure builds it and runs your tests` | unknown | The saved traces were read, and nothing ran | That the patch does not build |
| `apply none of the patches. Each one was tried, and measured says why it is not good` | measured | With `--measure`: with each patch alone, the copy did not build or a test failed | That no change by hand can save gas |
| `keep a copy of the project`, `run scarb build and the tests, compare the gas with hc gas diff and the behaviour of the class files with hc same --ignore-reads, and ask again` | - | The result and the exit code choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That a patch is right for your program. The reader has to judge what it `assumes`. |
| `fuzz_tests` | reported | Fuzz tests, as in `hc gas` | That a change saves nothing in code which only they call |
| `a … times a … fits, and a product of two u256 costs several times more` | estimated | The bits of the declared types: a product of two numbers with 64 bits has 128. The gas of the edit is in `estimate`. | How much it saves |
| `are read together and fit one slot as members of a packed struct` | estimated | `gas/advise/rules.rs HALVES`: the bits of the declared types fit into the low 128 and the 123 above them | That their values are read together in every call |

## `hc bound`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `Limit the gas of an entry point of a contract, for all inputs` | estimated | The rows below | That the limit is proved |
| `at most … gas for all inputs, if the call returns`, `limit`, `fixed`, `parts`, `gas`, `conditional` | estimated | The sum of `parts` and of the `parameters` with a value. The next row says when it is stronger. `fixed` is the sum of `parts` alone. `tools/test_bound.py` compares it with measured calls and with random runs. | The gas of the transaction, new storage slots and L1 data gas. A limit for a call that runs out of gas. How near a call comes to it. |
| `(estimated)`, `(proved, if the prices are right)`, `limit_basis` | - | `gas/bound/program.rs counts`. `estimated` if the call can reach a loop, an event, a call of another contract or another system call with a price that depends on its arguments, or if `hc-check` did not accept the numbers. Otherwise `reported`: the theorem covers the program, and the entry charge and the prices of system calls are constants of the Starknet version. | That the prices are right |
| `proved`, `proved: what the program takes from the gas counter (…)`, `hc-check accepted these numbers: a theorem in Lean says that the Sierra program takes at most this gas from its counter, under the listed assumptions` | proved | `HairyCairoChecker.Gas.Limit.Capped.sound`. `gas/bound/proof.rs check` compares the receipt with the class and the numbers. | Anything about CASM or the Cairo source. The class is one that `hc-oracle` decoded. The entry charge, the prices, and how often a loop repeats |
| `gas(entry) - gas(return) <= cap(entry) + sum(runs(j) * price(j), counted calls j) + excess of system calls` | proved | The statement of `HairyCairoChecker.Gas.Limit.Capped.sound` in the receipt. It is about runs that return. | How large `runs` and the excess are |
| `assumed:`, `assumptions` | - | The premises of the theorem, from the receipt | That they hold. [The trust base](02-trust-base.md) explains the two with a name. |
| `theorem`, `proof` | proved | `HairyCairoChecker.Gas.Limit.Capped.sound`, the name in the receipt of `hc-check`. `proof.status` is `proved`, `refused` or `not_run`. | That `limit` is proved |
| `receipt`, `cap`, `counted`, `syscalls`, `costs_sha256`, `sierra_sha256`, `sha256` | - | The numbers that `hc-check` gets, and the file that they belong to. In the report, `counted` lists what repeats, with `count`, `gas_each` and `gas`. | That a `count` is proved. It is estimated. |
| `class hash …`, `not known without an ABI`, `class_hash` | compared | `identity.rs hash`: the official library in `hc-oracle` computes the hash of the class file. It is null for a class without an ABI | That a deployed contract has this class |
| `nothing is proved:`, `refused` | - | `hc-check` refused the numbers or did not run. The limit is then estimated. The exit code does not change. | That the limit is wrong |
| `Do not run hc-check. Nothing in the report is then proved` | - | `--no-check` | - |
| `calculated by hc bound for all inputs, and not proved: how often a counted loop runs, the lengths of events, and the prices of system calls`, `estimated: how often loops run, the lengths of events, the prices of system calls` | estimated | `gas/bound/count.rs` follows the program with what is known before the call | - |
| `Compare with the limits of another class, such as the one before hc optimize`, `compared: the limits of … (new) with those of … (old)`, `compared: two upper limits, each without the parameters. The gas of a call can change by another amount`, `compared`, `change`, `old_parameters`, `new_parameters` | compared | `gas/bound/report.rs with_old`: `fixed` of the entry points with one selector in both classes. Each class has a `proof` of its own. | The gas of a call. A limit is for the dearest path, and another path can change in another way. |
| `Each limit is for all inputs, without what the parameters add. A limit does not say how the gas of one call changes. Without --compare, the report has the parts and the paths` | - | The row above | - |
| `measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because a limit is not the gas of a call` | - | The text of `next` with `--compare`. It is advice and no result. | - |
| `these are the prices of Starknet …, and the saved test run of this package has those of …. A measured call can cost more than a limit with other prices. To compare them, use --prices …` | compared | `gas/bound/report.rs other_prices`: the price table that explains the saved gas report next to the class | Which prices the network has now |
| `besides these, the part above has one run without a repetition, … gas at most. It can go through the loop and end with a panic`, `last_run` | estimated | `gas/bound/caps.rs Caps`: the `cap` of the function that repeats, which is one of the numbers that `hc-check` gets | That a call can take it |
| `a limit that can be tighter, and that no proof covers. It leaves out paths that hc bound finds impossible`, `estimated_limit`, `estimated_fixed`, `the dearest path that was found, … gas (estimated):`, `path` | estimated | `gas/bound/count.rs` | That a call can take this path |
| `path_not_run` | estimated | Gas on the dearest path that pays for other paths | - |
| `called from`, `called_from` | compared | `gas/bound/program.rs called_from`: the calls in the Sierra program, with the lines from the debug information | That each of these lines runs |
| `each of the … of …`, `repetitions` | compared | `gas_each` of the same parameter in both classes. The name without a line connects them | That both classes repeat equally often |
| `the class has no names of functions, so a loop can only have a line. For names that stay when lines move, add this to Scarb.toml and build again. It changes only debug data: [profile.….cairo] sierra-replace-ids = true` | compared | `sierra_program_debug_info.user_func_names` of the class file is empty | - |
| `loops` | - | For each function that repeats, the gas of one time and its lines. The gas is a part of the numbers that `hc-check` gets. | How often it repeats |
| `the limit holds only for calls that stay within the values given with --set. Nothing checked them`, `at most … gas …, but only for calls that stay within the values set below. Nothing checked them`, `… = … … at most`, `The limit then holds only for calls that stay within the value` | - | `--set`. `conditional` is true. | That a call stays within them |
| `no limit yet:` | unknown | A parameter has no value. Exit code 3 | That there is no limit |
| `unknown …: …`, `gas for each of the`, `parameters`, `unit`, `meaning`, `gas_each`, `value`, `includes`, `count` | unknown | What the parameter means, and the price of one unit | - |
| `felts in the keys of all events from here`, `felts in the data of all events from here`, `felts in the payload or the constructor calldata of all system calls from here` | - | The unit of a parameter, for the whole call | - |
| `This code writes at most … slots (estimated, without called contracts)`, `an unknown number of`, `estimated: storage writes of this code. Those of called contracts are not counted`, `at_most`, `new_slots` | estimated | `gas/bound/count.rs`: writes on the dearest way | How many of them were empty. What called contracts and library calls write. |
| `for a call that returns, with a value or a panic. The gas of the transaction around it, new storage slots and data gas are not in it. limit_basis is the weakest basis of its parts` | - | What `limit` means | - |
| `Fail with exit code 1 if a limit is above this`, `the report has all entry points`, `max` | - | Options | - |
| `without a line stays the same when lines move` | - | The name comes from the function | That it stays if the function gets another name |
| `add --set 'NAME=VALUE' for each of these, with the most that you know to be possible, for example because the contract checks it: …`, `make sure that no call goes above the values of --set, because nothing checked them: …`, `make the lines in path cheaper, for example with hc advise, or accept the limit with a higher --max` | - | The result and the exit code choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That a value of `--set` is right. `hc bound` never checks one. |

## `hc op`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `no wrong result, by Lean: for …, every run that leaves the code gives what the meaning says, whatever the prover writes. Not proved: that each input has such a run. It is about arguments in a function's parameter cells, and no certificate uses it`, `all inputs of its types`, `given`, `proved …`, `proved meaning …`, `proof_says`, `Lean checks the proof at the end. It says that no run which leaves the code has a wrong result, for every input that meaning allows and whatever the prover writes. It does not say that each input has such a run. The arguments are in the parameter cells of a function. No certificate uses it` | proved | `HairyCairoSpec.Refine.Operation.Computes` holds for the code and the meaning. `op/lean.rs proves` lets Lean check the file. A new theorem at its end has the goal as its type, and Lean names `propext`, `Classical.choice` and `Quot.sound` at most as its axioms. | That the operation always has a run. That its price or its hints are right. That a compiler may use it. A proof by hand is a Lean file that can run code, so read one that somebody else wrote. |
| `Nothing here is proved. Goal says what must be proved`, `What must be proved.`, `starts a proof`, `theorem proof : Goal`, `Operation.proof`, `theorem … : … := … #print axioms …`, `nothing` | - | The Lean file without an accepted proof | - |
| `nothing. --lean SPEC tries it`, `nothing: the automatic proof does not get through, and there is no proof by hand at …`, `nothing: the automatic proof does not get through. -o DIR writes what is left, and --proofs DIR takes a proof by hand`, `The automatic proof does not get through. Lean says: text …`, `the automatic proof`, `left_to_prove`, `warning: …: no operation of … has this name, so the proof was not used` | unknown | What Lean said about the goals that are left. The exit code stays 0. | That the goal is false |
| `the Rust and Haskell backends emit the same … and …` | compared | `op/harness.rs`: words and hints of both backends | That they are right |
| `the places of … match the code`, `. Not compared: …`, `nothing that the workbench can compare` | compared | `op/check.rs references`: new variables, constants and empty outputs, and `ap` changes that are declared as `newvars` | Anything about the outputs and changes that it counts as not compared |
| `each price has the steps and range checks of the dearest path, of`, `the dearest path uses`, `. Not compared: …` | compared | `op/check.rs costs`: the paths through the emitted code | The price of what it names as not compared |
| `estimated … …`, `steps`, `range_checks`, `holes`, `ap` | estimated | `op/path.rs`: steps, range checks and memory holes of the paths through the emitted code. The price is the one of the description. | That a run took these steps |
| `declared`, `range_checks96`, `builtins`, `gas` | reported | The price of the description, with the prices of the compiler library | That it is the right price. The rows with `compared` say what was checked. |
| `measured … … ended here`, `on cairo-vm agree with the meaning`, `runs` | measured | `hc-oracle code-run` runs the code with chosen and random inputs, `--inputs` and `--seed` | Anything about other inputs |
| `none found on … inputs. Every choice was tried on … of them. This is a search, not a proof` | measured | `op/forge.rs search`: values for the cells that a prover chooses | That there is no dishonest run |
| `not searched for dishonest runs` | unknown | The operation uses a builtin or an instruction that the search does not model. The exit code stays 0. | That it is safe |
| `a dishonest prover can end in … with […] for …, and cairo-vm accepts it` | measured | The search found the memory, and `cairo-vm` ran it to the end. Exit code 1 | - |
| `lines with range checks are needed: without one, the search finds a wrong result` | measured | The same search with one check less. `cairo-vm` does not run these. | That the other checks are not needed |
| `the search still finds no wrong result. The check may be redundant, or the search too weak` | unknown | The same search | - |
| `runs give the same results as` | compared | The official operation with the same inputs, by `like` | Equality for other inputs |
| `the same` | compared | The words of both codes are equal | - |
| `a pointer compared with a number`, `is not set on every path to this branch`, `nothing says what it computes:`, `cost not checked:` | - | Why a check cannot go on. The last three are failures. | - |
| `proved nothing: … changes the operations, so no certificate covers this`, `warning: …:…: … computes its meaning only if …. The program has … of it, and nothing checks the condition there` | - | `hc compile --operations` | - |
| `… gas, … steps, … range checks for these lines. That would save … gas, … of the gas of all recorded lines. By declared prices, without the stores and jumps around them. Nothing checks that these lines compute the meaning`, `saves`, `before`, `after`, `recorded_calls`, `recorded_gas`, `runs` | estimated | `engine/lab/worth.rs`: declared prices times the recorded runs, for the places that have all lines of `replaces` | That the operation can take the place of these lines, or what a call would cost |
| `uses`, `not_counted`, `unread` | compared | The places in the programs that the command could read. Those where other code needs a result that the operation does not give are not counted. | That more programs have as many |
| `no estimate for recorded calls: a check failed, or the price is not fixed` | - | Why there is no estimate | - |
| `its price, its results and its proof goal`, `The built spec directory of this repository, with which Lean checks proofs`, `It checks each Lean goal and tries to prove it`, `a Lean goal for every operation`, `Look for a dishonest run on this many of them`, `Lean proofs by hand`, `This estimates what each operation would save on the recorded calls, in place of the code that its replaces block names` | - | What the command or an option does | - |
| `origin` | compared | `op/mod.rs origin`: whether the description is a shipped one, a change of one, or a new one | That Cairo has the operation as described |
| `refused`, `dishonest` | - | Names of a kind of failure and of a check | - |
| `failures` | - | A check that found a mistake, with `line` and `why`. The basis is the one of the check. Exit code 1 | That there is no other mistake |
| `notes` | - | Advice with a line. It fails no check. | That the operation is wrong |
| `correct the line that each failure names, and run this again` | - | The result and the exit code choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That the named line is the cause |
| `no honest run for …: …` | measured | The runner stopped with this input. It is a failure. | - |
| `no input ends in …` | measured | No chosen or random input came to this branch. It is a failure. | That none exists |
| `no path of the code reaches this branch` | compared | `op/path.rs`: the paths through the emitted code. It is a failure. | - |
| `no shipped operation … with these arguments: …` | - | The operation after `like` cannot be built. It is a failure. | - |

`"proved": true` in the JSON is the first row of this table, with its limits.

## `hc rule`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `equal results and never more gas, for all inputs, until the old code runs out of gas. This is about Sierra and not about CASM`, `… of … accepted together: …`, `proved` | proved | `HairyCairoChecker.Improve.improves_sound` through `hc-check sierra-improves`, on this use or on this program. [Chapter 25](25-improvement.md) has the claim and its premises. | That the rule is right for every program. That it saves something. |
| `refused`, `all … that the rule rewrites` | - | `hc-check` did not accept this use. The reason follows. | That the rule is wrong |
| `no function of this program has a branch. Then each has one price, a cheaper version has another one, and the checker compares programs at equal prices`, `cannot enforce cost at statement`, `an entry point has no branch after this, so it has one price and not the given one. A caller with a branch would do` | - | The gas solver of the pinned compiler finds no solution at the prices of the entry points, or there is no entry point that can have a chosen price. | That the rule is wrong |
| `the equation, …: find… always takes the branch and gives the results of then. This says nothing about gas`, `proof`, `equation` | proved | `HairyCairoSpec.Improve.Follows` for the operations of the rule. `op/lean.rs proves` lets Lean check it, and Lean names `propext`, `Classical.choice` and `Quot.sound` at most as its axioms. | That `hc-check` has the equation in its library, or that a program has a use. A proof by hand is a Lean file that can run code, so read one that somebody else wrote. |
| `the automatic proof does not get through. These are the numbers that are left. The equation takes any value for an operand, whatever its type. So a goal can be false for a right rule that needs the range of a type`, `the automatic proof`, `the automatic proof:`, `HairyCairoSpec.Improve.Rules.proof`, `--proof FILE writes a file with the start of a proof`, `… is new and has the start of a proof. lake env lean FILE in … shows what is left` | unknown | What Lean said. The exit code stays as it is without `--lean`. | That the rule is wrong |
| `Lean refuses the supplied proof` | - | An error of Lean, `sorry`, or another axiom in the file of `--proof`. Exit code 1 | That the rule is wrong |
| `Nothing was tested, so nothing speaks for this rule or against it`, `A rule is unknown if no run tested it`, `tested` | unknown | No kind of use ran. The rows with `not run` have the reason. Exit code 3 | Anything about the rule |
| `made_from_text` | reported | No program has a use, so the command made one from the text of the rule | That a program has such a use |
| `The answers above are complete. What follows tries …, with several runs of the optimizer for each. --judge 0 leaves it out` | - | The kinds of use up to `--limit` are done. The field `complete` is true after the last whole program. | That all kinds of use were tried |
| `equal results on` | measured | `engine/lab/fragment.rs`: both codes ran on chosen inputs | Anything about other inputs |
| `wrong on … of …. The smallest found:`, `wrong` | measured | Two runs with other results. `engine/lab/fragment.rs shrink` makes the input smaller step by step. | That no smaller input exists |
| `dearer with …: … -> … gas`, `dearer` | measured | Two runs with the gas of the solved prices | - |
| `saves` | measured | The least and the greatest saving on the inputs that ran, with the code around the use | A limit for other inputs |
| `the kinds above save … to … gas: runs of each use times what it saves by itself`, `runs`, `recorded`, `recorded_calls` | estimated | `saves` times the recorded runs. A kind that did not run or is not shown counts as zero. | What the calls would cost with the rule |
| `uses`, `programs_with_uses`, `functions`, `places`, `mined`, `unread` | reported | Counted in the programs that the command could read. `unread` has the reason for the others. | That more programs have as many |
| `saved by the solved price: this rule …, the other rules …, all together …`, `estimated_gas` | estimated | `engine/price.rs contract`: solved gas times an estimate of how often each statement runs. It ranks versions. | The gas of a call |
| `the best program that was found with all rules has … of this one` | estimated | The search of the optimizer, which has a limit ([chapter 27](27-optimizer.md)) | That there is no cheaper program |
| `whole_programs`, `notes`, `word` | - | The rows of this table for the programs with the most recorded calls, up to `--judge` | Anything about the other programs |
| `these operations cost at most … gas there by the declared prices, … of all recorded lines`, `All open ones together name operations with at most … gas, … of all recorded lines. These have at least … gas by the declared prices. Each operation counts once here`, `gas_at_most`, `open_gas_at_most`, `recorded_gas`, `price` | estimated | `engine/lab/mine.rs`: the price of the dearest branch times the recorded runs. `recorded_gas` counts the cheapest branch of all lines | A saving. The code in their place costs something, and code around them can go too. |
| `open`, `in_others` | compared | No shipped rule names the operation, or one of `REUSED` in `engine/lab/mine.rs`. `in_others` counts operations that another candidate names too. | That a rule for it would be right |
| `again on the same operands`, `again on the same address` | compared | The scan of one function: the same operation ran before with equal operands | That a rule may use the first result |
| `needs another claim: the theorem keeps every request`, `another claim: … is a request to the system, and the theorem keeps all requests`, `a definition of …: the checker only knows that equal operands give equal results`, `a proved equation in spec/HairyCairoSpec/Improve/Rules.lean: every operation has a meaning. --lean SPEC writes it and tries to prove it`, `with its proof`, `state` | - | What a proof still needs, from `hc-check sierra-meanings` | That a proof exists |
| `unknown` | unknown | The checker has no meaning for the operation | - |
| `Look for operations that a rule could save`, `Try all uses together`, `those with the most recorded runs first`, `The built spec directory of this repository, with which Lean checks proofs`, `The rule becomes an equation, and Lean tries to prove it`, `A Lean file with a proof of the equation by hand, as theorem proof` | - | What an option does | - |
| `correct the rule with the smallest input that is wrong or dearer, or exclude it with when`, `finish the proof. lake env lean with the file of --proof, in the directory of --lean, shows what is left`, `read after not run why nothing was tested, or name a program with a use of the rule with --on` | - | The result and the exit code choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That the rule is right for the other inputs. The input is the smallest one that was found. |
| `no program has it. It is made from the text of the rule`, `open: no shipped rule names it` | compared | The programs that you gave, and the rules in this build | That no program has it |
| `no input` | - | The piece of code has no arguments | - |
| `rule fits-` | - | The name of a rule that `--mine` proposes. The rule is then tested like any other. | - |

`complete` as the result and exit code 0 say that each rule had at least one kind of use that ran, and that no run
speaks against it. They do not say that a program has such a use, that each program could be read, or that anything is
proved. The report has a line for each of these.

## `hc same`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `same`, `proved`, `… same (proved)`, `Same means: the two Sierra programs make the same system calls with the same data in the same order, end in the same way and return the same data, for all arguments, all states and all answers of other contracts, if both programs get the same ones. The proof is about Sierra, not about the machine code or the ABI`, `claim` | proved | `HairyCairoChecker.Same.same_sound` through `hc-check sierra-same`, for each entry point. [Chapter 29](29-same-behaviour.md) has the claim and its premises. | Anything about gas, CASM or the Cairo source. The declared types of the parameters are not compared. A class without entry points is `same` as well. |
| `same apart from reads`, `… … (proved),`, `proved, but the storage reads can differ`, `Same apart from reads means: the same, but the two programs may read other storage, more of it or in another order, and may ask for the execution info at other times. The proof takes it that a storage read succeeds and changes nothing, that its value depends only on the address and on the other system calls before it, and that the execution info stays the same during the call`, `claim_apart_from_reads` | proved | `HairyCairoChecker.Same.same_sound` for the declarations with `Reads.steady`, only with `--ignore-reads`. The premise is about the network, and no theorem shows it. [Chapter 29.7](29-same-behaviour.md) | That both versions read as often. That a removed read cannot panic by the check of its type: such an entry point is not decided. |
| `same apart from panic data`, `same apart from reads and panic data`, `proved, but the data of a panic can differ`, `proved, but the storage reads and the data of a panic can differ`, `Same apart from panic data means: the same, but if a call panics, the data of the panic can differ. Both programs panic for the same calls, after the same system calls. A contract or a client that reads the data of the panic can act in another way`, `claim_apart_from_panic_data` | proved | `HairyCairoChecker.Same.same_sound` for a reader who is `Quiet`, only with `--ignore-panic-data`. [Chapter 29.8](29-same-behaviour.md) | That nobody reads the data of the panic. That the new text is right. |
| `… of them panicked in both versions with other data, which --ignore-panic-data accepts`, `other_panic_data` | measured | The inputs that agreed apart from the data of the panic | - |
| `Gas is not compared. One version can run out of gas where the other does not, and it can give the contracts that it calls another amount`, `gas` | - | The exception in the theorem | - |
| `different`, `… different (measured)`, `What differs: …. The input:`, `difference` | measured | `rs/hc-oracle/src/differ/mod.rs`: both classes ran on the official runner of Cairo with this input, and showed something else | That a contract can come into the state that the search chose. The runner is not the one of Starknet. |
| `made by calls`, `new contract`, `chosen`, `state`, `These calls of the old version make the state before it:`, `This is the first call of a new contract`, `made`, `… of these inputs began in a state that calls of the old version make` | measured | `rs/hc-oracle/src/differ/state.rs`: the old class ran its constructor and the listed calls on the official runner, one after the other | That these callers, times and answers of other contracts occur on a network |
| `The first event, message or call that differs:`, `What a called contract can see: …`, `storage …: old …, new …`, `no change`, `nothing more`, `first` | measured | `rs/hc-oracle/src/differ/parting.rs`: the same two runs | - |
| `Differences that the search met, by kind: …. Others can exist`, `kinds` | measured | `rs/hc-oracle/src/differ/mod.rs`: the inputs on which both versions ran to their end and differ, without those that need two answers to two calls | That there is no other kind, or how often a kind is seen on a network |
| `The search signed this call with a key of its own: private key …, public key …. On a network only the holder of the key in the contract can sign`, `both versions check …`, `…: checks …`, `the signature for the hash …: …`, `valid`, `NOT valid`, `…: checks no signature`, `signatures`, `checked`, `… came to the check of a signature, … of them with a valid one from a key of the search`, `the search could not sign, so it says nothing about the code after the check of the signature` | measured | `rs/hc-oracle/src/differ/sign.rs`: what the run gave to a function with the form of `check_ecdsa_signature`, and a signature of the library `starknet-crypto` for this hash | That a holder of a real key signs this, that another scheme was seen, or that the function is the one of the core library |
| `These two calls got different answers, which the search made up. With one answer for both it saw no difference`, `if two different calls of other contracts get different answers`, `other_answers` | measured | `rs/hc-oracle/src/differ/mod.rs join`: runs of this input with the answer of either call for both | That no other input shows a difference with one answer, or what the real contract answers |
| `names`, `places` | compared | `same/words.rs`: the hash of the name is the address or the selector. `rs/hc-oracle/src/differ/places.rs`: the hashes that the runs computed with the Pedersen builtin | That the variable has the type that the source gives it |
| `not decided`, `… not decided, … without a counterpart`, `The proof stopped:`, `the proof stopped`, `Not decided says nothing about the behaviour`, `obstacle` | unknown | The place where the search for a proof stopped, and the reason. Exit code 3 | That the behaviour changed |
| `no counterpart`, `no counterpart: only in the … version. Nothing of this class was compared`, `only_in` | compared | A class or an entry point that only one version has. Exit code 3 | What it does |
| `Callbacks: these are the same, but they call other contracts, and a proof takes the answers as given: … If a called contract calls this one back, their results can change too. It can call: …`, `… the same, but call other contracts, and the proof takes their answers as given`, `one of … … that this run did not compare`, `callbacks`, `callers`, `changed`, `left_out`, `calls_out` | compared | `same/callbacks.rs`: the operations that an entry point can reach in either program, and the answers for the other external entry points of the class | That a called contract calls back, or which entry point it calls. Without this line, that a user sees no change: the called contract can have changed too. |
| `… … the same… but can call a contract of another class. If that class changed here, the results can change too`, `, or the …,` | compared | `same/callbacks.rs`: the same count for the classes of one comparison | Which class is called |
| `counts`, `class_counts` | - | The number of entry points and of classes with each answer | - |
| `source_places` | - | Whether the classes have the places of their source | - |
| `What a proof rests on besides Lean:`, `hc-check does what its Lean source says. The theorem same_sound is proved in Lean. The binary, the Lean compiler and your computer are not`, `trusted` | - | [The trust base](02-trust-base.md). The other lines name the meaning of Sierra and the reader of the class. | That one of them was checked |
| `identity` | compared | `identity.rs class`: the SHA-256 of the file, and the class hash that `hc-oracle` calculates | That this class is on a network, or that the source makes it |
| `abi_gaps`, `no_entry_point`, `not_in_abi` | compared | The names in the ABI and the selectors of the entry points | That the ABI is right about the types |
| `… expects … of the … answers that are not same`, `expected`, `accepted`, `unexpected` | - | `same/expected.rs judge`: the lines of `--expect` that fit an answer. The exit code is then about the others. | That an accepted change is right. The answers do not change. |
| `not used: line …, …. No answer that is not same fits it`, `remove or correct the lines of --expect that fit no answer, because they can hide a later change`, `unused` | - | `same/expected.rs judge`. With `--entry` no line is listed. | Why. The entry point can be the same now, have another answer, or be gone. |
| `false_name` | reported | The name in the debug data, if its hash is not the selector. The report then shows the selector as the name. | That the debug data is wrong elsewhere |
| `The time limit ended this search, so another run can try another number of inputs`, `ended_by` | measured | `rs/hc-oracle/src/differ/mod.rs`: `inputs`, `time` or `difference` | - |
| `measured: no difference on … of … inputs (official runner). Both versions returned on … and panicked on …`, `, most often with:`, `… more do not count: …`, `agreed`, `returned`, `panics`, `This is not evidence of equal behaviour: many inputs can end before the new code`, `. No difference on … inputs, which is no evidence of equal behaviour…`, `. No input ran …`, `search`, `inputs`, `runner`, `seed` | measured | The number of runs that both ended in the same way. `unknown` has the others. | That they are the same |
| `They ran … statements of the old version and … of the new one`, `ran`, `all`, `lines_not_run`, `lines_one_way` | measured | `rs/hc-oracle/src/differ/mod.rs`: the statements with machine code that some input ran, and the branches that none took | That a line which ran was tried with the values that matter |
| `no input returned, so this search says nothing about calls that succeed`, `no input came to …, so this search says nothing about the code there`, `reached` | measured | The runs that came to the place of the obstacle. `reached` is null if there is no such place or no machine code for it. | With a number above zero, that these runs had the right values |
| `chosen`, `fixed` | - | What the search varies, and what stays the same in each input | That nothing else can matter |
| `hc same … …`, ` --inputs … --timeout …`, `run … to try more inputs, and read the code at obstacle. Not decided says nothing about the behaviour` | - | `same/next.rs`: a command that tries more inputs for the entry points that are not decided | That it will find an answer |
| `run …. It can prove versions that only read storage less often or in another order`, `Accept a weaker proof, same apart from reads: storage reads and questions for the execution info can differ. The report names what this proof assumes about them` | - | `same/next.rs`: the proof stopped at a storage read or a question for the execution info | That the weaker proof succeeds |
| `run … to learn whether the data of a panic is all that differs. If the new data are not meant, undo the change`, `run …. It can prove versions where only the data of a panic differ, such as the text of an error`, `Accept a weaker proof, same apart from panic data: both versions panic for the same calls, but the data can differ, for example the text of an error. The search ignores such a difference too` | - | `same/next.rs`: the search met no other kind of difference, or the proof stopped at a panic with other data | That the weaker proof succeeds |
| `the answer is about the file …, and nothing shows that it is your source as it is now. If it should be, run scarb build and compare the class in the target directory of the project` | unknown | `fresh.rs unproved`: the new class is not in an output directory of Scarb | That the class is old |
| `ABI: … changed (… for users of the old one)`, `abi_changes`, `effect`, `equal`, `abi`, `external`, `read abi of …. The ABI describes other names or types than before, so a client that uses them can send or read other values, also where the behaviour is the same. If this is not meant, undo it. If it is, tell the users` | compared | `diff/abi.rs`, the comparison that `hc diff` prints: functions, events and types of both ABIs. The rows of `hc diff` below explain its words | That the code follows the ABI, or that a caller notices the change. It changes no exit code |
| `nothing` | - | An empty list of felts | - |
| `Compare the behaviour of two versions of a contract`, `Do not run entry points that are not proved to look for a difference`, `New version, of the same kind`, `Inputs to try for each entry point that is not proved`, `Programs that run at the same time`, `Time limit for each entry point, once for the proof and once for the search` | - | What the command or an option does | - |
| `read difference of …. The search chose the storage, so check first that the contract can come into this state. If the change is not meant, undo it`, `read difference of …. The input, with the calls before it, shows the change. If it is not meant, undo it. If it is, make a test of it`, `nothing is known about …. Read the code at obstacle and test it, or compare after each small edit` | - | `same/next.rs`: the answers choose this text. It is advice and no result. `rs/hc-cli/src/report.rs` prints it as `next`. | That a test decides what the proof did not |
| `No input ran these lines`, `No input took one of the branches at these lines` | measured | `lines_not_run` and `lines_one_way`, above | That no input can |
| `Line … of … is not used, because no answer fits it: …` | - | As `not used: line …`, in the Markdown file | - |
| `the ABI of the … class names …, but no entry point has this name` | compared | As `not_in_abi` | - |

## `hc diff`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `This is a comparison and not a proof. Equal means: the entry point reaches the same Sierra, apart from numbers. Changed says nothing about the behaviour`, `claim` | compared | `diff/pairs.rs answer`: a walk through both programs at the same time, from the entry point through all functions that it calls. `tools/check_diff_command.py` changes programs at random and checks the answers. | That the walk is right for every program. No theorem is about it. `hc same` has one. |
| `equal`, `Equal:`, `equal files:` | compared | The same operations in the same order, with the same types and constants, and one variable for each variable | Anything about CASM of another compiler version |
| `equal after renaming`, `renamed`, `types` | compared | As `equal`, with other names of types, or with the operations in `diff/pairs.rs RENAMED`, which have the same values and branches | That the gas is the same |
| `equal: both files have the same program, entry points and ABI`, `identical` | compared | The parts of the class files that a network gets, as JSON | That the debug data is the same |
| `changed`, `common`, `differences`, `definitions` | compared | The first difference in each function that the entry point reaches, and the types with another definition | That the behaviour changed, or that there is no other difference in the same function |
| `all changed functions are in …`, `all entry points reach …`, `Most entry points changed. Likely causes (estimated):`, `Likely cause (estimated):`, `causes`, `cause`, `evidence` | estimated | `diff/cause.rs`: the names, versions and sizes in the classes | That it is the cause, or the only one |
| `ABI: equal`, `ABI: unknown, because …`, `abi`, `present`, `changes` | compared | `diff/abi.rs`: functions, events and types of both ABIs. Without an ABI that can be read, the answer is unknown and the exit code is 3. | That the code does what the ABI says |
| `all values are written as before`, `effect`, `affects` | compared | `diff/shape.rs fit`: how `Serde` in the core library writes a type | Anything about a type with a `Serde` of its own |
| `the call has the same form, but tools can treat it as a view or as a transaction` | - | `view` and `external` in the ABI | That the function changes no state |
| `used_by`, `stored` | compared | The ABI, and the names of types in the debug data. `stored` is true or null, and never false. | With null, that the type is not in storage |
| `casm_felts`, `the size of the CASM is unknown`, `sierra_felts`, `size` | compared | The length of both programs. The official compiler 2.22.0 in `hc-oracle` makes the CASM, and `diff/class.rs compiled` gives its reason if it does not. | That a network uses this compiler version |
| `casm_limit` | reported | `gas/prices.rs`: the limit of the newest Starknet version there | That the network uses this version now |
| `versions` | reported | The versions that a class names | That this compiler made the class |
| `identity`, `class_hash`, `file_sha256` | compared | `identity.rs class`: the official library in `hc-oracle` computes the class hash. It is null without this library. | That this class is declared or deployed |
| `source_places` | - | Whether the classes have the places of their source | - |
| `counts` | - | The number of entry points with each answer | - |
| `false_name` | reported | As in `hc same` | - |
| `nothing` | - | A type that writes no value, such as `()` | - |
| `No class was compared` | - | Two directories without a class in common, or `--entry` | - |
| `Rows to print for each list. The JSON has all of them`, `and … more, see --limit and --json`, `New version, of the same kind` | - | What an option or an argument does | - |
| `test the behaviour of the changed entry points: hc same … …`, `hc same … …`, `compare classes with a readable ABI, as scarb build writes them`, `compare two files from the same profile, and with the same inlining-strategy in Scarb.toml`, `use the same enable-gas in Scarb.toml` | - | The next step. The result and the likely cause choose it. | That the changes are intended |
| `no change for callers` | compared | `diff/report.rs effects`: the ABIs differ, but not in the form of a function, event or type | That the behaviour is the same |
| `The debug data names it in storage. Data that the old class wrote may not fit.` | compared | `stored`, above | That a deployed contract has such data |
| `no class has an` | unknown | Neither ABI can be read | - |

## `hc upgrade-check`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `Check that the storage of a new version fits what the deployed one has written.`, `This compares the declared storage of two sources and is not a proof. It does not show that the old source is the deployed class, and it does not test the code of the new version or of a migration.`, `claim` | compared | `rs/hc-oracle/src/layout/mod.rs layouts`: the types and the code that stores them, from the official compiler library. `upgrade/slots.rs compare` puts the variables with the same address together, and `upgrade/fit.rs stored` compares their cells. `tools/check_upgrade_command.py` writes with the old class and reads with the new one. | That the comparison is right for every type. No theorem is about it. |
| `fits` | compared | `upgrade/mod.rs total`: no variable is changed, removed or unknown, and no other finding is open | That the upgrade is right. A value can have another meaning with the same type. |
| `same`, `All variables are the same:` | compared | The same address and the same cells with the same meaning, as far as the types say it | That both versions use the values in the same way |
| `compatible`, `…: the new type has all old numbers` | compared | Each old value reads as the same value, `upgrade/fit.rs` | That the new version writes values that the old one can read. The way back can be closed. |
| `changed`, `…: the new type does not have all numbers of the old one`, `the new type does not have all numbers of the old one`, `…: the new type does not have all old keys`, `it was an enum, and the number has not all of it`, `the new type cannot be zero, and an old value can`, `… is new, and its type cannot be read from an empty cell. So old values fail` | compared | For some value of the old type, the new version reads something else or fails | That a contract on the network has such a value |
| `the code that packs it is not the same`, `the packed type is not the same`, `… have one address. The command cannot tell whose value it is`, `…: this was …, and is … now` | unknown | The types do not decide it. Exit code 3 | That the new version is wrong |
| `variables`, `variable`, `address`, `type`, `full_type`, `path`, `place`, `moved`, `possible_new_names`, `reasons`, `counts`, `contracts`, `profile` | compared | What the compiler says about each variable, and the reason for each answer. `possible_new_names` are new variables with a type that fits. | That a possible new name is the new name |
| `abi`, `added`, `. … has the same form, and another selector` | compared | The entry points of both classes, and the comparison of `hc diff` | That a function with the same form does the same |
| `upgrade`, `open`, `no entry point of the new version can replace the class, so this upgrade is the last one`, `it replaces the class, and no check of the caller is known for it` | estimated | The analysis of `hc facts`, `facts/mod.rs effects`. `open` is true if a replacement has no known check of the caller. | That a listed check is enough |
| `equal`, `The two classes are equal.`, `the two classes are equal, so both versions use it in the same way`, `identity` | compared | The class hashes. `identity.rs class` | That one of them is the deployed class |
| `the compiler refuses the … source: …`, `. The types of the storage have no error, so only the variables were compared` | unknown | The official compiler has an error for this source. Exit code 3. The second text is there if all errors are in bodies of functions or in a `use` of one item, `rs/hc-oracle/src/layout/errors.rs harmless`. | That the classes fit |
| `accepted`, `accepted …:`, `accepted: …`, `expected`, `note: no finding needs line … of …`, `unused_lines`, `findings` | - | A line in the file of `--accept` names the finding and its result, `upgrade/expected.rs accept`. The finding stays in the report. | That the reason in the file is true |
| `correct the new version, or write a migration. Then accept each reviewed finding with a reason in the file of --accept`, `read the source at each unknown line. Then accept each reviewed finding with a reason in the file of --accept` | - | The result chooses this text. It is advice and no result. | That a migration is possible |
| `the old version writes at the address of … without a variable, so it does not read as 0`, `the old version …. Did it write where … is now?`, `writes at an address that it computes`, `runs code that this command does not know` | unknown | `upgrade/interface.rs earlier`: a write of the old class can be at the address of a new or longer variable, also if its code did not change. Exit code 3 | That it did write there |
| `the old version has no contract at all, so there is nothing to compare` | unknown | `upgrade/mod.rs alone` | - |
| `trusted_plugins`, `note: … did not run. The answer rests on your word that it adds no storage` | - | `--trust-plugin` names a build plugin that the project has. It is off by default. | That the plugin adds no storage. Only the user says so. |
| `cairo`, `asked_cairo`, `note: the … source asks for Cairo …, and the command read it with Cairo …` | reported | The `cairo-version` in a manifest, as Scarb gives it | That the other compiler has the same layout for every type |
| `the same for:` | unknown | Contracts with the same findings and without an answer about their storage | - |
| `change both sources so that Cairo 2.22.0 compiles them without foreign build plugins, and leave the storage as it is. Choose other contracts with --only or --package` | - | The next step if a source has no answer. It is advice and no result. | That the changed source is still the deployed one |
| `New contracts, with nothing to compare:` | - | Only the new version has the contract | - |

## `hc facts` and `hc panics`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `never` | proved | `HairyCairoChecker.Effects.never_asks`, for the function of the entry point. `hc-check` gets the Sierra that `hc` decoded, and `facts/proof.rs absent` stops the command if the report has an effect that the checker proves absent. The premise is `Effects.Named`: a system call announces itself with its own selector. | Anything about CASM, about what a called contract does, or about effects that are in the report. With `never in its own code`, the entry point also runs the code of another class. |
| `never`, `checker_problem` | estimated | The same if the word after it is `estimated`, without an answer of `hc-check`, from `facts/step.rs`. `checker_problem` has the reason. | That it is proved |
| `Estimated: read from Sierra without a proof.`, `Estimated: read from Sierra without a proof. …`, `The lists have everything that the code of this class can do on any path, and more: a row does not say that an input leads there. That an effect is not listed rests on one rule: only an operation that takes the system pointer can make a system call, and the report has each such operation on every path.`, `claim` | estimated | `facts/flow.rs`: a walk through all functions that the entry point reaches, with sets of values, until nothing changes. `tools/check_facts_command.py` plants effects and compares the report with what the official runner does. | That a row can happen. That the walk is right for every program: no theorem is about it, apart from the kinds under `never`. |
| `place`, `places`, `address`, `keys`, `cells`, `values`, `to`, `event`, `data` | estimated | `facts/value.rs` and `facts/place.rs`: the constants and the parts of the input that a value is made of | That other values are impossible where the text has `<…>` |
| `variable`, `false_name` | compared | `words.rs`: a word from the ABI, the debug data, the source or a list of common names whose hash is the address or the selector | That the source on this computer is the source of the class |
| `conditions`, `caller`, `own_write` | estimated | `facts/step.rs`: comparisons that have the same result on every path to the row. `own_write` is true if this call can write what the check reads. | That the check is enough, or that a row without a condition has none. The command can miss one. |
| `after_call` | estimated | Some path to the row calls another contract or class first, `facts/flow.rs Past` | That the other contract calls back, or that this does harm |
| `<unknown>`, `computed_address`, `effect`, `own_code_only` | unknown | An address or a value that depends on data, the code of another class, or an operation that `facts/step.rs` does not know. Exit code 3, apart from values | That nothing happens there |
| `uses`, `questions`, `computations`, `reads_gas`, `proof_facts` | estimated | Fields of the execution info that the code takes out, block hashes and class hashes, system calls that only compute, and the gas counter | That a result depends on them |
| `panics`, `known`, `failed_call`, `into_u96_guarantee`, `unsafe_panic` | estimated | The data of each panic that the entry point can return, `facts/rows.rs`. `known` is false if the text depends on data. The last two are names of operations. | That an input leads there, or that a called contract does not fail with another text |
| `panics_known` | unknown | False if the result of the entry point has another form than the compiler gives it. Exit code 3 of `hc panics` | That it cannot fail |
| `view` | reported | The ABI calls the entry point a view. The report has a note if it writes. | That it changes nothing |
| `identity`, `versions`, `source_places` | - | As in `hc diff` | - |
| `read the source at each line with 'computed address' or 'unknown'`, `read the source of the entry points that have 'unknown'` | - | The next step if the result is `unknown` | That the rest is fine |

## `hc run`

The result, the steps and the gas are measured: they come from one run in the official Cairo VM, for exactly these arguments.

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `This was the certified code in …. A run shows one case and proves nothing`, `certified` | compared | `run.rs kept`: `report.json` in the directory says `certified`, and the Sierra and the CASM have the digests of that report | That nobody changed the report and the files together. Run `hc certify` again if you do not trust the directory. |
| `Nothing checked the code: hc certify does that` | - | `certify/mod.rs compile_only`: `hc` compiled the source, and `hc-check` did not run | That the code is wrong |
| `Compile without a gas counter. This is another program, and more checks can accept it`, `A directory from hc certify -o, a .cairo file or a Scarb project` | - | What an option or an argument does | - |

## `hc optimize` and `hc verify`

| Text | Basis | What is behind it | What it does not say |
| --- | --- | --- | --- |
| `in the meaning of Sierra, … entry point… with the same results and requests and never more gas, until …`, `never_dearer`, `gas` | proved | `HairyCairoChecker.Improve.improves_sound`, on the first and the last program. `engine/certificate.rs verify` runs `hc-check optimization` with the charges of both. The field has the object of the checker, with the entry points and the theorem. [Chapter 25](25-improvement.md) has the claim and its premises. | Anything about CASM, or about a call after the old program ran out of gas. That it saves something. An entry point outside the list. |
| `nothing says that the new program never costs more (--allow-dearer)` | - | `--allow-dearer` skips the comparison, and `never_dearer` is `null` | That it costs more |
| `the gas of these was not compared: …`, `not_compared`, `…: not compared: … uses a builtin before it withdraws gas` | unknown | `engine/front.rs entries`, for Cairo source. For Sierra the field is `null`, because the caller lists the entry points. | That they cost the same |
| `… -> … gas: each charge times an estimate of how often it runs. This ranks versions and predicts no call`, `estimated_gas`, `…: … gas by the estimate, … words`, `… cheaper by the estimate` | estimated | `engine/price.rs contract`: the charges of the official compiler, times a guess from the shape of the code | What a call costs. A version with a lower number can cost more in your calls, if `never_dearer` is `null`. |
| `words`, `output_words`, `… -> … words of CASM` | compared | `engine/price.rs contract`: the CASM of the official compiler for both programs. Off-chain, the length of the new CASM | - |
| `… settings, … different programs` | compared | `engine/front.rs`: the versions of the front end by their SHA-256 | That they behave differently |
| `the CASM of the original program follows its Sierra, under the assumptions of the checker` | proved | `HairyCairoChecker.V1.check_range_open` through `hc-check sierra-casm-complete`. `certify/claims.rs COMPLETE` has the claim in words. | Anything about the new program. That a run exists or ends. `hc certify` lists the assumptions. |
| `whether the CASM of the original program follows its Sierra: some statements have no proof`, `lowering`, `base`, `o1` | unknown | `lowering` has the scope of the certificate for each program that was compiled from Sierra. `base` is the original, and `o1` the Sierra that a rule wrote. With `partial`, `hc-check` accepted the other statements. `--require-complete` refuses this. | That one of them is wrong |
| `…: accepted: sierra-casm v1 (partial),`, `accepted: …,`, `accepted: optimization, … steps…`, `never costs more in value-level Sierra up to where the old program runs out of gas (` | - | The answers that `hc optimize` and `hc verify` expect from `hc-check`, word by word. Any other answer is a refusal or an error. They are not printed. | - |
| `whether the CASM of --ir belongs to this Sierra: nothing checks it`, `Start from this structured CASM for the given Sierra. The report then says nothing about the lowering` | unknown | `lowering.base` is `given` | - |
| `whether the new CASM does the same: a checker accepted each change, and no theorem covers a whole change` | unknown | `HairyCairoChecker.Optimization.core`: a few checkers have a theorem about their core, and none about the whole step. [The reference](../reference/optimizer.md) has the trusted parts of each rule. | That a change is wrong |
| `… (checked by …)`, `steps`, `checker` | - | `hc-check optimization` ran the named checker in this run. The report has its row, with `theorem` and `core`. | That the change is proved, or that it saves steps |
| `… Sierra-to-CASM proof scopes: …` | - | The receipt of `hc-check`, on standard error: how many statements each proof covers | That an `external_*` scope is proved. It is an assumption. |
| `… is the original class with this program: the program, the entry points, the ABI and the versions are equal`, `equal`, `path` | compared | `engine/deploy.rs declares`: the file of `--class` with the original class and the verified program. A difference is an error. | That the network accepts the class. That the file in your deployment is this one. |
| `no class file was compared. Give the one that you will declare with --class`, `not compared` | unknown | `--class` was not given | - |
| `unchanged`, `rewrites`, `removed_jumps` | - | No rule found a change that the checker accepted and the estimate or the samples preferred | That the program cannot get cheaper |
| `hc verify: … passes, …` | - | Every check of this table ran again, against the source of `--against`, and the bundle has the same files | More than the lines below it |
| `structured` | - | Whether the off-chain rules could read the CASM. If not, no rule was tried. | - |
| `sierra_sha256`, `sha256` | compared | The digests of the Sierra and of the files in the bundle | That the bundle is from a certain compiler or person |
| `none` | - | No rule changed the program | - |
| `…: refused the call at row …: …`, `…: refused …: …` | - | Standard error: `hc-check` refused a version, and the search went on without it | That the version is wrong |
| `Make a contract or an off-chain program cheaper, and check each change.` | - | What the command tries. The lines above say what it reached. | That the result is cheaper in every call |
| `Check the output of hc optimize again, against a source that you choose.`, `The original, which you trust`, `Also compare the class file that you will declare with the verified program. Everything else in it must be as in the original class` | - | Options of `hc verify` | - |
| `Compile without a gas counter. This is another program, and more checks can accept it`, `Requires complete lowering evidence`, `Enable checked stack and branch compaction`, `Enable a second checked lowering with a six-cell u128 product verifier`, `Check the short product verifier`, `Refuse a partial Sierra-to-CASM certificate`, `Refuse a program whose proof uses an assumption named external_*`, `Fail with exit code 1 if no change was accepted`, `Use only these rules, or none`, `Compare requires native Sierra to agree with the selected Cairo version after renumbering declarations` | - | Options. Without the check that one asks for, the command stops with an error. | - |
| `skip the comparison of gas and keep all accepted rewrites. By default a site is refused if it can cost more gas on some path` | - | `--allow-dearer`. The default is the first row. | - |
| `Leave out a refund site that saves less gas than this for each new statement, by an estimate, unless the others need it. If it only helps calls that panic, it has to save fifty times that` | estimated | `--refund-yield`, `engine/refund.rs` | How much a site saves |
| `measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because the gas here is an estimate`, `run your own inputs with both programs, because no check compares the steps`, `Check it with hc verify and your own source. docs/reference/optimizer.md says what each check covers`, `compare the source with the one that was optimized`, `give hc verify the options of hc optimize: …`, `add --allow-dearer, which skips the comparison of gas`, `add --entry-costs FILE, or --allow-dearer to skip the comparison` | - | Advice. The result or the error chooses the text. | - |
| `… has Sierra … from Cairo …. The network compiles a class before Sierra ….… with other settings than the ones that are checked here`, `--report cannot be a file in the bundle …`, `the comparison of gas needs --entry-costs with the price of each entry point`, `has no checker of its own, so it cannot be used with --allow-dearer`, `unknown rule …, expected none or some of …`, `none excludes other rules`, `nothing new`, `their order differs`, `… … differs`, `o2-casm/v0 cannot represent`, `verify` | - | Parts of error messages, and the name of the command in them | - |
| `sierra-casm-complete`, `u128_mul_guarantee_verify`, `u128_guarantee_mul`, `u128_safe_divmod`, `u256_safe_divmod`, `limit` | - | The names of a mode of `hc-check`, of operations, and of a field that `hc-hs` writes for a loop. They are not printed. | - |

## Fields without a claim

These fields name things, or stand around the fields of the tables. `basis` has a word or a sentence from the tables, and
`result` an answer that [the conventions](../reference/conventions.md) explain.

`basis`, `branches`, `cairo`, `calls`, `candidate`, `candidates`, `check`, `checks`, `class`, `classes`, `compiler`,
`contract`, `edit`, `entries`, `entry`, `entry_points`, `error`, `exit_code`, `felts`, `file`, `format`, `function`,
`functions`, `interfaces`, `item`, `kind`, `kinds`, `label`, `last`, `left_out`, `line`, `line_statement`, `lines`,
`name`, `new`, `next`, `number`, `numbers`, `old`, `only_new`, `only_old`, `operands`, `operation`, `operations`,
`package`, `parts`, `patch`, `patch_directory`, `patch_file`, `profiles`, `program`, `programs`, `reason`, `reports`,
`result`, `rule`, `selector`, `sierra`, `statement`, `statements`, `status`, `steady_names`, `suggestions`, `test`,
`tests`, `text`, `title`, `together`, `warnings`, `what`, `why`.

The next ones are in no report of the command that writes them. `hc op` sends them to the official runner,
`hc gas --run` saves them next to the traces, and `hc rule` and `hc optimize` write them into programs and into the
files for the checker. `hc same` keeps the answers of the runner in `facts`:

`args`, `bytecode`, `call`, `callee`, `cuts`, `debug_name`, `declared_type_info`, `drops`, `droppable`,
`duplicatable`, `entry_point`, `facts`, `field`, `files`, `first`, `fixed`, `funcs`, `generic_args`, `generic_id`,
`group`, `helper`, `high`, `hints`, `honest`, `id`, `inline_below`, `jump`, `libfunc_declarations`, `libfunc_id`, `long_id`,
`loops`, `low`, `order`, `outputs`, `param_types`, `params`, `passes`, `pc_map`, `pivot`, `preset`, `producer`,
`refunds`, `removed_stores`, `report`, `results`, `ret_types`, `rows`, `second`, `signature`, `sites`, `storable`,
`target`, `threaded`, `track`, `ty`, `type_declarations`, `version`, `witness`, `zero_sized`.

## Exit codes

2 is an error for each of them. `-` stands where the command does not use the code. `--allow-unknown` turns 3 into 0.

| Command | 0 | 1 | 3 |
| --- | --- | --- | --- |
| `hc gas` | Every call that a test made has its gas by line | A test does not pass | A call or a test without gas, or no call at all |
| `hc gas diff` | No call grew by more than its `--max-increase` | A call did, or a test does not pass in the new version | A call or a test without gas |
| `hc advise` | Every call was looked at, with or without a suggestion | A test does not pass | A call, test or file could not be read |
| `hc bound` | Every entry point has a limit, and none is above `--max`. It does not need the proof. | A limit is above `--max` | A parameter has no value, or the class has an operation that is not known |
| `hc op` | No check failed. A check that did not run says `unknown`, and an open goal does not count. | A check failed, or Lean refuses a proof by hand | - |
| `hc rule` | For each rule a use ran, and no run speaks against it | A run has another result or more gas, or Lean refuses a proof by hand | No use of a rule ran |
| `hc diff` | Every entry point and the ABI are equal, or only names changed | An entry point or the ABI changed | An ABI cannot be read, and there is no other change |
| `hc upgrade-check` | Every old value is read as before, as far as the types say it, and no other finding is open | A variable is changed or removed, an entry point is gone, or no later upgrade is possible | The types do not decide it, or a source has no answer from the compiler |
| `hc facts` | Every address and every operation is known. It is no judgement about the effects. | - | An address is computed, the code of another class runs, or an operation is not known |
| `hc panics` | The panics of every entry point are listed | - | The result of an entry point has another form than the compiler gives it |
| `hc optimize` | A bundle was written, with or without a change | `hc-check` refuses the CASM of the original, or `--require-rewrite`, `--require-complete` or `--reject-external` is not met | Our front end does not support the source, or the class is from before Sierra 1.5 |
| `hc verify` | Every check passed again, and the bundle has the same files | A check refuses the bundle, or `--class` or an option such as `--require-rewrite` is not met | As above |
| `hc same` | Every entry point is the same, by proof, or `--expect` accepts its answer | A difference was measured that `--expect` does not accept | Another answer that `--expect` does not accept |
| `hc run` | The function returned | It panicked, or the VM stopped it | Our front end does not support the source |
