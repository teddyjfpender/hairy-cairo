# 29. Programs that do the same

`hc-check sierra-same OLD NEW I:J...` compares function `I` of one Sierra program with function `J`
of another, for example after a refactoring, a Cairo upgrade or a new compiler pass. The two
programs may come from separate compilations. The answer for each pair is one of two:

- `same`, with the evidence `proved`: the Lean theorem `HairyCairoChecker.Same.same_sound` covers it;
- `not decided`, with the statement of each program where the search stopped and the reason. This
  does not mean that the behaviour changed.

The exit code is 0 if all pairs are the same, 2 if one is not decided and 3 on an error. The JSON has the format
`hc-check/same/v1`. With the word `explain` after the pairs, it also has what both programs hold at the
obstacle. This command works on Sierra files. `hc same` compares contract classes (29.5).

## 29.1 The claim

[`Alike`](../../spec/HairyCairoSpec/Improve/Alike.lean) says that whatever one function can show, the
other can show too, in both directions: the same system calls with the same data, the same replies in
the same order, the same ending (return or panic) and the same data. It holds for all arguments,
all hosts, all prices and budgets, for the runs of the reference prover and for every run that a
verifier accepts. The reference prover gets stuck in both functions or in neither.

**The exception.** Gas is not compared. A withdrawal of gas may succeed or fail whatever the wallet
holds, so no price occurs in the claim or in the input of the checker. If one run fails a withdrawal,
some run of the other function fails the matching withdrawal. In a real call one program may run
out of gas and the other not. `Alike.agree` reads the claim for two such calls: if both end, neither
runs out of gas, and the replies of the host do not depend on gas, then they show the same.

**Other contracts.** The replies of a contract that is called are a part of the run, and the claim is about runs with equal
replies. It does not say that the replies stay equal when the class of a live contract is replaced. A called contract
can call the replaced one back, and its reply then depends on another entry point of the new class. So a statement about
what a user sees needs `same` for each entry point that can be called back during the call. `hc same` lists the entry points
that are the same, reach an operation that runs code of another contract, and stand next to one that is not the same.

The amounts of gas that a program hands to a contract it calls, gets back and leaves are not compared
either. [Chapter 25](25-improvement.md) is about gas.

## 29.2 What the claim is about

As in chapter 25 the subject is Sierra on values. The claim does not reach CASM.
What a reader has to trust besides Lean:

- [`Improve/Values.lean`](../../spec/HairyCairoSpec/Improve/Values.lean) and
  [`Improve/Operations.lean`](../../spec/HairyCairoSpec/Improve/Operations.lean), the meaning of
  Sierra on values;
- [`Same/Functions.lean`](../../spec/HairyCairoSpec/Same/Functions.lean), the functions that the checker
  computes: arithmetic, comparisons, conversions between integer types, structs, enums and arrays;
- [`Same/Meaning.lean`](../../checker/HairyCairoChecker/Same/Meaning.lean), which says what each
  libfunc does. Both programs live in one `World`, which gives a meaning to every libfunc that these
  files leave open. The theorem holds in all worlds. `Same/Meaning.functions` lists those that are
  assumed to have a result for all operands of their types that depends on the operands alone;
- the premise `World.Shaped`: a system call can read every reply that is not garbled, and binds as many
  results as its declaration says;
- the reader of the Sierra file.

`tools/check_same.py` compares the number of operands, cursors and results that `Same/Meaning.lean` gives each
libfunc with the signatures of the pinned compiler, on all programs of the corpus.
`tools/check_same_values.py` tests what the checker computes: for each kind of function it runs small
programs on the official runner, at the borders of the types, and the checker has to prove the result of
the run and must not prove another one.

A function that can read the gas that is left, for example with `get_unspent_gas`, is not decided.
Neither is one that uses a coupon or a cheatcode.

Arguments are values, and the claim does not compare the declared types of the parameters. For entry
points of a contract these are fixed, apart from the builtins.

Types count by their contents: a renamed struct is the same type, and two structs with the same
members in the same order are too. Sierra has no operation that depends on the name.

## 29.3 How it is checked

[`Same/Renumber.lean`](../../checker/HairyCairoChecker/Same/Renumber.lean) spells every type and libfunc
out, so that no number is left in it, and gives equal ones a common number. `merge_sound` proves
that both programs keep their meaning. Statements, variables and functions need no common numbers,
because the graph pairs any with any. Only the function in question is an entry point. Unused
functions play no part.

The search ([`Same/Build.lean`](../../checker/HairyCairoChecker/Same/Build.lean),
[`Same/Join.lean`](../../checker/HairyCairoChecker/Same/Join.lean) and
[`Same/Twin.lean`](../../checker/HairyCairoChecker/Same/Twin.lean)) is not trusted. It proposes a graph,
and `accepts` in [`Same/Graph.lean`](../../spec/HairyCairoSpec/Same/Graph.lean) checks it. `same_sound` rests on
the proof in [`Same/GraphSound.lean`](../../spec/HairyCairoSpec/Same/GraphSound.lean).

A node of the graph pairs a statement of one program with a statement of the other. It gives every
variable an expression over names for unknown values, which both programs share, and it lists what the
branches that were taken say about these expressions. Three kinds of steps lead on:

- One program moves alone. It may run any function of known values, also one that can fail or branch, jump,
  enter or leave a function, and take a refund of gas. For a branch the graph has a node for each
  outcome, or only one if the outcome is known. Each program may only make a limited number
  of such moves before both move, so neither can run for ever while the other waits.
- Both make the same operation with equal operands: a system call, a withdrawal of gas, a squash of a
  dictionary, or an operation whose result a prover can choose, such as `u128_guarantee_mul`.
- Both call functions that the graph pairs. The pair has a list of ways to return, each with the results
  of both functions and with what is known then. This works for recursive functions too. A loop is such a function,
  and it can get its variables in another order, because the compiler takes them in the order of their use.

Because pure operations happen alone, their order does not matter. Neither does the order of checks that
fail in the same way. Two expressions are equal if they have the same form after these laws, which
[`Same/Expressions.lean`](../../spec/HairyCairoSpec/Same/Expressions.lean) proves:

- operations on constants are computed. This covers storage addresses that one of the two compilations
  computed;
- sums and products do not depend on the order of the operands. Adding 0 and multiplying by 1 change nothing;
- `x - y` is zero if `x = y`, `x < 1` if `x = 0`, and nothing is below 0;
- a check for the last number of a type is the check that adding 1 overflows;
- after a comparison, the result of a checked addition, subtraction or conversion is the plain one;
- a struct, an enum value or an array that is built and taken apart gives its parts, and the other
  way round.

`enum_match`, `enum_match_v2` and `enum_snapshot_match` have one meaning. The kernel tests in
[`Same/Controls.lean`](../../spec/HairyCairoSpec/Same/Controls.lean) accept each rule once and refuse a wrong
use next to it: other operands, the other branch, a bound that is off by one, two different failures in
another order, a system call moved before a check, and forged facts, results and ranks in the graph.

Two functions with the same code, down to the functions that they call, need no search.
`Same/Twin.lean` pairs each statement with itself, with one way to return for each call. The check is the
same. So every entry point of a class is the same as itself, and so is one that an edit did not reach,
unless it uses something that is never decided, such as a read of the gas that is left (29.2).

For a function that calls itself the search has to guess in which ways it returns. It first guesses that
both versions return the same and that nothing more is known. If this is not enough for an entry point, it
searches once more and collects the ways, with the enum variants and constants in the results. A caller that
takes a result apart and builds it again needs this, and compiler versions differ there.

For all other functions, the search gives up on an entry point after 300,000 nodes and names the place that it
reached.

## 29.4 What is not decided

These harmless changes are not proved today:

- another order of system calls, storage accesses or events. The claim itself says that the order is the
  same, so this is a limit of the claim, too. A check that moves over a storage read is an example, because
  a run that fails then shows another list of system calls. A weaker claim leaves the reads out (29.7);
- a loop in another form, such as `while` for `for`, or a loop that one compilation unrolled. The number of
  withdrawals of gas differs, and with little gas one program can stop where the other goes on. A weaker
  claim leaves such calls out (29.10), but it does not pair loops of another form;
- another order of operations whose result a prover can choose, such as two multiplications of `u128`;
- another set or order of builtins in the signature of the function. The parameters are compared by
  position, so both functions need the same number of them;
- arithmetic identities other than those above, such as another way to bracket a product;
- a conversion, `bounded_int_constrain` or an overflowing operation of a signed type, a square root or `array_get`, where one program does it
  and the other has the result as a constant. The checker does not compute these. It compares their operands;
- some pairs of functions where the search does not find how the results belong together.

## 29.5 Contract classes: `hc same`

`hc same OLD NEW` compares all entry points of two contract classes. The [guide](../same.md) describes
its use. It adds three things to `hc-check sierra-same`.

**Valid classes.** The theorem is about the two programs as they were read. It does not say that they are well typed, and for a program that is not,
the names of its operations mean nothing. So `hc same` first lets the official compiler (`hc-oracle class-casm`) translate each class, and ends with
exit code 2 if it refuses one, or if two entry points of one kind have the same selector.

**Little gas.** The theorem has an exception for runs that end because of the gas. It gives no exception to a program that asks whether
gas is left and then goes on, so for such a program the claim is about equal answers of `withdraw_gas`. Two versions with other costs can get other answers
at the same gas. `same/low_gas.rs` follows the failure branch of each `withdraw_gas`, and the report names the entry points where a way from there does not end in
a panic.

**Pairing.** The official library decodes both classes. Entry points belong together if kind and selector
are equal. An entry point of one class only gets the answer `no counterpart`. A name is shown only if its hash is the
selector, and `false_name` has a name of the class file that fails this test. `same` is printed only for
an answer of `hc-check` with the evidence `proved` for exactly the two functions that were asked for. If
the checker fails, answers for other functions or has another format, the command stops with exit code 2.
A checker that crashes or runs out of time leaves the entry point undecided.

**A search for a difference.** For each entry point without a proof, `hc-oracle class-differ` runs both
classes on the official runner (`cairo-lang-runner` 2.22.0) with the same inputs. Storage, answers of the network to
calls, deployments, class replacements and questions about blocks and classes, and all fields of the execution info but
the selector are part of the input. The official hint processor executes all other system calls. The seed fixes
the inputs. The time limit can cut the list short. The inputs come from these places:

- the types in the ABI of both versions, and the borders of these types. The ABI is only a hint, because nothing proves
  it, so some inputs are plain felts of any number. If no input came to the obstacle of the proof, half of the inputs are;
- the constants that the two entry points can reach. Those that only one of them has are tried for each argument, for
  the caller, the other fields and the storage;
- earlier inputs that ran new statements or came to the obstacle;
- for about half of the inputs, a state that the old class made. Its constructor and up to 12 calls of its entry points run
  one after the other on the official runner, with inputs from the same places. Entry points that write come first, and
  among them those that share a constant with the one in question. This gives states that the search could not
  choose, such as a hash in one slot of a value in another one;
- values that a failed test for equality asks for. A test compares a difference with zero, and a hint that only reads
  records it. For the last tests of a run that fails, the search runs the same version again with one place of the input
  larger by one and by two. If the difference is a polynomial of degree one or two in this place, these three numbers fix it,
  and its roots are the next values ([`differ/solve.rs`](../../rs/hc-oracle/src/differ/solve.rs)). A root is only a proposal:
  the input runs like any other. The number of solved tests is limited, and a hash or two unknown values are out of reach.

The answer has the counts that a reader needs to judge a search without a difference: how many inputs agreed, on how many
both versions returned, the most frequent panics, how many inputs came to the statement of each version where the proof
stopped, and which of the reachable statements ran. A statement without machine code, such as `branch_align`, leaves no
trace, so it is in no count, and an obstacle at such a statement has no number. A line of the source is in
`lines_not_run` if it has reachable statements and none of them ran, and in `lines_one_way` if it has an operation that ran
and has a branch that no input took. The second list leaves out the failures of the gas counter, of storage, of events, of
messages and of the execution info, which never fail in a search. It can lack a line, because two branches can lead to the
same statement. The lists `chosen` and `fixed` say what the inputs could vary. **A search in which no input came to the
obstacle says nothing about the change**, and the report has a warning then, as it has if no input returned.

**The answer `different`** needs an input on which both runs end and show something else: the returned data
or the panic data, the changed storage, the events, messages, calls and other changes of state in their order, or the
storage at the time of a call or a deployment. A class replacement runs no code of another contract. So it counts at its place among
these effects, but the storage at that moment does not. A panic undoes everything but its data. The input is made simpler and then run
once more, with all answers fixed, before it is reported. These runs show nothing:

- a run that runs out of gas, takes more than 1,000,000 steps or stops the machine;
- two runs of which one panics because a stored value that the search chose does not fit its type, if this version is the first
  to look at the value. The search changes the value into one that fits and runs both versions again. A value that the old
  version read and accepted stays, so a new version with a narrower type is still `different`.

`different` is a measurement, not a theorem. The report says whether the old class made the state by the calls that it lists, or
the search chose it. Nothing shows that the contract can come into a chosen state. The search goes on for a while after such a
difference, and prefers one in a state that the class made, and one where both versions return. In a made state,
the callers, times and answers of other contracts are still a choice of the search. What counts as a difference here is less than the claim of 29.1 fixes: two storage
writes in another order do not count, but there is no proof for them either. So the answers `same` and
`different` exclude each other, up to gas, and `tools/check_same_command.py` tests both.

## 29.6 Measurements

Except where another version is named, the samples use Cairo 2.22.0 classes. The numbers say how often the
command gives an answer, and are no part of the claim. **They are not a forecast for other contracts:** the
rules of the checker and the search were developed with the edits below and with many of the class pairs, so
both are likely to do better here than on new code.

**Edits of two contracts, with an earlier state of the search.** 23 harmless edits, such as a new helper, an
inlined function or a match for an assertion, change 29 entry points: 21 are proved, 8 are not decided and none
is called different. 11 edits change the behaviour of 22 entry points: none is proved. With up to 2000 inputs and
30 seconds for each, the search shows a difference for 12 of them and for 8 of the 11 edits. It misses edits
behind checks that such inputs seldom pass, and a busy computer tries fewer inputs in the same time.

**Two compiler versions.** The 8 presets of OpenZeppelin Contracts for Cairo 4.0, compiled by Cairo 2.18.0 and by
2.22.0 from sources that differ only in version comments and manifests: of 114 entry points 110 are proved and 4
are not decided. Before the second search of 29.3 was added, it was 87 and 27. That search was developed with this
sample.

**Debug against release builds.** Classes of public projects, each compiled with the `dev` and the `release`
profile of Scarb:

- 25 pairs, with an earlier state of this checker: of 491 entry points whose code differs, 372 are proved. This
  sample was used in development.
- 6 pairs with the whole command, 2 of them from the first sample: of 128 entry points 118 are proved and 10 are
  not decided. This count includes entry points whose code is equal in both builds, so it is not comparable
  with the first one. The search found no difference in the 10. As a test of the proofs it also ran the 118 proved
  entry points: they agreed on all 17,570 inputs that both runs ended on.

## 29.7 The same apart from reads

Most savings of gas come from fewer storage reads, and the claim of 29.1 cannot hold for them: a version that
reads a slot once makes other system calls than one that reads it twice. With the word `steady-reads` after the
pairs `hc-check sierra-same` proves a weaker claim, and its answer has another name, `same apart from reads`.

**The premise.** `storage_read_syscall` is a function of the system pointer, the address domain and the address.
`get_execution_info_syscall` and its versions 2 and 3 are functions without operands. They succeed, and return the
gas and the system pointer as they were. All other system calls return a new system pointer that can depend on their
data and their answer. In words: a read succeeds and changes nothing, two reads of one address without another system call between
them give the same, and the execution info is the same during the whole call. This is a premise about the
network and not a theorem. The report repeats it in the field `premise`. One part of it is checked: on the network a read
succeeds in address domain 0 only. [`Same/Domain.lean`](../../checker/HairyCairoChecker/Same/Domain.lean) walks over the code that
both functions can reach, and the answer is `not decided` if a read has an address domain that is not known to be the constant 0.

**The claim.** `same_sound` is the same theorem, for the declarations with `Reads.steady` in
[`Same/Meaning.lean`](../../checker/HairyCairoChecker/Same/Meaning.lean). So the claim is that of 29.1 without
these four system calls: the storage writes, events, contract calls and all other system calls are the same in the same order
with the same data, and so are the ending and the returned data. The meaning of a read stays open, so the proof holds
for all contents of the storage, also for a contract that is called and calls back, because a call
returns a new system pointer.

**What it leaves out.** One version may read places that the other does not read, and may read in another order. The
proof does not tell how many reads there are. On the network a read fails if the gas is over.
Runs with such a read are left out, like all runs that end because of the gas.

A read cannot move over a storage write or another call, even if the addresses differ, because the proof knows nothing about
what a call changes. The kernel tests in `Same/Controls.lean` refuse this, and also a read of another address and
a read with another system pointer.

## 29.8 The same apart from panic data

A new text of an error ends the proof of 29.1 for its function, although nothing else may have changed. With the word
`any-panic-data` after the pairs `hc-check sierra-same` proves a weaker claim with the name `same apart from panic data`.

**The claim.** `same_sound` speaks about a reader of the results, `decode`. The claim of 29.1 holds for every reader. This one holds for every
reader who is `Quiet` ([`Same/GraphSound.lean`](../../spec/HairyCairoSpec/Same/GraphSound.lean)): he cannot tell two lists of results apart
whose last members both have variant 1 and differ only in what is in it. So the system calls, their data and answers, the
fact that a call panics, and the data of a call that returns are the same as in 29.1. It has no premise that 29.1 does not have.

**When variant 1 is a panic.** The checker asks that the last result of both functions has the form of a panic result: an enum whose second
variant is a struct with an empty struct and an `Array<felt252>`. Starknet asks this of every entry point. A function
that returns another enum, for example a `Result`, is not decided if its errors differ.

**What it leaves out.** Which data a panic has. A contract that calls this one can read them, and `Quiet` says nothing about it.

**The check.** The graph and its nodes are those of 29.3. Only the last comparison is weaker (`Deal.same` in
[`Same/Graph.lean`](../../spec/HairyCairoSpec/Same/Graph.lean)). The kernel tests in `Same/Controls.lean` accept two panics with other data,
and refuse other data of a call that returns, and a panic in place of a return. `tools/check_same.py` does the same with compiled programs,
and `tools/check_same_command.py` with contracts. The two weaker claims can be asked for together.

## 29.9 System calls that a function never makes

`hc-check sierra-effects PROGRAM POSITION...` gives for each function the names of the system calls that it can
make. The proof is about all others. [`hc facts`](../facts.md) uses it for the entry points of a class.

**The claim.** [`Effects.never_asks`](../../checker/HairyCairoChecker/Effects.lean): if the checker accepts a list of
names for a function, no run of the function makes a request with the selector of a name outside of the list, if no name in the
list has the same selector. This holds for all
arguments, all hosts, all prices and budgets, for honest and dishonest provers, and also for a run that has not ended. The
meaning of Sierra is that of 29.2, where a read is a system call like all others. `asks_sound` is the same in
the other direction: each request comes from a listed name.

**The premises.** There are two:

- `Named`: a system call announces itself to the host with its own selector. The compiled code
  writes this selector as a constant, and [section 02](02-trust-base.md) is about the host that reads it.
- `other`: no name in the list has the selector of the absent name. The checker does not test this. It is false inside one family:
  the versions of `get_execution_info` all use one selector. So if one of them is in the list, the theorem says nothing about the others.
  The kinds that `hc facts` prints have selectors of their own in Cairo 2.22.0. `call_contract`,
  `library_call`, `deploy`, `replace_class`, `emit_event`, `send_message_to_l1`, `storage_read`, `storage_write` and `meta_tx_v0` are nine different ones. 
  [`check_facts_command.py`](../../tools/check_facts_command.py) reads them from compiled code.

**How it is checked.** The checker gets a set of statements from a search that is not trusted. It accepts the set if the
first statement of the function is in it, if each statement in it leads only to statements in it, and if each system call in it is in
the list. A call of a function leads to its first statement and to the statement after the call. The rest
is [`Improve/Reach.lean`](../../spec/HairyCairoSpec/Improve/Reach.lean): a run that starts in such a set stays in it, together with all
suspended callers (`step_within`), so every request comes from an operation in it (`asked_within`).

**What is refused.** If the function can reach a libfunc without a meaning, the answer is `unknown` and names the
statement, because the model would stop there and the real program would not.

**What it leaves out.** It is about Sierra and not about CASM, about kinds of system calls and not about their
addresses or data, and about the code of one class. A listed name is no claim: the function may never make that call. A call to
another contract can lead to every effect there, and a library call to every effect here.

## 29.10 The same apart from running out of gas

Another version of the compiler can ask for gas at other places. Cairo 2.15.1 puts a second `withdraw_gas_all` behind the
arguments of an entry point, and 2.18.0 and later do not. The claim of 29.1 covers runs in which a withdrawal fails, so no such pair has it.
With the word `enough-gas` after the pairs `hc-check sierra-same` proves a weaker claim with the name
`same apart from running out of gas`.

**The claim.** `same_sound_funded` ([`Same/Verdict.lean`](../../checker/HairyCairoChecker/Same/Verdict.lean)) says `AlikeFunded`: each run of
one function in which every withdrawal of gas succeeds (`Funded`) has a run of the other function with the same system calls,
data, answers and end, and in this run every withdrawal succeeds too. It holds for all arguments, hosts, prices and budgets, and in both
directions. `AlikeFunded.agree` is the form for two honest runs: if no withdrawal fails in either of them, they do the same.

**Why it has no new premise.** The checker compares two programs whose withdrawals always succeed. `Alike.funded`
([`Same/Funded.lean`](../../spec/HairyCairoSpec/Same/Funded.lean)) proves that these programs have exactly the runs of the real ones in which no
withdrawal fails. So the step from one to the other is a theorem, and not an assumption.

**What it leaves out.** All runs in which a withdrawal fails, also if the two functions would do the same then. A caller who
gives a fixed amount of gas and goes on after a failure can tell the two functions apart. How much gas is enough can be another amount
for each of them.

**The check.** It is that of 29.3, where a withdrawal is an operation without a second branch. So it can move alone. The kernel
tests in [`Same/Controls.lean`](../../spec/HairyCairoSpec/Same/Controls.lean) refuse one more withdrawal without the word, accept it with the word, and refuse
another result in both cases. `tools/check_same.py` does the same with compiled programs, and `tools/check_same_command.py` with contracts. The three weaker
claims can be asked for together.
