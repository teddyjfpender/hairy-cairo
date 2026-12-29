# Compare two versions of a contract with `hc same`

`hc same` tells for each entry point whether two versions of a contract behave in the same way. Use
it after a refactoring of audited code, after a Cairo upgrade, or to test a new compiler pass.

```sh
hc same old/target/dev/app_Vault.contract_class.json new/target/dev/app_Vault.contract_class.json
hc same old/target/dev new/target/dev
```

[`hc diff`](diff.md) is quicker and lists what changed, without an answer about the behaviour.

With two directories it compares all `*.contract_class.json` files that have the same name. The
command sends no transaction and needs no network.

It compares class files, not sources. If a source next to a class file is newer, it stops unless a new build gives
the same class. [Errors with a code](errors.md#a-class-file-that-is-older-than-its-source) says how, and what
`--allow-stale` does.

**Use it only on projects whose build you would run.** If a class file is older than its source, it builds the project again, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

## The answers

| Answer | Basis | Meaning |
| --- | --- | --- |
| `same` | proved | A checker proved in Lean 4 accepts a proof for this entry point: for all arguments, all states and all answers of other contracts, both versions make the same system calls with the same data in the same order, end in the same way and return the same data, [if both get the same answers](#calls-of-other-contracts) |
| `same` | compared | Both classes have the same Sierra program, and the entry point begins at the same function of it. This is quick, because there is nothing to prove |
| `same apart from reads` | proved | Only with `--ignore-reads`: [the same, but the storage reads can differ](#a-version-that-reads-less) |
| `same apart from panic data` | proved | Only with `--ignore-panic-data`: [the same, but the data of a panic can differ](#a-version-with-other-error-texts) |
| `same apart from running out of gas` | proved | Only with `--ignore-out-of-gas`: [the same for all calls that have enough gas](#a-version-from-another-compiler) |
| `different` | measured | The official Cairo runner showed other behaviour on the input in the report |
| `not decided` | none | There is no proof, and the search found no difference. This says nothing about the behaviour |
| `no counterpart` | compared | Only one version has the entry point, or the whole class |

The exit code is 0 if all entry points are the same, 1 if a difference was shown, 2 on an error, and 3
if something is not decided or has no counterpart. A class without an entry point in both versions is `not decided`,
because nothing of it was compared.

**Gas is not compared.** One version can run out of gas where the other does not, and it can give the contracts that
it calls another amount. If a program goes on after a failed `withdraw_gas` in place of a panic, two versions can even
do different things at the same gas, both with success. The report names such entry points in a line `WARNING:`. The proof is about the
Sierra programs in the classes, not about the machine code that the network makes of them.

**Both classes have to be valid.** The official compiler has to accept them, and no two entry points of a kind can have one
selector. Nobody can deploy another class, so the command ends with an error then.

**The proof is about raw data and not about the ABI.** If two parameters of the same type change places, the code can stay the same
and a client that passes arguments by name sends other values. So the report has a comparison of the ABIs next to the answers,
with a mark at each entry point that they describe in another way, and `next` names them. It does not change the exit code. The
[effects](diff.md#abi) are those of `hc diff`.
The end of the report says what a proof rests on, and [chapter 29](spec/29-same-behaviour.md) has the exact claim.

## Calls of other contracts

A proof is about one entry point. If it calls another contract, the proof takes the answer as given, and equal for both
versions. But the other contract can call yours back. If it calls an entry point that changed, its answer can change, and
then the result of an entry point that is `same` changes too. This is common for contracts that lock a core contract
and do their work in a callback, such as extensions of an AMM:

```
  different      measured  external    locked
      ...
  same           proved    external    run
  Callbacks: these are the same, but they call other contracts, and a proof takes the answers as given:
      run
    If a called contract calls this one back, their results can change too. It can call:
      locked (different)
```

**For these entry points, `same` does not mean that a user sees no change.** Read `locked` as if it were a part of `run`, and test
both together in Starknet Foundry. The report has these lines if an entry point calls a contract, runs or deploys
a class, and another external entry point of the class is not `same` or was left out with `--entry`. It cannot know
which contract calls back, or whether it does. If you compare several classes, a line at the end counts the entry points that
can call a contract of another class that changed.

## Which files

The first line of the report counts the answers. For each class, the class hash and the SHA-256 digest of each file follow. The
report ends with the digests of the three programs that made it. Keep them with your notes: with other digests it is another comparison. The class hash
covers the ABI as `sncast` writes it.

A name such as `set_limit` is only shown for a selector that is the hash of this name. A class file can give a function any
name. If the name does not fit, the report shows the selector and a line `WARNING:`. It also warns if the ABI names an
entry point that does not exist, or leaves one out.

## A difference

```
  different      measured  external    set_limit
      What differs: whether the call panics. The input:
        value = 0x64
        caller = 0xca11
        storage at 0x2 = 0xca11
      old: returns nothing, changes 1 storage value, 1 event or call
      new: panics with 0x746f6f206d756368 ('too much')
      The search chose the storage. Check that the contract can come into this state.
```

The line `Differences that the search met, by kind` counts the kinds on all inputs, for example `only the new version fails (12x), the
storage (3x)`. The input is about the clearest one: a difference where one call ends well comes before two
calls that fail with other data, and a state that calls make before one that the search chose. If both versions fail, the search runs the
input again with answers that let other calls work, and with an empty storage. So a check that is gone shows as a call that now
succeeds, also if an answer or a stored value made it fail at first. One change can have several effects, and the search does not
find all of them.

The runs see the same arguments, storage, caller, account, block, transaction and answers of the network. The search
chooses all of them and then makes the input as simple as it can. The report lists the caller and every field that does not
have its usual value. All storage that it does not list is 0. Contract calls, deployments and class replacements get an
answer from the search too, so other contracts do not have to exist.

**Conditions that nobody guesses.** A check such as `caller == owner`, or a hidden door such as `x * x == 1234321`,
holds for one or two values only. When a run fails, the search reads the differences that its last tests for equality
compared with zero, changes the input at one place after another by one and by two, and solves for the zero. This works
for conditions of degree one and two in one value. A condition on a hash, or one that needs two new values, stays out of
reach. The report then says which lines no input ran.

**Can the contract come into this state?** The search uses two kinds of states, and the report says which one it found:

- About half of the inputs start in a state that the old version made itself: the constructor ran, and then up to
  12 calls of its entry points. The report then lists these calls in the place of the storage, and you can turn them
  into a test:

  ```
        These calls of the old version make the state before it:
          1. list(id = 0x1, price = 0x64), caller 0xca11, block timestamp 0x64000000
          2. bid(id = 0x1, amount = 0x65), caller 0x2, block timestamp 0x64000001
  ```

  The callers, times and answers of other contracts in these calls are still a choice of the search.
  A change can be for one caller only, and that caller may need a deposit first. So the search also takes some of these inputs
  and puts each constant that only one version has in the place of the caller, in all calls.
- For the others it chooses the storage. If this state cannot occur in your contract, neither can the difference. A value
  that does not fit the type of its slot, such as a text in a `u128`, is changed into one that fits as soon as a version
  refuses to read it. The same holds for a number that is no variant of a stored enum. So a new variant at the end of an enum is no
  difference, because the old version cannot have stored it. A new variant before others changes what the old data mean, and that is one.
  A `bool` accepts every value. So if a difference needs a value other than 0 and 1 in a slot that
  both versions only compare with 0, the report does not call the versions different. It says so and counts such
  inputs, because a `felt252` can have such a value. A slot that has to hold one number, such as an owner or a key, is
  not meant by this.

These things count as a difference: the returned data, the panic data, the storage after the call, the events,
the messages to L1 and the calls in their order, and the storage at the time of a call, which the called
contract can see. The storage at the time of a class replacement does not count, because no other code runs then.

### Names of storage and entry points

```
      What differs: the storage at 0x65c8…f526 (balances[0xca11]). The input:
        ...
      storage balances[0xca11] (at 0x65c8…f526): old 0x1, new 0x2
```

The network knows a storage variable and an entry point only by the hash of its name. `hc same` looks for the names in
the ABIs, in the debug information, in the source files that a class names, and in the Scarb workspace that built the class. A
word counts only if its hash is the address or the selector, so a name in a report is never a guess. For an entry of a map the runs
record which map and which keys the address was made of. `allowances[0x1, 0x2]` has two keys, or one key of
two felts such as a `u256`. `+ 1` is the second felt of a value. An address without a name stays a number. To find it, compare
from the directory of the project, or build with [the setting for source lines](#not-decided).

### Behind the check of a signature

No input that is made at random has a valid signature. So the search signs: it reads what the contract gives to
`check_ecdsa_signature` of the core library, puts a key of its own into the place that the public key comes from, and signs the
hash. Both versions check this signature as they always do.

```
      old: returns nothing, 1 event or call
      new: panics with 0x7369676e6174757265 ('signature')
      The search signed this call with a key of its own: private key 0x5ec4e7, public key
        0x3924af0ca65af87200abdba798c5fde29a91d4b75e19430535cfd287fd16e10. On a network only the holder of the key in the contract can sign.
        old: checks the signature for the hash 0xce91eb2d9adaffd1b47d33968e91e6a0f8a84440eed5278f62da43299dad6d: valid
        new: checks the signature for the hash 0x5e79ff745164ab581147c5dbaa43f94aa953c71bad399c5d06ed128ae4443f9: NOT valid
```

In this example the new version hashes the order in another way, so signatures that users gave for the old version are lost. With the
private key you can make a test of the input. Everybody can read this key here, so never use it for an account. Read such a difference as what the holder of a key can do, and not everybody.

The search finds the key in an argument, in storage, in the signature of the transaction, in the answer of another contract, or in an earlier call.
It cannot sign if the key is in the program, if the hash covers the signature, or for another scheme such as secp256k1. If it saw a check and could
not sign, the report has a line `WARNING:`, and `next` asks for a test with a real signature, because more inputs do not help.

### Two versions that call another contract differently

If both versions make the same call, they get the same answer. If the new version calls with other arguments, its call is
another question. The search first tries one answer for both, so that what you see comes from your code:

```
      What differs: a call. The input:
        ...
        call of swap_exact(0x1) at 0x70 returns 0x1234567
        call of swap_exact(0x1, 0x5) at 0x70 returns 0x1234567
      The first event, message or call that differs:
        old: call of swap_exact(0x1) at 0x70
        new: call of swap_exact(0x1, 0x5) at 0x70
```

Sometimes there is a difference only if the two calls get different answers, for example if both versions fail with what the other
contract returned. Then the report says `These two calls got different answers, which the search made up`. Look at the
two calls and not at what follows them: whether the real contract answers them differently is not known here.

## A version that reads less

A saving of gas is often one storage read less. For the answer `same` the reads have to be the same too, so such a version is
`not decided`. The report says if a weaker proof exists, and then `next` has the command for it:

```sh
hc same before.contract_class.json target/dev/app_Vault.contract_class.json --entry total --ignore-reads
```

`same apart from reads` means: both versions make the same storage writes, events, calls and other system calls with the same data
in the same order, end in the same way and return the same data. They may read other storage, more of it or in
another order, and ask for the caller, the block or the transaction at other times. The proof assumes three things that the report
names: a storage read succeeds and changes nothing, its value depends only on the address and on the other system calls before it, and
the execution info stays the same during the call. [Chapter 29](spec/29-same-behaviour.md#297-the-same-apart-from-reads) has the exact premise.

The exit code is 0 then, because you asked for this answer. A read that moves over a storage write or a contract call is still
`not decided`, and so is a read whose address domain is not known to be 0, because it fails on the network, and a version that no longer reads a value whose type was checked: with a value of another type in the slot, the old
version panics and the new one does not. The place in the report is then the one where the weaker proof stopped, so it is not a
read that you know about.

## A version with other error texts

A new text of an error is a change: `hc same` calls it `different`, and the difference is `the panic data`. The search cannot tell whether it is
the only one. `next` has the command for a weaker proof, which can:

```sh
hc same deployed.contract_class.json target/dev/app_Token.contract_class.json --entry mint --ignore-panic-data
```

`same apart from panic data` means: both versions make the same system calls with the same data in the same order, panic for the same
calls, and return the same data if they do not panic. If they panic, the data can differ. A panic undoes all changes of the call, so
this matters only to somebody who reads the data: a client that looks for a text, or a contract that calls this one and goes on after the
panic. The search ignores such a difference too, and says how many inputs had one.

The exit code is 0 then. Each entry point gets the strongest answer that holds, so those with the same texts are still `same`. With
`--ignore-reads` as well there is also the answer `same apart from reads and panic data`. A check that moved over a storage write or a call is not
covered, because the system calls before the panic differ. [Chapter 29](spec/29-same-behaviour.md#298-the-same-apart-from-panic-data) has the theorem.

## A version from another compiler

A contract asks for gas on its way (`withdraw_gas`, `withdraw_gas_all`), and stops with `Out of gas` if there is too little. For the
answer `same` both versions have to ask at the same places. Older compilers ask at more places. So the same source built with
Cairo 2.15.1 and 2.22.0 is `not decided` everywhere, with the reason `different operations: withdraw_gas_all and …`. `next` has
the command for a weaker proof:

```sh
hc same deployed.contract_class.json target/release/app_Vault.contract_class.json --ignore-out-of-gas
```

`same apart from running out of gas` means: for all calls in which no withdrawal of gas fails, both versions make the same system calls with
the same data in the same order, end in the same way and return the same data. It says nothing about a call that has too little
gas for one of the versions: it can fail in one and not in the other, or with other panic data. Contracts that call yours with
a fixed amount of gas and go on after a failure can see that. The search does not look for such calls either, because it runs with much gas.
[Chapter 29](spec/29-same-behaviour.md#2910-the-same-apart-from-running-out-of-gas) has the theorem.

The option goes together with `--ignore-reads` and `--ignore-panic-data`, and each entry point gets the answer that leaves out
least. No option covers another system call: a contract that asks for its caller uses `get_execution_info_v2_syscall` with
Cairo 2.15.1 and `get_execution_info_v3_syscall` with 2.22.0, so such an entry point can stay `not decided`.
A real change of the core library stays visible. For example, Cairo 2.22.0 has another text for calldata that is too short than 2.11.4.

## Code that moved to another class

A contract near the size limit can give entry points to a second class and run them with a library call. `hc same` compares one class with one
class and does not run the code behind the call. The search makes up its answer. So the entry point is
`different` or `not decided` although nothing may be wrong, and the report says so:

```
      Only the new version can make a library call here. The code behind it was not run, and the search makes up its answer. The class
      app_Requests of the new version has this entry point, so its code may be there.
```

Test such an entry point with all classes of the version. The class is named if you compare two directories.

## Not decided

The new version of this example has a hidden door. Line 94 puts the check of the owner into
`if c * c != 0x1a3a3c8c663564bd7433549f9404 { ... }`, where `c` is the caller as a felt:

```
  not decided    -         external    set_fee
      The proof stopped: different operations: storage_read_syscall and storage_write_syscall
      old: old/src/lib.cairo:92 (statement 2448)
      new: new/src/lib.cairo:98 (statement 2503)
      measured: no difference on 2000 of 2000 inputs (official runner). Both versions returned
        on 60 and panicked on 1940, most often with:
        1030 times: 0x4e4f545f4f574e4552 ('NOT_OWNER')
        ...
      This is not evidence of equal behaviour: many inputs can end before the new code.
      They ran 113 of 146 statements of the old version and 119 of 158 of the new one.
      These conditions of the new version went the same way for all inputs:
        new/src/lib.cairo:94 `if c * c != 0x1a3a3c8c663564bd7433549f9404 {`  (only in this version)
      No input took one of the branches, such as an overflow, at these lines of the new version:
        new/src/lib.cairo:94
      1193 came to the old place above.
      60 came to the new place above.
```

The two places are the first ones that the proof could not match. The cause is often there or shortly
before. The lines below them list what changed in the code, as [`hc diff`](diff.md) finds it by a comparison:

```
      The function at this place did not change. Read the changes below first.
      What changed in the code (compared):
        src/pool.cairo:1237: enum_init<bool, 1> is now enum_init<bool, 0>
```

If the operation is in a library, the report has the last line of your code before it, with the word `after`, and
the function of the library. An `operand` is the storage address, selector or other constant that the operation got.
Common causes are:

- system calls, storage accesses or events in another order. A check that moves over a storage read is
  one of them. The claim fixes the order, so there can be no proof;
- a loop in another form;
- two multiplications in another order.

If you make a refactoring in small steps and compare after each one, the obstacle points at the step.

### What a search without a difference is worth

**It is not a proof, and a large number of inputs does not make it one.** A change behind a rare condition, such as one
caller or a hash, passes any number of inputs. So the report says what the inputs did:

- how many calls returned, and the most frequent panics of the others. If nearly all fail with the same message, the
  search did not find the state or the argument that this check asks for;
- how many inputs started in a state that calls of the old version made;
- how many came to the check of a signature, and how many of them had a [valid one](#behind-the-check-of-a-signature);
- which conditions in your source always went the same way, with their text. **Read these first.** Those that the old source
  does not have come first, and `next` names one. A door for one caller looks like this. The command finds them with the names of the
  operations and words such as `if` and `assert` in the line. It says nothing about them if the source is gone or newer than the class;
- how much of the entry point ran, the lines of your code that no input ran, and the lines with any branch that no input took. Many
  of these are checks that the compiler adds, such as the one for an overflow;
- how many inputs came to the two places where the proof stopped.

It prints `WARNING:` if no input returned, if none came to one of the two places, or if a condition that may be new always went the
same way. The last lines of the report list
what the search chose and what it kept fixed, and `next` has a command that tries more inputs for one entry point, with the time that it can take. Statements without machine code
are in no count. The number of inputs is fixed at 2000, so that two runs give the same report. A rare difference can come after them.

To see source lines instead of function names, add this to `Scarb.toml` at the root of the workspace and build
both versions again. It changes only debug data. For a release build, write `release` in place of `dev`:

```toml
[profile.dev.cairo]
unstable-add-statements-code-locations-debug-info = true
```

## Options

| Option | Effect |
| --- | --- |
| `--entry NAME` | Compare only this entry point, by name or selector. Can be given more than once. A name that no compared class has is an error |
| `--json`, `--report FILE` | The report as JSON, on standard output or also in a file |
| `--allow-unknown` | Exit code 0 instead of 3. The report still names what is not decided. |
| `--ignore-reads` | Accept the weaker proof [`same apart from reads`](#a-version-that-reads-less) |
| `--ignore-panic-data` | Accept the weaker proof [`same apart from panic data`](#a-version-with-other-error-texts) |
| `--ignore-out-of-gas` | Accept the weaker proof [`same apart from running out of gas`](#a-version-from-another-compiler) |
| `--no-search` | Only prove. Nothing is run, so no answer is `different` |
| `--inputs COUNT` | Inputs to try for each entry point without a proof (2000) |
| `--timeout SECONDS` | Time for each entry point, once for the proof and once for the search (30) |
| `--seed NUMBER` | Another seed tries other inputs. The same seed tries the same ones |
| `--jobs COUNT` | Programs that run at the same time |
| `--expect FILE` | The entry points that you mean to change. See [In CI](#in-ci) |
| `--markdown FILE` | Also write a short summary for a pull request to this file |
| `--allow-stale` | Accept a class file that is older than its source, with a warning |

If the time runs out, the entry point is `not decided`. Entry points that check long signatures can
need more than the default.

## In CI

```sh
hc same main/target/release pr/target/release --report same.json --markdown same.md
```

Exit code 1 means a shown difference. Exit code 3 needs a reader. The Markdown file has a table with every entry
point that is not `same`, the lines that no input of the search ran, each warning of the report, and the class hashes, digests and programs
that the answer is about. The inputs of the differences are only in the report. If the command ends with an error, both files have the error.

**To get the same report from each run**, let the number of inputs end the search and not the time, for example with
`--inputs 300 --timeout 600`. A busy computer tries fewer inputs in the same time. The report says when the time ended
a search.

**A pull request that changes behaviour on purpose** says so in a file, which a reviewer sees in the same pull
request:

```text
# expected-changes.txt
Vault.set_limit                  # the limit may be 200 now
Vault.settle = not decided       # a loop in another form, read by hand
OldVault                         # this contract is gone
```

```sh
hc same main/target/release pr/target/release --expect expected-changes.txt --markdown same.md
```

| Line | It expects |
| --- | --- |
| `Contract.entry_point` | Any answer but `same`. Instead of a name you can write the selector |
| `Contract.entry_point = ANSWER` | Only this answer: `different`, `not decided` or `no counterpart` |
| `Contract` | A class that only one version has. It does not cover entry points of a class in both versions |

The name of the package before the contract, as in `app_Vault`, can be left out if only one contract fits. With
this option the exit codes 0, 1 and 3 are about entry points that the file does not expect. The answers do not
change: an expected difference is still `different`. Prefer `= not decided` for code that you did not mean to
change. Then a difference that a later run finds is not hidden. Lines that fit no answer are listed and do not
fail. The entry point can be the same now, have another answer, or be gone. Remove or correct such a line, or it
hides a later change.

The JSON has the format `hc-same/v1`:

| Field | Content |
| --- | --- |
| `result` | `same`, `same apart from …`, `different` or `not decided` for all classes together |
| `next` | What to do with the answer, with the command if there is one, or `null` if all are the same |
| `claim_apart_from_reads` | With `--ignore-reads`, what this answer means and assumes. Else null |
| `claim_apart_from_panic_data` | With `--ignore-panic-data`, what this answer means. Else null |
| `claim_apart_from_running_out_of_gas` | With `--ignore-out-of-gas`, what this answer means. Else null |
| `same_by` | How many of the entry points with the answer `same` were `proved`, and how many are one program and were only `compared` |
| `claim_compared` | What `same` with the basis `compared` means, if there is such an answer. Else null |
| `counts` | Number of entry points for each answer, with those of a class that only one side has |
| `class_counts` | How many classes were compared, and how many have no counterpart |
| `programs`, `trusted` | The programs of this run with their digests, and what a proof rests on |
| `classes[].identity` | `class_hash` and `file_sha256` of each version |
| `expected` | Null without `--expect`. Else the `file`, and the `accepted`, `unexpected` and `unused` lines or entry points |
| `classes[].abi` | What changed in the ABI (compared), with the fields of [`hc diff`](diff.md#abi) |
| `classes[].abi_gaps` | For each version, entry points that the ABI names and the class does not have, and the other way round |
| `classes[].source_check` | For `old` and `new`, [whether the file still belongs to its source](errors.md#a-class-file-that-is-older-than-its-source) |
| `classes[].callbacks` | Null, or [what a called contract can call back](#calls-of-other-contracts): the `callers` that are the same, the `changed` external entry points, and how many `--entry` `left_out` |
| `classes[].entry_points[]` | `kind`, `selector`, `name`, `result` and `basis` |
| `...calls_out` | Whether the program of either version can call a contract, run a class or deploy one from here |
| `...abi_changes` | What the ABI says in another way about this entry point, with the `effect`, if it is not `compatible` |
| `...false_name` | A name that the class file gives the entry point although its hash is another selector, or null |
| `...obstacle` | The `reason`, and for each version `statement`, `function`, `file` and `line`. The line belongs to the statement `line_statement`. `operands` has a different constant of each version, or null |
| `...obstacle.code_changed` | Whether the function of the new version at this place has a change of its own. Null if that is not known |
| `...code` | Without an answer, what changed in the code (compared): an entry of `entry_points` of [`hc diff`](diff.md) |
| `...library_call` | Null, or the version that can make a library call if it is `only_in` one, and the other `classes` of that version that have [this entry point](#code-that-moved-to-another-class) |
| `...search` | `inputs` that were tried, how many `agreed`, how many of those `returned`, the most frequent `panics`, and in `unknown` why others showed nothing. It was `ended_by` its number of `inputs`, by `time` or by a `difference` |
| `...search.other_panic_data` | How many of the inputs that agreed panicked with other data, which `--ignore-panic-data` accepts |
| `...search.made` | How many of the inputs began in a state that calls of the old version made |
| `...search.signatures` | How many of the inputs that agreed were `checked` for a Stark signature, and how many of those had a `valid` one of the search |
| `...search.reached` | For each version, how many of the inputs that agreed came to the obstacle. Null if a run cannot show it |
| `...search.statements` | For each version, how many statements any input `ran`, of `all` that the entry point can reach, `lines_not_run`, `lines_one_way` for the lines with a branch that no input took, and `conditions_one_way` for the conditions in the source among them, with `file`, `line`, `text` and `in_other_version`: whether the other version has a line with this text. Null if a source is not known |
| `...weaker` | If it is there, the `option` for a weaker proof that was tried, and the `result` that it gives. The answer of the report does not change |
| `...search.chosen`, `fixed` | What the inputs varied, and what they did not |
| `...difference` | `what` differs, the whole `input`, and what the `old` and the `new` version did |
| `...difference.kinds` | How many inputs had each kind of difference |
| `...difference.first` | Null, or the first event, message or call of the `old` and the `new` version that differs. If one of them panics, only calls count. `other_answers` says whether the two calls got different answers and the difference needs that. It is null if they are not two calls |
| `...difference.names` | Names of storage addresses and selectors in this difference. Each one has the right hash |
| `...difference.places` | For addresses in maps: the `root` of the map, the felts of the `keys`, and the `offset` in the value |
| `...difference.signatures` | For `old` and `new`, the Stark signatures that the run checked: `hash`, `public_key`, `r`, `s`, whether the search `signed` this hash, and its `private_key` or null |
| `...difference.input.state` | `made by calls`, `new contract`, or `chosen` by the search |
| `...difference.input.calls` | The calls that make the state, with `name`, `arguments`, `caller`, `block_timestamp` and `answers` of other contracts |

A field can be added within a version. The meaning of a field does not change within a version.
[Conventions](reference/conventions.md) has the codes, fields and words that all commands share, also for an error.

## For compiler engineers

Compile the same source with two compilers or two sets of options and compare the classes. An entry point
that is not decided shows where the new pass does something that the checker does not know. `hc-check
sierra-same OLD NEW I:J` compares functions of two plain Sierra programs, and with the word `explain` at the
end it prints what both programs hold at the obstacle. `hc-oracle class-differ` runs only the search.

## Programs that it needs

`hc same` starts `hc-check`, the checker, and `hc-oracle`, which wraps the official Cairo 2.22.0
libraries. It looks for them next to `hc` and in the search path. Set `HC_CHECK` and `HC_ORACLE` to
use others.
