# Assumptions

The owner of the project approved the [list of `v0.1.0`](https://github.com/teddyjfpender/hairy-cairo/blob/v0.1.0/docs/assumptions.md)
on 25 December 2026. The owner approved the [list of `v0.2.0`](https://github.com/teddyjfpender/hairy-cairo/blob/v0.2.0/docs/assumptions.md) on 26 December
2026. What is new since then is in the [release notes](release-notes.md#new-assumptions), and the owner has not approved it yet. **No independent expert has reviewed any of it.**
[Issue 77](https://github.com/teddyjfpender/hairy-cairo/issues/77) tracks that review.

A proof uses some facts that it does not prove. We call them assumptions. This page names each one, says it in
plain words, and says what breaks if it is false. The exact definitions are in the
[trust base](spec/02-trust-base.md).

There are three groups:

1. [Always](#always): every certificate depends on them.
2. [Opt-in](#opt-in): only programs that use a certain feature depend on them. The report of `hc certify` names
   them, and nothing else counts them by default.
3. [Honest runs only](#honest-runs-only): true for the official virtual machine (VM), but a dishonest prover does
   not have to follow them.

A name in `code` appears in reports or in the [policy file](../tools/trust-policy.json).

## Always

| Name | In plain words | If it is false |
| --- | --- | --- |
| Lean | The core of Lean checks proofs correctly. Our proofs may use its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no others. | The proofs could be worth nothing |
| `checker` | The program `hc-check` does what its Lean source says. This includes the Lean compiler, the C compiler, the operating system and your computer. If you use the [download](guide/download.md), it also includes whoever built the archive and the way it came to you. | It could accept a wrong program |
| Our definitions | Our Lean text says correctly what Sierra and CASM mean. For a claim about the source, also what Cairo means. Tests compare these definitions with the official tools on examples. There is no proof, and nobody compares the meaning of your own source. The specification of a stored file is our text too. | The proof is right, but about another language |
| The machine | Every run that the proof system accepts is a run of our machine model, for the code that was checked. For ordinary instructions, we connect the model to published CPU rules. For the newer Blake2s and QM31 instructions we have only our own rules. No deployed verifier was compared. | A prover could show a run that our proofs do not cover, with a wrong result |
| The programs of `hc` | `hc` starts other programs: `hc-hs`, `hc-check`, `hc-oracle`, Scarb, and any program that a variable such as `HC_CHECK` names. They run with your rights, and nothing isolates them. They must not change `hc`, the programs that it starts, or the private files of a run. `hc` compares the private files after the checks, but not the programs. | One of them could replace `hc-check`, and then no report is worth anything |
| `run` | The code in memory is exactly this CASM. The function starts at its entry with its arguments in place, and it returns. Addresses and the length of the run stay below the limits in the theorem. | The claim says nothing about that run |

Programs with these common features also depend on:

| Name | Used by | In plain words | If it is false |
| --- | --- | --- | --- |
| `costs` | Programs with a gas counter | The table of gas costs from the official compiler is correct | The program charges other amounts than it should |
| `gas_headroom` | The claim `source-to-casm` of a program with a gas counter | When a function starts, its gas counter plus the headroom that the report lists for it is below 2^64 | The gas counter could overflow, and the claim says nothing about that call |
| `class` | Contract classes | `hc` reads the Sierra program and the entry points from the class file correctly. `hc-oracle` reads the file too, and a difference is an error. | The proof is about another Sierra program than the one in your class |
| `gas_metadata` | Programs with a gas counter | The charges agree with the gas model. System calls and dictionaries add two rules, which are listed below. | The gas counter could show a wrong amount |
| `range_check` (`air.range_check`) | Almost every use of integers, arrays or gas | Each cell of the range check builtin holds a number below 2^128, and the program gets the right part of that memory. For a contract, the second half depends on [six conditions on the Starknet operating system](#builtins-across-calls), which remain unproved for the deployed system and await independent review. | Integers could overflow without notice, and checks of a length or of gas could be passed wrongly |

### Calls of a contract

The claims `finished-calls` and `finished-calls-listed` need these in addition. `hc certify` checks them only on request, and
without a request a report has none of these assumptions. The report lists the ones that an
accepted entry point uses. A name with a dot is the name in the policy file. The proof in Lean states each of them
as a premise of the theorem, so none of them is hidden, and none of them is proved.

An entry point that the [comparison with the Cairo source](certify.md#compare-a-contract-with-its-cairo-source) accepts has the same premises. The report
names them there and not in its list of assumptions, because that comparison is no claim.

| Name | In plain words | If it is false |
| --- | --- | --- |
| `class_start` | Starknet starts the entry point with the code, the arguments, the calldata and the gas in place, after it took 10000 gas. It turns away a selector that the class does not have. For each step of the run there is room for 65536 cells below the address 2^64. | The claim says nothing about that call |
| `class_addresses` | Every address is a number of the field | The same |
| `class_replies` | Each reply of Starknet fits its system call. It has the right number of values and returns no more gas than the call gave, and the execution information is that of the call. | A contract could read a caller, an amount of gas or a result that no call can give |
| `starknet_os.program_tail` | The word after the code is a return instruction | The program could continue in unknown code |
| `air.range_check` | Each cell of the range check builtin holds a number below 2^128, in the part of its memory that the call uses. The Starknet operating system joins the parts of all calls. That the part of each call is right follows from [six conditions on it](#builtins-across-calls). **No proof for the deployed system or independent review yet.** [Issue 111](https://github.com/teddyjfpender/hairy-cairo/issues/111) says what is missing. | Integers could overflow without notice |
| `air.pedersen`, `air.poseidon`, `air.bitwise`, `air.ec_op`, `air.range_check96` | Each call gets valid records for bit operations and 96-bit checks, and uses fixed functions for hashes and EC-op. Agreement of those functions with the intended algorithms is assumed separately. Sharing the segments needs [OS conditions](#builtins-across-calls) too. | A prover could choose a hash, and so the address of an entry in storage |
| `class_prices` | The table of builtin prices has exactly the prices of the official runner 2.22.0 | The proof does not apply. Other prices need another proof. |

The model of a call is our text too, like the other definitions above. The tests compare it with the official test
runner on examples. There is no end-to-end comparison with a sequencer or a deployed OS run.

#### <a id="builtins-across-calls"></a>Builtins across calls

Many calls in one OS run share a builtin segment. Lean proves a rule for each call **if** the
whole segment satisfies its own rule, the run has **at most** 2^64 calls and the OS satisfies the
conditions below. **O1–O6 remain open for owner and independent review.** The [audit of #163](spec/os-assumptions.md)
links the [instruction proofs](spec/os-assumptions.md#compiled-proofs-and-remaining-inputs) to each
condition. The [December registration](spec/os-binding.md) identifies the outer loader and public
intervals for three consecutive updates. The [36 replayed blocks](spec/os-replay.md) use an older OS. We still need
the inner task boundaries and a proof covering all execution paths. `hc certify` does not check a deployment.

For range checks let `B` be the received pointer, `T` the start of the contracts' part and `E` the returned
pointer. The OS records counts in its own prefix, from `B` up to but excluding `T`.

| | What the theorem assumes | If it is false |
| --- | --- | --- |
| O1 | The OS receives and returns the endpoints of its assigned interval. For range checks it also needs `B ≤ E`. Bind the interval to public input for an outer run or to the right task inside a bootloader. | Some cells may lie outside the checked interval |
| O2 | At each present argument and return slot the pointer agrees with the OS record, including on failure. The class, entry offset and builtin order must match. | The OS could check a different pointer |
| O3 | After each executed call the pointer difference equals a count cell times the instance width, one for range checks. This applies even when the call has no slot for that builtin. | A backward or partial advance could pass |
| O4 | Contract range checks run consecutively from `T` to `E`. Other segments can have gaps of fewer than 2^64 whole OS instances before, between and after calls. | A later call could use unchecked cells |
| O5 | `T = B + k` for some `k < 2^64`. Every count address lies in the range-check prefix. This bounds the net movement. It says nothing about every intermediate write or exclusive access. | A count could be outside the part that bounds it |
| O6 | `E ≠ B` and the first cell at `B` holds `E − T`. O1 puts that cell inside the checked interval. With O5 this gives `B ≤ T ≤ E` before using the counts. | The checks could depend on themselves |

The whole range-check interval needs a stop below 2^64 and all present values below 2^128.
Other segments need a base below 2^64 and valid whole prefixes. Their order follows from the counts.
They depend on O6 for the range checks. They have no O6 of their own.

[Chapter 2](spec/02-trust-base.md#contract-entry-points-receive-a-mid-segment-pointer) gives counterexamples
and a six-call test using our own caller. Neither tests a deployed OS. The same distinction matters for
`range_check`, `external_air`, `external_rc96`, source comparisons and
[`optimized-to-original`](spec/os-assumptions.md#what-the-user-can-infer-from-a-report).

**AddMod and MulMod are excluded.** A signature can still have an unused pointer, so a report can name
`air.add_mod` or `air.mul_mod`. The stronger batch rules would still be required. The finished-call
checker refuses circuit evaluation and failure proofs, and `inChain` refuses those pointers.
The separate [OS batch check](spec/os-replay.md#checking-modular-data) can validate recorded
segments without enabling these operations in certified contracts.

### The official front end

This is off by default. With `--frontend upstream`, the official Cairo 2.22.0 front end in `hc-oracle` makes the Sierra.
Then no claim is about the Cairo source, so the proofs need no assumption about that front end. **If you conclude something
about your source from such a report, you trust that the front end translated it correctly.** Nothing here checks that.

### Names and files

For a claim about the source, one more small part of `hc` counts. The theorems number the functions of a file and do
not know their names, so `hc-check` compares the names of the source with those of the Sierra program (the check
`source-names`). `hc` chooses the file and tells the checker which module it holds, such as `total::total` for
`total.cairo`. If `hc` got this wrong, the claim would be about another file, or a front end could present functions
of another module as those of your file.

For [the transfer check](certify.md#check-the-panic-words-of-a-transfer),
`recorded-transfer-words` describes Sierra runs that store each appended element
at the array's end pointer. Such a run exists for every u128 triple. The theorem
compares all recorded returns with the source. It says nothing about the contents
of memory in a Sierra run that omits such a write. It uses no CASM placement.
[Scarb input](certify.md#check-the-sierra-file-from-scarb) uses this same
theorem on the original parsed program, with the original IDs. No host
renumbering or other Sierra artifact is an assumption.

The [fee policies](certify.md#check-a-split-fee-or-a-surcharge) use the
same recorded memory rule. Each proves the actual range-check stop as
well. The source data alone does not identify the check that failed.
Neither policy changes the ordinary Sierra relation or the CASM claim.

The answers of the front end `hc-hs` do not have to be trusted for the file or for the names. `hc` reads the files of
all targets itself, before it starts any program except Scarb, and the checker gets the bytes that `hc` read. When the
last program has ended, `hc` reads the files again, and a difference is an error. So a program that changes your files
during a run, and perhaps restores them, cannot get a claim about another text than the one that `hc` read first. This
holds only if the programs leave each other alone, as the table above says.

A claim about the source is possible only if the program is this one file and the core library. `hc` finds the files of
a program from its text, by the lines `mod NAME;`, and `hc-check` refuses a file that declares any module. The list of
files from `hc-hs` can only stop a run: it is an error if the list lacks the first file, or has a Cairo file that no
`mod` line leads to. There is one exception. If you set the variable `HC_CORELIB`, the list may have the files in that
directory, because they are the core library that you chose. The report names the variable.

For a Scarb project, Scarb counts too. `hc` asks it for the targets, for the first file and the name of each package,
for its dependencies, and whether the program has a gas counter. A program with a dependency gets no claim about the
source. `hc` checks that Scarb says it has version 2.22.0, and that each first file lies in the directory of its
package. It does not compare the rest with `Scarb.toml`. If Scarb gave a wrong answer, the report could be about
another file, target or setting than the one you mean. The report names the target, and in JSON also the files.

The report also has facts that no proof covers and no claim uses. Places in the source come from the front end. The
names of the entry points of a class come from its debug information.

## <a id="original"></a>Only for a comparison with the original

These belong to the claim `optimized-to-original`, which you get with `hc certify NEW --original OLD`. The first four are
always there, and the others only if the program needs them.

| Name | In plain words | If it is false |
| --- | --- | --- |
| `same_network` | Both contracts get the same answers to the same calls to Starknet. A contract that is called with more gas answers the same and gives the extra gas back. A system call never gives back more gas than it got. | The new contract can behave in another way or cost more, for example if it calls a contract that reads its own gas |
| `typed_caller` | The arguments are values of their declared types, also in the memory that they point to, and the caller gives less than 2^127 gas. The runner supplies the correct table of builtin prices. | The claim says nothing about that call |
| `field_addresses` | Every address in the memory of the run is a number of the field. `class_addresses` says the same for the claims about calls that end. | The claim says nothing about that call |
| `operation_types` | The table of the types of all operations, from `hc-oracle`, is correct. The checker compares it with the program where it can. | The claim can read a value as another type than it has |
| `open_types` | At the counted statements the checker has no rule for the type of a result, or for the operands that the operation allows. It assumes that the result has its declared type and that the operands are allowed. In most contracts there are two kinds: the length of an array, which must be below 2^32, and the data that Starknet returns about the current call. The report counts these statements for each entry point. | The claim says nothing about a run that reaches another value |
| `range_bounds` | The checker could not follow the range check pointer through this program, so it assumes that each checked cell is below 2^128 | Integers could overflow without notice |
| `curve_points` | The builtin for elliptic curves returns points of the curve | The claim says nothing about a run with a wrong point |
| `dictionary_refund` | The gas that comes back when a dictionary is closed depends only on the operands of that operation | The two contracts can get different amounts back |

An entry point that can reach no statement of `open_types` needs none of these assumptions about types inside the
contract. [The measurement](spec/25-improvement.md#entry-points) lists this for the entry points of real classes. Even with all
assumptions, the claim is about two class files and one call. [What is missing for a deployed
contract](spec/25-improvement.md#what-is-missing-for-a-deployed-contract) lists the rest.

A [property that you proved about the original](guide/optimize.md#keep-a-property-that-you-proved) needs the same
assumptions when it carries to the optimized contract. There is one exception, for a property without gas. If you proved it
whatever each gas test says, and whatever Starknet would answer to the same request at another gas level, it does not
need the part of `same_network` about a contract that is called with more gas.

## Opt-in

A program without the feature does not depend on the assumption. If your program uses it, the claim
`sierra-to-casm` holds **only if the assumption is true**, and the report lists it. `hc certify --reject-external`
refuses every program that depends on a name that starts with `external_`.

The project's own release gate counts none of them unless somebody names them with `--assume`. The policy file
enables none.

| Name in the report | Name in the policy | In plain words | If it is false |
| --- | --- | --- | --- |
| `external_air` | `air.pedersen`, `air.poseidon`, `air.bitwise`, `air.ec_op` | The builtins for hashes, bit operations and elliptic curves compute correct results | A prover could choose a hash or another result freely |
| `external_rc96`, `external_circuit` | `air.range_check96`, `air.add_mod`, `air.mul_mod` | The builtins for modular arithmetic compute correct results, and their numbers are below 2^96 | Results of modular circuits could be wrong |
| `external_random` | `runtime.ec_init_alloc` | The runner chooses the start point of a sum on an elliptic curve correctly | The proof says nothing useful about such a sum |
| `external_storage_gas` | `HairyCairoSpec.Refine.TypedFlow.Safe.StorageGas` | For every StorageRead or StorageWrite reached on any finite Sierra prefix from this entry and input, every matching reply at its System pointer returns at most the request gas, including on failure | The conditional `storage-safe` result loses its bound at the next refund. Only an explicit request enables it. |
| `external_system` | `starknet_os.syscall_io` | Starknet gives valid replies to system calls | Everything that a contract reads from storage, from the caller or from other contracts could be wrong |
| `gas_metadata` | `starknet_os.syscall_gas`, `runtime.segment_arena_gas` | A system call returns no more gas than it got. The table of dictionaries is in order when the gas for them is counted. The official runner breaks the second rule in some runs with two or more dictionaries. | The gas counter could be too high |
| `external_arena` | `runtime.segment_arena` | The table that lists all dictionaries is valid | A dictionary could be mixed up with another one |
| `external_squash` | `runtime.dict_squash` | The runner supplies valid data when a dictionary is closed | The final contents of a dictionary could be wrong |
| `external_dictionary` | `arena.validated` | Each dictionary keeps its own list of accesses. The caller must check the table of all dictionaries after the run. This one also covers the two rows above. | **A read can return a value from another dictionary.** We have an accepted run in which a new dictionary returns 42 where the source gives 0. |
| `runtime_return` | `starknet_os.program_tail` | The word after the program is a return instruction | The program could continue in unknown code |
| `runtime_table` | `runtime.builtin_costs` | The runner supplies the table of builtin prices, and each price is small | The gas charge for builtins could be wrong |
| `deferred`, `external_boxed_guarantee` | `host.returned_block` | Whoever receives a block of words from this program checks the range of each word | The receiver could use a word that is too large. Inside one program, the checker follows this itself, and the report says `Closed` for these places. |
| `comparison_token` | none | The result of a certain comparison is used only as that operation requires | A later step could rely on a comparison that proves less than it seems |
| `external_empty_enum` | none | Nobody passes a value of a type that has no values | Code that should never run could run |
| `external_debug` | none | Debug output is valid | Printed text could be wrong |
| `external_cheatcode` | `host.cheatcode` | The test host gives valid answers to cheatcodes | A test could show a wrong result. This is for tests only. |

### Metered call prover

The optional [metered checker](spec/metered-calls.md#require-a-call-proof)
adds these premises only for its call claims. They do not change the release
trust policy. The external assumptions also prevent `--reject-external` acceptance.

| Name | Assumption or restriction | Consequence if ignored |
| --- | --- | --- |
| `external_metered_reader` | The selected external prover, oracle and reader translate the supplied class, signatures, hints and metering inputs faithfully. | The theorem could describe a different program. |
| `external_vm_build` | The VM Lean toolchain, pinned dependencies and local imports are trusted. The adapter rebuilds the selected VM sources and checks the generated instance. | A compromised build can report an unchecked proof. |
| `external_cairo_testing_222` | The application relies on the modeled local Cairo 2.22.0 testing host, syscall rules and gas schedule. | Gas, storage replies and validation can differ on another host. |
| `representable_call` | Addresses and keys fit 251 bits, storage values fit the field, budgets and calldata lengths fit 64 bits. | The theorem gives no execution outside that range. |
| `counter_read_domain` | The selected getter receives empty calldata and a stored u128. | The getter theorem says nothing about a call outside this domain. |
| `counter_constructor_domain` | The constructor receives exactly a u128 and a contract address below 2²⁵¹. | The entry theorem does not cover malformed constructor calldata. |
| `counter_update_domain` | Each update receives one u128. The live count fits u128 and the other address fits 251 bits. | The history and update theorems only apply to this typed storage and input domain. |
| `empty_registry` | An explicit testing host has no deployed callback contracts. | A decrease invokes no successful child. Deployed callbacks require a separate paired proof. |

The separate Lean [paid getter](spec/metered-calls.md#paid-counter-getter)
requires `MeteredRead.Paid`. This is an explicit premise on the actual
storage record and the caller's external storage view. It requires a
matching request and an exact response for every matching System address.
The owner comes from the execution context, outside the record. Supplying
another state with the same word at that slot cannot authenticate its
owner. No compiler or VM gate assumes this premise by default.

## Honest runs only

These describe how the official VM gives out memory. A proof shows one memory, and nothing in it says who
owns which part. So a dishonest prover can break them, and still get its run accepted.
[Honest runs and accepted runs](honest-runs.md) explains the difference.

| Name in the report | Name in the policy | In plain words | If it is false |
| --- | --- | --- | --- |
| `allocation` | `alloc.segments` | New memory never overlaps memory that is in use | Two arrays or boxes can share memory |
| `honest_placement` | none | Only for `source-to-casm-honest`. The code, the stack and the memory of the range check builtin do not overlap, and the last two have room for 2^60 cells each. | That claim says nothing about the run. `source-to-casm` still does. |
| none | `alloc.provenance` | A pointer stays inside the memory that it was made for | An array can end inside another one |
| none | `alloc.entry` | The caller gives each array argument memory of its own | An array argument can overlap with other data |

What this means for you:

* Only the claim `source-to-casm-honest` assumes that a run puts its memory in the honest way (`honest_placement`), and a report
  has it only next to `source-to-casm`. The claims from Sierra to CASM and the claim `source-to-casm` hold for every placement that a verifier accepts. Only the part of a claim that says that a run
  *exists* is about an [honest placement](guide/read-a-report.md#honest-placement).
* `hc certify` prints `allocation` for programs that make arrays or boxes, and a panic also makes an array. The theorem behind
  `sierra-to-casm` does **not** need it: overlapping memory cannot change a value that the program returns from an
  array or a box, because memory never changes during a run.
* You need it if you conclude more than the claim says, for example that two arrays are at different addresses.
* Dictionaries are different. There, a mix-up does change values. See `external_dictionary` above.

## How this list is kept complete

`tools/test_docs.py` fails if a report can print an assumption, or the policy file has one, that no table
on this page names. It does not check the explanations. They need a human review.
