# Assumptions

**Draft. The owner of the project has not approved this list yet.**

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
| `checker` | The program `hc-check` does what its Lean source says. This includes the Lean compiler, the C compiler, the operating system and your computer. | It could accept a wrong program |
| Our definitions | Our Lean text says correctly what Sierra and CASM mean. For a claim about the source, also what Cairo means. Tests compare these definitions with the official tools on examples. There is no proof, and nobody compares the meaning of your own source. The specification of a stored file is our text too. | The proof is right, but about another language |
| The machine | Every run that the proof system accepts is a run of our machine model, for the code that was checked. For ordinary instructions, we connect the model to published CPU rules. For the newer Blake2s and QM31 instructions we have only our own rules. No deployed verifier was compared. | A prover could show a run that our proofs do not cover, with a wrong result |
| `run` | The code in memory is exactly this CASM. The function starts at its entry with its arguments in place, and it returns. Addresses and the length of the run stay below the limits in the theorem. | The claim says nothing about that run |

Programs with these common features also depend on:

| Name | Used by | In plain words | If it is false |
| --- | --- | --- | --- |
| `costs` | Programs with a gas counter | The table of gas costs from the official compiler is correct | The program charges other amounts than it should |
| `gas_headroom` | The claim `source-to-casm` of a program with a gas counter | When a function starts, its gas counter plus the headroom that the report lists for it is below 2^64 | The gas counter could overflow, and the claim says nothing about that call |
| `class` | Contract classes | `hc` reads the Sierra program and the entry points from the class file correctly. `hc-oracle` reads the file too, and a difference is an error. | The proof is about another Sierra program than the one in your class |
| `gas_metadata` | Programs with a gas counter | The charges agree with the gas model. System calls and dictionaries add two rules, which are listed below. | The gas counter could show a wrong amount |
| `range_check` (`air.range_check`) | Almost every use of integers, arrays or gas | Each cell of the range check builtin holds a number below 2^128, and the program gets the right part of that memory. For a contract, the second half depends on the Starknet operating system, and nobody has reviewed that part yet. | Integers could overflow without notice, and checks of a length or of gas could be passed wrongly |

For a claim about the source, one more small part of `hc` counts. The theorems number the functions of a file and do
not know their names, so `hc-check` compares the names of the source with those of the Sierra program (the check
`source-names`). `hc` chooses the file and tells the checker which module it holds, such as `total::total` for
`total.cairo`. If `hc` got this wrong, the claim would be about another file, or a front end could present functions
of another module as those of your file.

The front end `hc-hs` does not have to be trusted for the file or for the names. `hc` reads the file itself and gives
its bytes to the checker. A claim about the source is possible only if the program is this one file and the core
library. `hc` finds the files of a program from its text, by the lines `mod NAME;`, and `hc-check` refuses a file that
declares any module. The list of files from `hc-hs` can only stop a run: it is an error if the list lacks the first
file, or has a file that no `mod` line leads to.

For a Scarb project, Scarb counts too. `hc` asks it for the targets, for the first file and the name of each package,
for its dependencies, and whether the program has a gas counter. A program with a dependency gets no claim about the
source. `hc` checks that Scarb says it has version 2.22.0, and that each first file lies in the directory of its
package. It does not compare the rest with `Scarb.toml`. If Scarb gave a wrong answer, the report could be about
another file, target or setting than the one you mean. The report names the target, and in JSON also the files.

The report also has facts that no proof covers and no claim uses. Places in the source come from the front end. The
names of the entry points of a class come from its debug information.

## <a id="original"></a>Only for a comparison with the original

These belong to the claim `optimized-to-original`, which you get with `hc certify NEW --original OLD`. The first three are
always there, and the others only if the program needs them.

| Name | In plain words | If it is false |
| --- | --- | --- |
| `same_network` | Both contracts get the same answers to the same calls to Starknet. A contract that is called with more gas answers the same and gives the extra gas back. A system call never gives back more gas than it got. | The new contract can behave in another way or cost more, for example if it calls a contract that reads its own gas |
| `typed_caller` | The arguments are values of their declared types, also in the memory that they point to, and the caller gives less than 2^127 gas. The runner supplies the correct table of builtin prices. | The claim says nothing about that call |
| `operation_types` | The table of the types of all operations, from `hc-oracle`, is correct. The checker compares it with the program where it can. | The claim can read a value as another type than it has |
| `open_types` | At the counted statements the checker has no rule for the type of a result, or for the operands that the operation allows. It assumes that the result has its declared type and that the operands are allowed. Examples are the length of an array, which must be below 2^32, and the data that Starknet returns about the current call. | The claim says nothing about a run that reaches another value |
| `range_bounds` | The checker could not follow the range check pointer through this program, so it assumes that each checked cell is below 2^128 | Integers could overflow without notice |
| `curve_points` | The builtin for elliptic curves returns points of the curve | The claim says nothing about a run with a wrong point |
| `dictionary_refund` | The gas that comes back when a dictionary is closed depends only on the operands of that operation | The two contracts can get different amounts back |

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
| `external_system` | `starknet_os.syscall_io` | Starknet gives valid replies to system calls | Everything that a contract reads from storage, from the caller or from other contracts could be wrong |
| `gas_metadata` | `starknet_os.syscall_gas`, `runtime.segment_arena_gas` | A system call returns no more gas than it got. The table of dictionaries is in order when the gas for them is counted. The official runner breaks the second rule in some runs with two or more dictionaries. | The gas counter could be too high |
| `external_arena` | `runtime.segment_arena` | The table that lists all dictionaries is valid | A dictionary could be mixed up with another one |
| `external_squash` | `runtime.dict_squash` | The runner supplies valid data when a dictionary is closed | The final contents of a dictionary could be wrong |
| `external_dictionary` | `arena.validated` | Each dictionary keeps its own list of accesses. The caller must check the table of all dictionaries after the run. This one also covers the two rows above. | **A read can return a value from another dictionary.** We have an accepted run in which a new dictionary returns 42 where the source gives 0. |
| `runtime_return` | `starknet_os.program_tail` | The word after the program is a return instruction | The program could continue in unknown code |
| `runtime_table` | `runtime.builtin_costs` | The runner supplies the table of builtin prices, and each price is small | The gas charge for builtins could be wrong |
| `deferred`, `external_boxed_guarantee` | `host.returned_block` | Whoever receives a block of words from this program checks the range of each word | The receiver could use a word that is too large. Inside one program, the checker follows this itself. |
| `comparison_token` | none | The result of a certain comparison is used only as that operation requires | A later step could rely on a comparison that proves less than it seems |
| `external_empty_enum` | none | Nobody passes a value of a type that has no values | Code that should never run could run |
| `external_debug` | none | Debug output is valid | Printed text could be wrong |
| `external_cheatcode` | `host.cheatcode` | The test host gives valid answers to cheatcodes | A test could show a wrong result. This is for tests only. |

## Honest runs only

These describe how the official VM gives out memory. A proof shows one memory, and nothing in it says who
owns which part. So a dishonest prover can break them, and still get its run accepted.
[Honest runs and accepted runs](honest-runs.md) explains the difference.

| Name in the report | Name in the policy | In plain words | If it is false |
| --- | --- | --- | --- |
| `honest_placement` | none | The code, the stack and the memory for range checks do not overlap, and the last two have room for 2^60 cells each. The official runner starts like this, but it packs its memory before a proof. | The claim `source-to-casm-honest` says nothing about the run. **This is the normal case for a run that is proved.** |
| `allocation` | `alloc.segments` | New memory never overlaps memory that is in use | Two arrays or boxes can share memory |
| none | `alloc.provenance` | A pointer stays inside the memory that it was made for | An array can end inside another one |
| none | `alloc.entry` | The caller gives each array argument memory of its own | An array argument can overlap with other data |

What this means for you:

* Only the claim `source-to-casm-honest` needs `honest_placement`. Most programs without a gas counter
  can get only this claim and not `source-to-casm`. The claims from Sierra to CASM do not need it: they hold for every placement that a
  verifier accepts. A proof that the packed run gives the same result as the honest one is still missing.
* `hc certify` prints `allocation` for programs that make arrays or boxes, and a panic also makes an array. The theorem behind
  `sierra-to-casm` does **not** need it: overlapping memory cannot change a value that the program returns from an
  array or a box, because memory never changes during a run.
* You need it if you conclude more than the claim says, for example that two arrays are at different addresses.
* Dictionaries are different. There, a mix-up does change values. See `external_dictionary` above.

## How this list is kept complete

`tools/test_docs.py` fails if a report can print an assumption, or the policy file has one, that no table
on this page names. It does not check the explanations. They need a human review.
