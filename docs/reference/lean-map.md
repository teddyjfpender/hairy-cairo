# Map of the Lean code

This page is for people who read or change the Lean code. It says what each folder is for, which theorems matter in it,
and which command uses them. To use a theorem in a project of your own, see
[Use the theorems in your own Lean project](../guide/lean-project.md). To change a proof, see [Work on the proofs](proofs.md).

There are two packages:

- [`spec/`](../../spec/README.md) says what Cairo, Sierra, CASM and Starknet mean, and proves facts about that. It
  imports nothing but Lean.
- [`checker/`](../../checker/README.md) reads files, decides, and proves what a "yes" means. It makes the program
  `hc-check`, which `hc certify` starts. It imports `spec/` and nothing else.

`tools/check_lean_map.py` checks this page: every folder is here, every theorem exists in the file that the page links,
and a folder that is named under "Rests on" is really imported. It cannot check the sentences.

## Read this to trust a result

Lean checks the proofs. You do not have to read them. You have to read what a theorem **says**, the definitions that it
uses, and the programs that no theorem covers. For the claim `sierra-to-casm` read in this order:

1. The statement: `CheckSoundFor` in [Kernel.lean](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean), and the text
   above it. The theorem is `HairyCairoChecker.V1.check_sound`.
2. The machine: `Step` in [Step.lean](../../spec/HairyCairoSpec/Casm/Step.lean), `Loaded` in
   [Memory.lean](../../spec/HairyCairoSpec/Casm/Memory.lean) and the encoding in
   [Instruction.lean](../../spec/HairyCairoSpec/Casm/Instruction.lean).
3. The meaning of a Sierra program: `Returns` and `IllTyped` in
   [Soundness.lean](../../spec/HairyCairoSpec/Refine/Soundness.lean).
4. The meaning of the operations that your program uses. `LibfuncSem` in
   [Libfunc.lean](../../spec/HairyCairoSpec/Sierra/Libfunc.lean) explains the format, and
   [Sierra/Libfuncs](../../spec/HairyCairoSpec/Sierra/Libfuncs) has one relation for each operation.
5. What no theorem covers: the readers of the files in
   [Json.lean](../../checker/HairyCairoChecker/SierraCasm/Json.lean),
   [Sierra.lean](../../checker/HairyCairoChecker/SierraCasm/Sierra.lean) and
   [Casm.lean](../../checker/HairyCairoChecker/SierraCasm/Casm.lean), and [Main.lean](../../checker/Main.lean).
6. The premises that remain: [Assumptions](../assumptions.md) in short, and
   [chapter 2](../spec/02-trust-base.md#24-assumptions-that-remain) in full.

Another claim adds its own statement. Read it after steps 1 to 4:

| Claim | Theorem | Read also |
| --- | --- | --- |
| `lowered-to-sierra` | `HairyCairoChecker.LirSierra.backward` | [Lir.lean](../../spec/HairyCairoSpec/Core/Lir.lean) |
| `typed`, `typed-family`, with gas | `HairyCairoChecker.V1.Semantic.Accepted.sound` | the premises in [Automatic typing](../spec/automatic-typing.md) |
| `typed`, without gas | `HairyCairoChecker.V1.Automatic.check_sound` | the same page |
| `typed-family`, without gas | `HairyCairoChecker.V1.AutomaticOutcome.check_sound` | the same page |
| `safe-typing` | `HairyCairoChecker.V1.AutomaticSafe.sound` | the same page |
| `source-to-sierra` | `HairyCairoChecker.V1.SourceSierra.check_sound` | [Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean) and the folder [`Cairo`](#spec-cairo) |
| `finished-calls` | `HairyCairoChecker.V1.Starknet.Certified.within` | [chapter 26](../spec/26-starknet-host.md) |
| `optimized-to-original` | `HairyCairoChecker.Improve.Optimized.Valid.sound` | `Join.Replaces` in [Join.lean](../../checker/HairyCairoChecker/Improve/Join.lean) |

[The list of reviewed files](../../tools/trusted-sources.txt) is longer: it has every file whose definitions count as
trusted, and a comment "To review" for the newer folders. No independent review has taken place yet.

## The package spec

### spec: Casm

[`Casm`](../../spec/HairyCairoSpec/Casm): instructions, their encoding, memory, and one step of the machine.

Rests on: nothing else here. Used by: every claim about CASM.

- `HairyCairoSpec.Casm.Instr.sem_of_step` in [Semantics.lean](../../spec/HairyCairoSpec/Casm/Semantics.lean): a step of the machine on an encoded instruction does what the readable form of the instruction says.
- `HairyCairoSpec.Casm.decode_encode` in [Encoding.lean](../../spec/HairyCairoSpec/Casm/Encoding.lean): decoding undoes encoding, for every well-formed instruction.

### spec: Sierra

[`Sierra`](../../spec/HairyCairoSpec/Sierra): Sierra programs, sizes of types, and the meaning of each operation in `Sierra/Libfuncs`. These are mostly definitions: read them, because the theorems speak about them.

Rests on: `Casm`. Used by: every claim about Sierra.

- `HairyCairoSpec.Sierra.Dictionary.Replay.complete` in [Replay.lean](../../spec/HairyCairoSpec/Sierra/Dictionary/Replay.lean): a checked replay of dictionary accesses, in another order, is a correct history.

### spec: Refine

[`Refine`](../../spec/HairyCairoSpec/Refine): the proofs that the CASM of an operation does what its Sierra meaning says (`Refine/Libfuncs`), and how they combine to whole programs. By far the largest folder.

Rests on: `Casm`, `Sierra`, `Math`. Used by: `sierra-to-casm`, `typed`, `typed-family`.

- `HairyCairoSpec.Refine.Annot.sound` in [Soundness.lean](../../spec/HairyCairoSpec/Refine/Soundness.lean): whole programs without calls.
- `HairyCairoSpec.Refine.Annot.soundC` in [Calls.lean](../../spec/HairyCairoSpec/Refine/Calls.lean): whole programs with calls and recursion.
- `HairyCairoSpec.Refine.Follow.implements` in [Follow.lean](../../spec/HairyCairoSpec/Refine/Follow.lean): a proof that follows the code of an operation path by path is enough for one operation.
- `HairyCairoSpec.Refine.Squash.dict_squash_correct` in [Arena.lean](../../spec/HairyCairoSpec/Refine/Squash/Arena.lean): the code that closes a dictionary, in `Refine/Squash`.

### spec: Math

[`Math`](../../spec/HairyCairoSpec/Math): laws of integers for single operations, without field elements or machine code.

Rests on: nothing else here. Used by: `Refine`, and the arithmetic reports of `hc-check`.

- `HairyCairoSpec.Math.Unsigned.add_spec` in [Unsigned.lean](../../spec/HairyCairoSpec/Math/Unsigned.lean): addition with overflow.
- `HairyCairoSpec.Math.Unsigned.divmod_iff` in [Unsigned.lean](../../spec/HairyCairoSpec/Math/Unsigned.lean): quotient and remainder, and that there is only one pair.

### spec: Gas

[`Gas`](../../spec/HairyCairoSpec/Gas): what the gas counter of a run says about its cost.

Rests on: `Sierra`, `Refine`. Used by: the gas receipt of `sierra-casm-complete`, and `hc bound`.

- `HairyCairoSpec.Gas.Sound.costed` in [Ledger.lean](../../spec/HairyCairoSpec/Gas/Ledger.lean): a run that returns has paid for its modelled cost.
- `HairyCairoSpec.Gas.Sound.limit` in [Limit.lean](../../spec/HairyCairoSpec/Gas/Limit.lean): a checked table of limits is an upper bound, given how often each loop repeats.

### spec: Cost

[`Cost`](../../spec/HairyCairoSpec/Cost): resources and tables of estimated costs. Definitions only.

Rests on: nothing else here. Used by: no other Lean file.

### spec: Core

[`Core`](../../spec/HairyCairoSpec/Core): the blocks of the Lowered form after placement, and a small typed language.

Rests on: `Refine`, `Sierra`. Used by: `lowered-to-sierra`.

- `HairyCairoSpec.Core.Lowered.sound` in [Lower.lean](../../spec/HairyCairoSpec/Core/Lower.lean): a checked straight path of the small language gives the same result in Sierra.

### spec: Source

[`Source`](../../spec/HairyCairoSpec/Source): the general statement "this translation preserves that meaning", and models of a few exact source files.

Rests on: `Math`, `Sierra`. Used by: `source-to-casm-exact`.

- `HairyCairoSpec.Source.Preserves.trans` in [Contract.lean](../../spec/HairyCairoSpec/Source/Contract.lean): two translations that preserve the meaning do so together.

### spec: Cairo

[`Cairo`](../../spec/HairyCairoSpec/Cairo): the meaning of a part of Cairo, and a reader from the bytes of a file.

Rests on: `Source`, `Math`. Used by: `source-to-sierra`, `source-to-casm`.

- `HairyCairoSpec.Cairo.read_sound` in [Reader.lean](../../spec/HairyCairoSpec/Cairo/Reader.lean): an accepted file is the text of the program that was read.
- `HairyCairoSpec.Cairo.Behaves.unique` in [Meaning.lean](../../spec/HairyCairoSpec/Cairo/Meaning.lean): a call has at most one result.

### spec: SourceSierra

[`SourceSierra`](../../spec/HairyCairoSpec/SourceSierra): runs of a Cairo program on symbols instead of numbers.

Rests on: `Cairo`, `Refine`. Used by: `source-to-sierra`.

- `HairyCairoSpec.SourceSierra.canonical_sound` in [Search.lean](../../spec/HairyCairoSpec/SourceSierra/Search.lean): if the search says that a term is a canonical number, it is one.

### spec: Contract

[`Contract`](../../spec/HairyCairoSpec/Contract): what an entry point of a contract means, from its Cairo files. Mostly definitions.

Rests on: `Cairo`, `Starknet`. Used by: `hc-check contract-source`.

- `HairyCairoSpec.Contract.readContract_sound` in [Reader.lean](../../spec/HairyCairoSpec/Contract/Reader.lean): an accepted contract is the text that was elaborated.

### spec: Calls

[`Calls`](../../spec/HairyCairoSpec/Calls): a finished call as a record, properties of it, and what the OpenZeppelin ERC20 does. It imports no other folder, so start here if you only want to state a property.

Rests on: nothing else here. Used by: [properties of a contract](../guide/properties.md).

- `HairyCairoSpec.Calls.Erc20.transfer_writes` in [Erc20.lean](../../spec/HairyCairoSpec/Calls/Erc20.lean): which storage a `transfer` can write.

### spec: Starknet

[`Starknet`](../../spec/HairyCairoSpec/Starknet): a model of Starknet: storage, events, calls and failure.

Rests on: `Sierra`, `EndToEnd`. Used by: `finished-calls`.

- `HairyCairoSpec.Starknet.rollback` in [Laws.lean](../../spec/HairyCairoSpec/Starknet/Laws.lean): a call that fails leaves the state as it was.
- `HairyCairoSpec.Starknet.linked` in [Link.lean](../../spec/HairyCairoSpec/Starknet/Link.lean): certified classes that call each other can be combined.

### spec: Host

[`Host`](../../spec/HairyCairoSpec/Host): small models of token batches, payments and a pool. They are examples for tests.

Rests on: `Source`. Used by: tests and research. No claim of `hc certify` uses it.

- `HairyCairoSpec.Host.Contract.Verified.history` in [Contract.lean](../../spec/HairyCairoSpec/Host/Contract.lean): a law that each call keeps holds along every history.

### spec: EndToEnd

[`EndToEnd`](../../spec/HairyCairoSpec/EndToEnd): what "from the source to the machine" means, and when a run of the prover is a run of typed cells.

Rests on: `Casm`, `Refine`. Used by: `source-to-casm`, `finished-calls`.

- `HairyCairoSpec.EndToEnd.EndToEnd.compose` in [Statement.lean](../../spec/HairyCairoSpec/EndToEnd/Statement.lean): two such results combine to one.
- `HairyCairoSpec.EndToEnd.Accepts.realizable` in [CellsSound.lean](../../spec/HairyCairoSpec/EndToEnd/CellsSound.lean): every accepted run of a checked program is a run of typed cells.

### spec: Air

[`Air`](../../spec/HairyCairoSpec/Air): a model of one step over field elements, as the proof system sees it. It is written from cited sources, and people have to compare it with them.

Rests on: `Casm`, `EndToEnd`. Used by: the argument in [chapter 19](../spec/19-end-to-end.md).

- `HairyCairoSpec.Air.RunS.to_casm` in [Run.lean](../../spec/HairyCairoSpec/Air/Run.lean): an allowed run is a run of the machine in `Casm`, under a condition on addresses.
- `HairyCairoSpec.Air.Layout.covers` in [Code.lean](../../spec/HairyCairoSpec/Air/Code.lean): the same for checked code.

### spec: Simulation

[`Simulation`](../../spec/HairyCairoSpec/Simulation): a library for "each step here has steps there".

Rests on: `Sierra`, `Casm`. Used by: `Target`, `Matching` and `Improve`.

- `HairyCairoSpec.Simulation.preserves` in [Pass.lean](../../spec/HairyCairoSpec/Simulation/Pass.lean): a simulation with an ending gives `Preserves`.
- `HairyCairoSpec.Simulation.Relocate.relocated` in [RelocateSound.lean](../../spec/HairyCairoSpec/Simulation/RelocateSound.lean): code that was only moved keeps its meaning.

### spec: Target

[`Target`](../../spec/HairyCairoSpec/Target): Sierra and CASM as levels of the general statement, and an honest prover that fills in the hints.

Rests on: `Refine`, `EndToEnd`, `Simulation`. Used by: `source-to-casm`.

- `HairyCairoSpec.Target.endToEnd` in [EndToEnd.lean](../../spec/HairyCairoSpec/Target/EndToEnd.lean): preservation on every memory gives the end-to-end statement.

### spec: Improve

[`Improve`](../../spec/HairyCairoSpec/Improve): when a program is never dearer than another one.

Rests on: `Sierra`, `Refine`, `Simulation`. Used by: `optimized-to-original`, `hc optimize`.

- `HairyCairoSpec.Improve.accepted_alike` in [Alike.lean](../../spec/HairyCairoSpec/Improve/Alike.lean): an accepted graph means the same behaviour.
- `HairyCairoSpec.Improve.Cheaper.carry` in [Carry.lean](../../spec/HairyCairoSpec/Improve/Carry.lean): a property of the old program holds for the new one, up to where the old one lacks gas.

### spec: Same

[`Same`](../../spec/HairyCairoSpec/Same): when two programs behave the same.

Rests on: `Improve`. Used by: `hc same`.

- `HairyCairoSpec.Same.accepted` in [GraphSound.lean](../../spec/HairyCairoSpec/Same/GraphSound.lean): an accepted graph means the same behaviour, with an option not to look at the data of a panic.

### spec: Trust

[`Trust`](../../spec/HairyCairoSpec/Trust): the assumptions about the virtual machine, its builtins and the Starknet OS, each with a name.

Rests on: `Refine`, `Sierra`, `Gas`. Used by: `--assume`, `hc-check qualify`.

- `HairyCairoSpec.Trust.contracts_of_valid` in [Qualify.lean](../../spec/HairyCairoSpec/Trust/Qualify.lean): a valid builtin segment satisfies the contract of its builtin.
- `HairyCairoSpec.Trust.OsChain.own_cells` in [OsChain.lean](../../spec/HairyCairoSpec/Trust/OsChain.lean): cells in the part of the OS are range-checked, in the model.
- `HairyCairoSpec.Trust.TaskChecks.task_range` in [OsTasks.lean](../../spec/HairyCairoSpec/Trust/OsTasks.lean): range checks for one bootloader task, given the outer checks.
- `HairyCairoSpec.Trust.OsBatch.whole` in [OsBatch.lean](../../spec/HairyCairoSpec/Trust/OsBatch.lean): the whole-segment batch premise from a concrete sparse modular check and an agreeing memory.
- `HairyCairoSpec.Trust.OsInvocation.dispatch` in [OsInvocation.lean](../../spec/HairyCairoSpec/Trust/OsInvocation.lean): a compiled Cairo 1 call from input selection through both frames and the complete pointer update.
- [OsTrace.lean](../../checker/HairyCairoChecker/Starknet/OsTrace.lean) checks every VM transition and extracts contiguous runs from the same memory.
- [OsObserved.lean](../../checker/HairyCairoChecker/Starknet/OsObserved.lean) recovers call frames and discharges pointer rules on the sparse trace memory.
- `HairyCairoSpec.Trust.OsNames.ports_agree` in [OsNames.lean](../../spec/HairyCairoSpec/Trust/OsNames.lean): the ABI port premise from the named selections and the actual class slot.
- `HairyCairoSpec.Trust.OsSelect.update` in [OsSelect.lean](../../spec/HairyCairoSpec/Trust/OsSelect.lean): ordered return subset selection and the full compiled update.
- `HairyCairoSpec.Trust.OsTaskRange.task_range` in [OsTaskRange.lean](../../spec/HairyCairoSpec/Trust/OsTaskRange.lean): a direct task interval from the public segment, loader frames, 11 checks per task and the bit check.
- `HairyCairoSpec.Trust.OsComposition.range_chain` in [OsComposition.lean](../../spec/HairyCairoSpec/Trust/OsComposition.lean): the OS range chain from an ordered schedule of executed updates and the closing frame.
- `HairyCairoSpec.Trust.OsValidateFrame.entry` in [OsValidateFrame.lean](../../spec/HairyCairoSpec/Trust/OsValidateFrame.lean): the Cairo 1 entry frame and jump from the OS.
- `HairyCairoSpec.Trust.OsLoader.additional` in [OsLoader.lean](../../spec/HairyCairoSpec/Trust/OsLoader.lean): the 64-bit split check from the registered bootloader instructions.
- `HairyCairoSpec.Trust.OsValidate.update` in [OsValidate.lean](../../spec/HairyCairoSpec/Trust/OsValidate.lean): derive ten pointer equations and the updated range-check cursor from the update and validator code.
- `HairyCairoSpec.Trust.OsExit.exit_sound` in [OsExit.lean](../../spec/HairyCairoSpec/Trust/OsExit.lean): O6 from the compiled closing code, given a run through that code.

### spec: Opt

[`Opt`](../../spec/HairyCairoSpec/Opt): facts of arithmetic and of loops behind the rewrites of the optimizer.

Rests on: `Refine`, `Casm`, `Sierra`. Used by: the checks in `checker/HairyCairoChecker/Opt`.

- `HairyCairoSpec.Opt.PaidTail.equivalent` in [PaidTail.lean](../../spec/HairyCairoSpec/Opt/PaidTail.lean): a paid recursive call can become a loop.
- `HairyCairoSpec.Opt.SecondOrder.linear_sound` in [SecondOrder.lean](../../spec/HairyCairoSpec/Opt/SecondOrder.lean): a recurrence with two recursive calls can become a loop.

### spec: Verify

[`Verify`](../../spec/HairyCairoSpec/Verify): the public Falcon-512 signature check of OpenZeppelin, compared with its definition.

Rests on: `Opt`. Used by: research and `bench/contracts`. No claim of `hc certify` uses it.

- `HairyCairoSpec.Verify.Falcon.Public.submission` in [FalconPublic.lean](../../spec/HairyCairoSpec/Verify/FalconPublic.lean): the packed computation accepts exactly the signatures of the definition.

## The package checker

### checker: SierraCasm

[`SierraCasm`](../../checker/HairyCairoChecker/SierraCasm): the check of CASM against Sierra: readers, layout, the kernel, and automatic typing.

Rests on: `Trust`, `Gas`. Used by: `sierra-to-casm`, `typed`, `typed-family`, `safe-typing`.

- `HairyCairoChecker.V1.check_sound` in [Kernel.lean](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean): what a complete certificate means.
- `HairyCairoChecker.V1.check_rc` in [RcSound.lean](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean): the premise about range checks follows from the rule of the range-check builtin, if the run is shorter than 2^64 steps.
- `HairyCairoChecker.V1.Semantic.Accepted.sound` in [Semantic.lean](../../checker/HairyCairoChecker/SierraCasm/Semantic.lean): the same without the exception for wrong types, for arguments of the right types.

### checker: LirSierra

[`LirSierra`](../../checker/HairyCairoChecker/LirSierra): the check of Sierra against the Lowered blocks.

Rests on: `SierraCasm`, `Core`. Used by: `lowered-to-sierra`.

- `HairyCairoChecker.LirSierra.backward` in [LirSierra.lean](../../checker/HairyCairoChecker/LirSierra.lean): each run of the checked Sierra has a run of the Lowered blocks with the same result.

### checker: SourceSierra

[`SourceSierra`](../../checker/HairyCairoChecker/SourceSierra): the check of Sierra against the bytes of a Cairo file. `Fees` and `Transfer` are for one form of a transfer each.

Rests on: `Cairo`, `SourceSierra`, `Target`. Used by: `source-to-sierra`, `source-to-casm`.

- `HairyCairoChecker.V1.SourceSierra.check_sound` in [Check.lean](../../checker/HairyCairoChecker/SourceSierra/Check.lean): from the source to Sierra.
- `HairyCairoChecker.V1.SourceSierra.Whole.exact` in [Whole.lean](../../checker/HairyCairoChecker/SourceSierra/Whole.lean): from the source to CASM without gas, for a program whose types have no panic: each call has a run, and each run has the result of the source.
- `HairyCairoChecker.V1.SourceSierra.WholeMetered.soundOnly` in [WholeMetered.lean](../../checker/HairyCairoChecker/SourceSierra/WholeMetered.lean): from the source to CASM with gas: a finished run shows a result of the source. It does not say that a run exists.

### checker: Source

[`Source`](../../checker/HairyCairoChecker/Source): checks for a few exact files and simple forms.

Rests on: `Source`, `SierraCasm`, `Math`. Used by: `source-to-casm-exact`.

- `HairyCairoChecker.Source.Invocations.sound` in [Invocations.lean](../../checker/HairyCairoChecker/Source/Invocations.lean): every call in the program is covered.
- `HairyCairoChecker.Source.AddTranslation.Verified.preserves` in [AddTranslation.lean](../../checker/HairyCairoChecker/Source/AddTranslation.lean): an addition from the source to CASM.

### checker: Contract

[`Contract`](../../checker/HairyCairoChecker/Contract): the comparison of entry points in Cairo with a compiled class.

Rests on: `Contract`, `Starknet`, `Calls`. Used by: `hc-check contract-source`. `hc certify` does not run it.

- `HairyCairoChecker.V1.Contract.follows` in [Claim.lean](../../checker/HairyCairoChecker/Contract/Claim.lean): a finished call of the class is a call of the source.
- `HairyCairoChecker.V1.Contract.Link.carry` in [Calls.lean](../../checker/HairyCairoChecker/Contract/Calls.lean): a property of the source holds for the finished calls of an accepted entry point.
- `HairyCairoChecker.V1.Contract.OpenZeppelin.summarized` in [OpenZeppelin.lean](../../checker/HairyCairoChecker/Contract/OpenZeppelin.lean): the entry points of the ERC20 follow the summary in `Calls`.

### checker: Starknet

[`Starknet`](../../checker/HairyCairoChecker/Starknet): finished calls of a compiled class.

Rests on: `SierraCasm`, `Starknet`, `Target`. Used by: `finished-calls`.

- `HairyCairoChecker.V1.Starknet.Certified.within` in [Sound.lean](../../checker/HairyCairoChecker/Starknet/Sound.lean): a finished call at an accepted entry point is a run of its Sierra program.
- `HairyCairoChecker.V1.Starknet.Certified.sound_in_chain` in [OsCalls.lean](../../checker/HairyCairoChecker/Starknet/OsCalls.lean): the same, with conditions on the OS instead of premises about builtins.

### checker: Target

[`Target`](../../checker/HairyCairoChecker/Target): every accepted run of an artifact, on any memory.

Rests on: `Target`, `SierraCasm`, `Matching`. Used by: `source-to-casm`.

- `HairyCairoChecker.V1.Target.first_return` in [Contain.lean](../../checker/HairyCairoChecker/Target/Contain.lean): a run cannot leave the code before its first return.
- `HairyCairoChecker.V1.Target.Contained.backend` in [Contain.lean](../../checker/HairyCairoChecker/Target/Contain.lean): so every accepted run is one that `check_sound` speaks about.

### checker: EndToEnd

[`EndToEnd`](../../checker/HairyCairoChecker/EndToEnd): complete examples from a source file to the machine.

Rests on: `EndToEnd`, `Source`. Used by: `Target`, and tests.

- `HairyCairoChecker.EndToEnd.Addition.endToEnd` in [Addition.lean](../../checker/HairyCairoChecker/EndToEnd/Addition.lean): one addition, from its bytes to the machine.

### checker: Matching

[`Matching`](../../checker/HairyCairoChecker/Matching): the Lowered blocks through the library `Simulation`.

Rests on: `Simulation`, `SierraCasm`. Used by: `Target` and `Improve`. No receipt names it.

- `HairyCairoChecker.Matching.Certified.preserves` in [Accepted.lean](../../checker/HairyCairoChecker/Matching/Accepted.lean): a certified program preserves its blocks at every typed call.

### checker: Improve

[`Improve`](../../checker/HairyCairoChecker/Improve): the check that new Sierra is never dearer, and what follows for its CASM.

Rests on: `Improve`, `SierraCasm`, `Gas`. Used by: `optimized-to-original`, `hc optimize --contract`.

- `HairyCairoChecker.Improve.improves_sound` in [Verdict.lean](../../checker/HairyCairoChecker/Improve/Verdict.lean): the new Sierra does the same for no more gas, up to where the old one runs out.
- `HairyCairoChecker.Improve.Optimized.Valid.sound` in [Optimized.lean](../../checker/HairyCairoChecker/Improve/Optimized.lean): the same for the CASM of the new program.
- `HairyCairoChecker.Improve.Optimized.Valid.answers` in [Calls.lean](../../checker/HairyCairoChecker/Improve/Calls.lean): a property of an old entry point holds for the new CASM, by selector.
- `HairyCairoChecker.Improve.OpenZeppelin.transfer_answers` in [Erc20.lean](../../checker/HairyCairoChecker/Improve/OpenZeppelin/Erc20.lean): so the `transfer` of every accepted successor of the ERC20 follows its summary.
- The [path partitions](../../checker/HairyCairoChecker/Improve/OpenZeppelin/Partition.lean) check both sides of each split and recover the same outline test. [Relocation](../../checker/HairyCairoChecker/Improve/OpenZeppelin/Relocate.lean) checks the second selector against the first row by row.

### checker: Same

[`Same`](../../checker/HairyCairoChecker/Same): the check that two functions do the same.

Rests on: `Same`, `Matching`. Used by: `hc same`, `hc-check sierra-same`.

- `HairyCairoChecker.Same.same_sound` in [Verdict.lean](../../checker/HairyCairoChecker/Same/Verdict.lean): at any gas.
- `HairyCairoChecker.Same.same_sound_funded` in [Verdict.lean](../../checker/HairyCairoChecker/Same/Verdict.lean): only as long as gas suffices.

### checker: Gas

[`Gas`](../../checker/HairyCairoChecker/Gas): gas tables, limits and the machine cost of a run.

Rests on: `Gas`, `SierraCasm`. Used by: the gas receipt, `hc bound`.

- `HairyCairoChecker.Gas.Compose.Composed.discharges` in [Compose.lean](../../checker/HairyCairoChecker/Gas/Compose.lean): an accepted gas table gives the premise that the correctness theorem needs.
- `HairyCairoChecker.Gas.Limit.Capped.sound` in [Limit.lean](../../checker/HairyCairoChecker/Gas/Limit.lean): an accepted table of limits is an upper bound for a run that returns.
- `HairyCairoChecker.Gas.Tariff.Tariffed.total` in [Tariff.lean](../../checker/HairyCairoChecker/Gas/Tariff.lean): the gas paid covers steps, range checks and builtins, at the prices in the table.

### checker: Math

[`Math`](../../checker/HairyCairoChecker/Math): reports about the arithmetic of single operations.

Rests on: `Refine`, `SierraCasm`. Used by: `hc-check sierra-casm-math-report` and the operation workbench.

- `HairyCairoChecker.Math.Boolean.check_sound` in [Boolean.lean](../../checker/HairyCairoChecker/Math/Boolean.lean): an accepted report about a Boolean operation is right, and the operation has a run.

### checker: Trust

[`Trust`](../../checker/HairyCairoChecker/Trust): from a named assumption to the premise that a theorem needs.

Rests on: `Trust`, `SierraCasm`. Used by: `--assume`, `hc-check qualify`.

- `HairyCairoChecker.V1.Host.rcTail_iff_programTail` in [Host.lean](../../checker/HairyCairoChecker/Trust/Host.lean): one assumption about the end of the program closes two premises.
- `HairyCairoChecker.V1.Host.guard_lift` in [Host.lean](../../checker/HairyCairoChecker/Trust/Host.lean): system calls can be answered later.

### checker: Opt

[`Opt`](../../checker/HairyCairoChecker/Opt): checks of rewrites on Sierra and CASM. Most of them are programs without a theorem about the whole check, which [Optimizer reference](optimizer.md) says for each rewrite.

Rests on: `Opt`, `SierraCasm`. Used by: `hc optimize`.

- `HairyCairoChecker.Opt.checkLoop_sound` in [Sim.lean](../../checker/HairyCairoChecker/Opt/Sim.lean): two loops that the check accepts mean the same.

### Files beside the folders

- [Registry.lean](../../checker/HairyCairoChecker/Registry.lean) lists the operations with a proof. [Work on the proofs](proofs.md)
  shows how to add one.
- `HairyCairoChecker.Effects.never_asks` in [Effects.lean](../../checker/HairyCairoChecker/Effects.lean): for `hc facts`, a
  system call that is not listed is never made.
- [Optimization.lean](../../checker/HairyCairoChecker/Optimization.lean) reads the record of `hc optimize`.
- The files `Token*.lean` are for tests with one token contract.
