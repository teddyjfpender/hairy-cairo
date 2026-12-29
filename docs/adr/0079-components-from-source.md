# 0079. Read contracts with components from several source files

Accepted for experimental use.

**This is experimental.** The reader of the source is trusted text. Four reviews before the release found thirteen sources that it accepted with the class of
another contract, and we found two more while we repaired the last two. The fourth review found a way round the tool that makes the cross-check. They are repaired, and each is a test now. That the reader agrees with Cairo is tested and not proved, so there can be more. **A positive answer is no defence against
someone who writes the source to deceive you**, because the same person can also choose the class. The cross-check with the official compiler (below) is
meant for mistakes of the reader. It is no defence against such a person either.

## Context

`hc-check contract-source` ([section 24.8](../spec/24-source-to-sierra.md#248-entry-points-of-contracts)) read one file. Real contracts
are put together from components of other packages. The contract that we want is `ERC20Upgradeable` of OpenZeppelin Contracts
for Cairo 4.0.1, and first its functions `transfer`, `approve` and `transfer_from`.

This is what its sources use and the reader did not know. The order is by what each part unlocks.

| Needed for | Construct |
| --- | --- |
| Everything | Several files and packages: `mod x;`, `pub use`, `use .. as`, nested groups, `crate::` |
| | `#[starknet::component]`, `component!`, `#[substorage(v0)]`, `ComponentState<TContractState>` |
| | `#[embeddable_as(..)]`, and an impl alias with `#[abi(embed_v0)]` |
| | Generic impls with conditions: `+HasComponent<..>`, `impl Hooks: ERC20HooksTrait<..>` |
| | Bodies outside the fragment next to the ones that are needed, such as `ERC20Permit` |
| `transfer` | One impl that calls another: `ERC20::transfer(ref self, ..)`. `starknet::get_caller_address()` by its path |
| | Hooks: a trait with default bodies, and `ERC20HooksEmptyImpl`, which the contract imports |
| | Constants: `Errors::TRANSFER_TO_ZERO`. A variable `let zero_address = Zero::zero();` whose type comes later |
| | `#[flat]` on the events of a component |
| `approve` | Nothing more |
| `transfer_from` | `Bounded::MAX` |
| `decimals` | A constant that the contract chooses: `Immutable::DECIMALS` from `DefaultConfig`, whose trait has no argument |
| The owner | The condition `+Drop<TContractState>` |
| `name`, `symbol`, `constructor` | `ByteArray` in storage, calldata and results. Its code has loops, so it needs cut points or a rule of its own. **Open** |
| `upgrade` | `ClassHash`, and `replace_class_syscall` with its result, and a method of a component with the name of an entry point |

## Decision

- **A project is a list of files, each with the path of its module.** The user names them (`--module`), and the answer repeats
  each path with the SHA-256 of its file. A path is followed through `mod`, `use` and `pub use`. A file that is needed and not given is named.
- **There is one way from a module to a module inside it**, `Project.step`. Exactly one declaration of the parent may have the name, and it must be a module without an
  attribute, because `#[cfg(..)]` can remove it. The first versions followed a path in three places with rules of their own. Each review found a place where the rule was
  missing, the third one for modules that a path reaches through `super`.
- **A component keeps surroundings of its own**: the names of its module, and its storage and events. A call puts the
  body of the function in its place as before, but reads it in the surroundings of its own module. So a name never gets the
  meaning that it has in the contract.
- **An impl that a component asks for has a meaning only if there is nothing to search.** Cairo looks for it at every call: in the module of the caller, in the one of the trait and in those of
  the types among its arguments. The first version took the one that the contract has in scope, and a second review found two sources where Cairo takes another one. Now
  all given files together must have exactly one impl of the trait, its only argument is the state, and every function on the way must ask for it too.
  This cost six entry points of OpenZeppelin that the first version accepted.
- **Two more searches have one answer**, and the six are back with a rule for each. `Drop` has no functions, so its impl changes no run: `+Drop<TContractState>` is left out if no given file has an impl of `Drop` or `Destruct`.
  A trait of constants without arguments has no other modules to search than the ones that are given, so the rule for hooks holds for it.
- **New declarations are written in the old form before they are read** (`Rewrite`). The state becomes the argument of a trait of constants, and a new class becomes a write to a storage variable that no program can name,
  which is turned back into the system call at the end. So `Unit` and what is proved about it did not change. The price is a second place to review, with conditions of its own.
- **The same holds for a type.** A dispatcher is refused if the module of its interface has an impl that the reader does not know, also if nothing calls it: a `Hash` there changes the key of a map.
- **An element of a tuple is read when the tuple is used**, as the evaluator of [chapter 20](../spec/20-cairo-source-semantics.md) says. The first version read it at once.
- **A body that the parser cannot read stays in the tree as text.** The tree still has all tokens of the file. The braces in the text must
  fit, so it cannot hide the next declaration. Who uses the function is refused, with the reason.
- **One rule for names.** Every text is read with the names of the module where it stands, and all readers get them from one place, `Scope`.
  A module that gives a name another meaning is refused: by a declaration, a generic parameter, or an import that is not the name's own path. The first version
  checked this separately at each place and forgot some: aliases of functions, and names in interfaces, events and constants. A review found seven
  sources that were accepted with the class of another contract. [24.8.3](../spec/24-source-to-sierra.md#2483-how-it-works) has the rule.
- **A file stands only where its parent says `mod x;`.** The parent is the one that `Project.step` reaches from the root of the package. So a file cannot take the place of a module that is written in
  its parent, also if a second parent of the same name is removed by an attribute. This needs more files: each package from its root to the module.
- **What follows a choice gets one type.** The reader reads the text behind an `if` once for each branch. The first versions gave each reading the type of its own branch, so in
  `let fee = if a { self.fee.read() } else { 3 };` the 3 became a `felt252`. Now both branches get one common type first (`joined`), and text that no run reaches is read too, because Cairo
  takes types from it.
- **A `return` in a field of a struct is refused if another field follows.** The reader does not say in which order the fields then end. The random search led to this rule.

The checker of the walk does not change, with one exception: it now sees that a path is impossible if a word is zero by one fact and not zero by
another. This is proved like the other facts.

## What is trusted and what is checked

The meaning of these declarations is trusted text: `Project` and `Unit` in `spec/HairyCairoSpec/Contract`. We looked for more that
could be checked. Everything that these modules say ends in the system calls and results of an entry point, and those are
compared with the class. An honest class shows a wrong storage address, selector, hook or constant at the comparison. **That does not help against
someone who supplies both the source and the class.** They can find a source that the reader misunderstands, and give the class of what it
understood. So a mistake of the reader about the meaning of a source is a wrong acceptance, and the reader must refuse everything that it does not know for certain. The lists of
attributes and declarations are closed, and so is the list of names with a meaning. `make test-contract-source` gives each of these names another meaning at
each place, compiles the result with the official compiler, and requires that the reader does not take it for the plain contract. It also makes random contracts and compares each with its own class. A
source that the reader misunderstands is then normally refused, and [24.8.4](../spec/24-source-to-sierra.md#2484-measurements) says which mistakes this finds and which it cannot find.

That a source is valid Cairo is assumed. The reader does not check types or traits like the compiler.

## The cross-check with the official compiler

A mistake of the reader gives the source another meaning than Cairo does. The class that the official compiler makes from the same files has Cairo's meaning, so it is refused.
We gave these sources to old versions of the reader (two of them in another form, which that version could read). Each was accepted with the class of another contract, and **each was refused with the class that the
official compiler makes from the source itself**. This is no accident.
An accepted class is proved to do what the reader understood, so a misread source can only be accepted if the official class does the same as the misreading.

So `hc-check contract-source` takes a second class (`--official`). **An entry point is then accepted only if both classes are accepted for it.** `Link.crossed` proves that both do the same
`Act`, up to the gas. `Verdict.crossed_only_refuses` proves that the cross-check never accepts more. [`tools/cross_check_contract.py`](../../tools/cross_check_contract.py)
compiles exactly the given files and asks for it.

- With the cross-check, the answer rests on the official compiler for the meaning of the source, and no longer on our reader alone. That is less than what we want in the end, a check that needs
  no compiler. It is another trusted program in the place of a small text, and we use it as a second opinion.
- `cross_check` in the answer says whether it ran. Without it the answer says that the meaning rests on our reader alone.
- `hc-check` runs no compiler. It cannot check that the second class comes from the official compiler, from these files, or with the right edition and settings. Whoever calls it says so, and
  the tool does it. The build has the `cfg` that Scarb 2.22.0 sets for a contract, `target: "starknet-contract"`, and no features. It has one edition for all packages, and the corelib has to be
  the pinned one. `cross_check.build` says all this. A package that is built in another way needs a build of its own.
- Each file stands at the place of its module, and two modules never share a file. In the first version a later file could take the place of the contract: a package with the name that `crate` got, and a module `lib`. The fourth review
  found this. Such paths are an error now, and the digests of the files are compared after the build.
- The contract is found by its path, so a file can have several.
- Without `--require-cross-check` a source that the compiler does not take gives an answer without a cross-check, and the exit code can be 0. For a source from somebody else, use that option.
- It needs all files of every package. The 25 files of OpenZeppelin are not enough to compile them, so there it does not run.
- It does not help if the compiler itself has a mistake, or if the class of the compiler and the misreading do the same.

A command of `hc` that builds a contract and makes the cross-check without a Python tool is open.

## Alternatives

- Merge the components into the contract as text and read the result. Names would have to be changed, and one missed
  name would give a wrong meaning.
- Read what the plugin of the compiler generates. That is an output of the compiler, and we want to check the compiler.
- Read whole packages. Most files are not needed, and one construct outside the grammar would refuse them all.

## Consequences

`transfer`, `approve` and `transfer_from` of the pinned class of `ERC20Upgradeable` are covered from its Cairo source to CASM. So are most
entry points of the example contracts with components. [24.8.4](../spec/24-source-to-sierra.md#2484-measurements) has the numbers.

Two components of one contract that use each other (`get_dep_component!`) are not read.
