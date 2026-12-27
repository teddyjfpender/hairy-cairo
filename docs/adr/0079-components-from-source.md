# 0079. Read contracts with components from several source files

Accepted for experimental use.

**This is experimental.** The reader of the source is trusted text. Two reviews before the release found eleven sources that it accepted with the class of
another contract. They are repaired, and each is a test now. That the reader agrees with Cairo is tested and not proved, so there can be more. **A positive answer is no defence against
someone who writes the source to deceive you**, because the same person can also choose the class.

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
| `decimals` | A constant that the contract chooses: `Immutable::DECIMALS` from `DefaultConfig`. **Open**, because its trait has no argument |
| `name`, `symbol`, `constructor` | `ByteArray` in storage, calldata and results. Its code has loops, so it needs cut points or a rule of its own. **Open** |
| `upgrade` | `ClassHash`, and `replace_class_syscall` with its result. **Open** |

## Decision

- **A project is a list of files, each with the path of its module.** The user names them (`--module`), and the answer repeats
  each path with the SHA-256 of its file. A path is followed through `mod`, `use` and `pub use`. A step through a declaration
  with an attribute is refused, because `#[cfg(..)]` can remove it. A file that is needed and not given is named.
- **A component keeps surroundings of its own**: the names of its module, and its storage and events. A call puts the
  body of the function in its place as before, but reads it in the surroundings of its own module. So a name never gets the
  meaning that it has in the contract.
- **An impl that a component asks for has a meaning only if there is nothing to search.** Cairo looks for it at every call: in the module of the caller, in the one of the trait and in those of
  the types among its arguments. The first version took the one that the contract has in scope, and a second review found two sources where Cairo takes another one. Now
  all given files together must have exactly one impl of the trait, its only argument is the state, and every function on the way must ask for it too.
  This costs six entry points of OpenZeppelin that the first version accepted.
- **The same holds for a type.** A dispatcher is refused if the module of its interface has an impl that the reader does not know, also if nothing calls it: a `Hash` there changes the key of a map.
- **An element of a tuple is read when the tuple is used**, as the evaluator of [chapter 20](../spec/20-cairo-source-semantics.md) says. The first version read it at once.
- **A body that the parser cannot read stays in the tree as text.** The tree still has all tokens of the file. The braces in the text must
  fit, so it cannot hide the next declaration. Who uses the function is refused, with the reason.
- **One rule for names.** Every text is read with the names of the module where it stands, and all readers get them from one place, `Scope`.
  A module that gives a name another meaning is refused: by a declaration, a generic parameter, or an import that is not the name's own path. The first version
  checked this separately at each place and forgot some: aliases of functions, and names in interfaces, events and constants. A review found seven
  sources that were accepted with the class of another contract. [24.8.3](../spec/24-source-to-sierra.md#2483-how-it-works) has the rule.
- **A file stands only where its parent says `mod x;`.** So it cannot take the place of a module that is written in the parent. This needs more files:
  each package from its root to the module.

The checker does not change, with one exception: it now sees that a path is impossible if a word is zero by one fact and not zero by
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

## Alternatives

- Merge the components into the contract as text and read the result. Names would have to be changed, and one missed
  name would give a wrong meaning.
- Read what the plugin of the compiler generates. That is an output of the compiler, and we want to check the compiler.
- Read whole packages. Most files are not needed, and one construct outside the grammar would refuse them all.

## Consequences

`transfer`, `approve` and `transfer_from` of the pinned class of `ERC20Upgradeable` are covered from its Cairo source to CASM. So are most
entry points of the example contracts with components. [24.8.4](../spec/24-source-to-sierra.md#2484-measurements) has the numbers.

Two components of one contract that use each other (`get_dep_component!`) are not read.
