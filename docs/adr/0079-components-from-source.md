# 0079. Read contracts with components from several source files

Accepted for experimental use.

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
| `decimals` | A constant that the contract chooses: `Immutable::DECIMALS` from `DefaultConfig` |
| `name`, `symbol`, `constructor` | `ByteArray` in storage, calldata and results. Its code has loops, so it needs cut points or a rule of its own. **Open** |
| `upgrade` | `ClassHash`, and `replace_class_syscall` with its result. **Open** |

## Decision

- **A project is a list of files, each with the path of its module.** The user names them (`--module`), and the answer repeats
  each path with the SHA-256 of its file. A path is followed through `mod`, `use` and `pub use`. A step through a declaration
  with an attribute is refused, because `#[cfg(..)]` can remove it. A file that is needed and not given is named.
- **A component keeps surroundings of its own**: the names of its module, and its storage and events. A call puts the
  body of the function in its place as before, but reads it in the surroundings of its own module. So a name never gets the
  meaning that it has in the contract.
- **An impl that a component asks for is the only one that the contract has in scope for this trait.** Cairo refuses
  a choice between two. If the reader finds none or two, a use of it is refused.
- **A body that the parser cannot read stays in the tree as text.** The tree still has all tokens of the file. The braces in the text must
  fit, so it cannot hide the next declaration. Who uses the function is refused, with the reason.
- **An import without a meaning here is allowed, and a use of it is refused.** A name with a meaning, such as `Zero` or `Map`, must come from
  its own path. A trait can bring a method with a known name into scope. So each known method asks for its own trait too,
  and then Cairo refuses the other one as ambiguous.

The checker does not change, with one exception: it now sees that a path is impossible if a word is zero by one fact and not zero by
another. This is proved like the other facts.

## What is trusted and what is checked

The meaning of these declarations is trusted text: `Project` and `Unit` in `spec/HairyCairoSpec/Contract`. We looked for more that
could be checked. Everything that these modules say ends in the system calls and results of an entry point, and those are
compared with the class. A wrong storage address, selector, hook or constant is refused at the comparison. So such a
mistake of the reader matters only if the class makes the same one. The other danger is a declaration that the reader passes over in
silence. Therefore the lists of attributes and declarations are closed.

## Alternatives

- Merge the components into the contract as text and read the result. Names would have to be changed, and one missed
  name would give a wrong meaning.
- Read what the plugin of the compiler generates. That is an output of the compiler, and we want to check the compiler.
- Read whole packages. Most files are not needed, and one construct outside the grammar would refuse them all.

## Consequences

`transfer`, `approve` and `transfer_from` of the pinned class of `ERC20Upgradeable` are covered from its Cairo source to CASM. So are most
entry points of the example contracts with components. [24.8.4](../spec/24-source-to-sierra.md#2484-measurements) has the numbers.

Two components of one contract that use each other (`get_dep_component!`) are not read.
