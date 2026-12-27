# What is missing from Cairo source to CASM

`hc certify` can prove that CASM follows its Cairo source for only a few of the 100 test programs
([chapter 24](24-source-to-sierra.md)). The checks stop at the first thing that they cannot follow, so a refusal shows
one reason and hides the others. This page lists all the reasons that we can find, for each program and both gas modes,
and ranks the missing pieces of work by the programs that they finish.

This is a plan, not evidence. Nothing here is a claim about a program. `make conform` checks only that the record and the
tables are up to date.

The tables come from [the record](../../conformance/source-frontier.json). `make source-frontier` measures everything
again and compares it. Add `SOURCE_FRONTIER_ARGS=--write` to replace the record and the tables.

## The three goals

The claims have different strengths, so each one has a ranking of its own, and nothing adds them up.

| Goal | Programs | What it says | What stays open |
| --- | --- | --- | --- |
| With gas | compiled with gas | Every accepted run follows the source, at every placement of memory | For a program with a gas counter: that a run exists, and between the real need and a bound for each gas site, whether the run is out of gas. For one without a counter: the same as in the next row |
| Without gas | compiled without gas | The same | For some programs, that a run exists |
| Without gas, with a run | compiled without gas | The same, and each call has an accepted run at an honest placement of memory | Nothing of the above |

A program that is accepted only because the checker knows its exact file does not count for any goal.

## The order of work

The last three columns count the programs and contracts that have no known reason left after the step.
**They are upper bounds**, for the reasons under [Limits](#limits).

<!-- frontier: order -->
| Step | Work | Pieces | With gas | Without gas | Contracts (of 17) |
| --- | --- | --- | --- | --- | --- |
| 1 | Operations on values | `u256`, `bitwise`, `integers` | 32 | 23 | 0 |
| 2 | The gas gate | `charged`, `token-costs`, `loop-prices` | 35 | 33 | 0 |
| 3 | Arrays and loops over them | `arrays`, `array-arguments`, `for`, `snapshots`, `ref-and-values` | 44 | 42 | 0 |
| 4 | Hashes and dictionaries | `hashes`, `dictionaries` | 55 | 53 | 0 |
| 5 | Types with more parts | `layouts`, `strings`, `fixed-arrays`, `boxes` | 64 | 64 | 0 |
| 6 | Declarations | `modules`, `moves`, `traits`, `generics`, `attributes`, `aliases`, `consts`, `defaults` | 67 | 67 | 0 |
| 7 | Contracts | `syscalls`, `contracts`, `serde`, `curves` | 79 | 79 | 12 |
| 8 | The rest | `bounded`, `circuits`, `closures`, `extern`, `gas`, `options`, `patterns`, `qm31`, `testing` | 100 | 100 | 17 |
<!-- end of frontier -->

Why this order:

1. **Operations on values.** These pieces need no arrays and no loops. Most of this step is done. `bitwise` alone
   finishes three more programs, and the rest are single functions of the corelib.
2. **The gas gate.** With gas it finishes only three more programs, but 47 of the 68 programs that are left after step 1 need
   it. Without gas, 45 of 77 need it, and it finishes ten of them. The gas gate accepts only a few shapes of programs.
   Without gas, a program with a call cycle has no costs at all, so no step to CASM can speak about it.
3. **Arrays and loops over them.** No piece of this group finishes a program alone. More programs need `arrays` than any
   other piece of the source language, and all contracts do, because calldata is an array. `ref-and-values` is here because
   the reader does not keep the order of the parameters, and most contracts have such functions.
4. **Hashes and dictionaries**, then 5. **types with more parts.** They need arrays and the gas gate first.
6. **Declarations** and 7. **contracts.** The test programs need these pieces rarely, and real code needs them always. The
   declarations are work in the reader alone and do not depend on steps 1 to 5, so they can be done at the same time.

The greedy rankings below look only at the test programs. The chosen order differs where a group shares one theorem or
where contracts need a piece. The third goal has one piece of its own, `advice`. We do not plan it here, because without
it every accepted run still follows the source.

An earlier step 1 is done: one claim for programs without a gas counter, compiled with or without gas, at every placement
of memory. It finished every program that the ranking gave as its upper bound
([chapter 24](24-source-to-sierra.md#244-from-the-source-to-the-machine)).

## The pieces

"With gas" and "Without gas" count the test programs that need the piece and do not have the claim. "Steps" says where it
is missing: in the reader of the source (`source`), in the rules from the source to Sierra (`rule`), in the typing gate
(`typing`), in the gas gate or the costs (`gas`), or because the program does not compile in one of the modes (`compiler`).

<!-- frontier: pieces -->
| Piece | What it covers | With gas | Without gas | Steps | Contracts (of 17) |
| --- | --- | --- | --- | --- | --- |
| `arrays` | `Array` and `Span`, `array!` and their methods | 35 | 35 | source 31, rule 32, typing 35 | 17 |
| `array-arguments` | arrays and spans as arguments of a function that the claim speaks about | 30 | 30 | source 18, typing 30 | 17 |
| `snapshots` | snapshots: `@T`, `@x` and `*x` | 23 | 23 | source 21, typing 6 | 14 |
| `loop-prices` | costs for loops and recursion without gas |  | 45 | gas 45 |  |
| `for` | `for` over a range, an array or a span, and iterators | 21 | 21 | source 21, rule 2, typing 2 | 1 |
| `generics` | generic functions and types, and explicit type arguments | 20 | 20 | source 20 | 15 |
| `charged` | more shapes of programs with a gas counter in the gas gate | 33 |  | gas 33 |  |
| `attributes` | attributes other than `derive` and one `inline` | 13 | 13 | source 13 | 12 |
| `hashes` | Pedersen, Poseidon, Keccak, SHA-2 and BLAKE functions and hash states | 13 | 13 | source 12, rule 13, typing 13 | 7 |
| `bitwise` | `&`, `\|` and `^` on integers: the rule from the source, and the types | 12 | 12 | rule 12, typing 12 | 2 |
| `fixed-arrays` | fixed-size arrays | 11 | 11 | source 10, rule 4, typing 4 | 4 |
| `extern` | `extern` declarations, `implicits` and `nopanic` | 11 | 11 | source 11, typing 1 |  |
| `layouts` | more types of arguments, results and panic results in the typing gate | 9 | 11 | typing 11 | 7 |
| `syscalls` | Starknet types and system calls | 9 | 9 | source 9, rule 5, typing 5 | 14 |
| `boxes` | `Box` and `Nullable` | 9 | 9 | source 9, rule 9, typing 9 | 3 |
| `token-costs` | withdrawals that also pay for builtins | 14 |  | rule 13, typing 4, gas 14 | 9 |
| `dictionaries` | `Felt252Dict` | 7 | 7 | source 7, rule 7, typing 7 | 2 |
| `strings` | double-quoted strings, `ByteArray`, `bytes31` and formatting macros | 7 | 7 | source 7, rule 4, typing 4 | 2 |
| `moves` | types that do not derive both `Copy` and `Drop` | 5 | 5 | source 5 | 17 |
| `integers` | more integer functions of the corelib | 5 | 5 | source 4, rule 1 | 1 |
| `circuits` | circuits and `u96` | 4 | 4 | source 4, rule 4, typing 4 | 3 |
| `curves` | elliptic curve points and signatures | 4 | 4 | source 4, rule 4, typing 4 | 3 |
| `options` | more methods of `Option` and `Result` | 4 | 4 | source 4 | 2 |
| `gas` | functions that read or change the gas counter | 4 | 4 | source 4, rule 4, typing 2, compiler 1 | 1 |
| `ref-and-values` | value and `ref` parameters in one function, which only the step to Sierra refuses | 3 | 3 | rule 3 | 14 |
| `bounded` | `BoundedInt` and its helper traits | 3 | 3 | source 2, rule 2, typing 1 | 1 |
| `serde` | `Serde` | 3 | 3 | source 3 | 1 |
| `aliases` | type and impl aliases | 2 | 2 | source 2 | 8 |
| `consts` | `const` declarations | 2 | 2 | source 2 | 1 |
| `testing` | functions that exist only in tests | 2 | 2 | source 1, rule 2, typing 2 |  |
| `u256` | `u256`: values, literals, arithmetic and comparison | 2 | 2 | source 2 |  |
| `traits` | `trait` and `impl` declarations, methods and operators of user types | 1 | 1 | source 1 | 15 |
| `defaults` | `Default`, `Clone`, `Zero`, `One` and similar traits of the corelib | 1 | 1 | source 1 | 9 |
| `closures` | closures | 1 | 1 | source 1 |  |
| `qm31` | `qm31` and `m31` | 1 | 1 | source 1, rule 1, typing 1 |  |
| `contracts` | contract modules: storage, events, components and entry points |  |  |  | 17 |
| `modules` | `mod`, `pub`, paths and imports of the program's own items |  |  |  | 17 |
| `patterns` | literal, nested, `\|` and `..` patterns, `let`-`else`, `match` on numbers |  |  |  | 2 |
| `advice` | advice of the reference prover for locals, casts and division |  |  |  |  |
| `u512` | `u512` and wide division |  |  |  |  |
<!-- end of frontier -->

## The greedy ranking

Each round takes the open pieces of one program: those that finish the most programs for each piece. If one piece
finishes a program alone, that is the plain greedy step. "Finishes alone" counts the programs that need only this piece.
"Finished with all above" is the total after this row.

### With gas

<!-- frontier: rank with-gas -->
29 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `bitwise` | 12 | 3 | 32 | `bitwise_ops`, `u8_math`, `uint_narrow` |
| 2 | `token-costs` | 14 | 0 | 34 | `bitwise_u256`, `shifts_pow2` |
| 3 | `charged` | 33 | 1 | 35 | `amm_swap` |
| 4 | `for` | 21 | 0 | 37 | `range_iterator`, `range_signed` |
| 5 | `arrays` | 35 | 0 | 37 |  |
| 6 | `array-arguments` | 30 | 0 | 37 |  |
| 7 | `snapshots` | 23 | 0 | 42 | `array_ops`, `felt_compare`, `insertion_sort`, `nested_arrays`, `span_slice` |
| 8 | `hashes` | 13 | 0 | 47 | `hash_mix`, `keccak_u256`, `merkle_claim`, `pedersen_hash`, `poseidon_hash` |
| 9 | `dictionaries` | 7 | 0 | 52 | `account_multisig`, `dict_entries`, `dict_entry`, `dict_felt`, `tx_nonce_hash` |
| 10 | `fixed-arrays` | 11 | 0 | 53 | `sha256_words` |
| 11 | `layouts` | 9 | 0 | 54 | `enum_payloads` |
| 12 | `strings` | 7 | 0 | 58 | `byte_array`, `bytes31_ops`, `panic_message`, `sha512_block` |
| 13 | `boxes` | 9 | 0 | 60 | `blake_blocks`, `forward_snapshots` |
| 14 | `syscalls` | 9 | 1 | 62 | `sn_exec_info`, `storage_roundtrip` |
| 15 | `gas` | 4 | 0 | 64 | `gas_balance`, `gas_with_builtins` |
| 16 | `generics` | 20 | 0 | 65 | `sn_storage` |
| 17 | `attributes` | 13 | 0 | 66 | `sn_addresses` |
| 18 | `extern` | 11 | 0 | 70 | `ap_revocation`, `boxes_spans`, `legacy_constants`, `unreachable_branch` |
| 19 | `moves` | 5 | 0 | 72 | `boxed_enum_gas`, `snapshots_bytes31` |
| 20 | `curves` | 4 | 1 | 76 | `ec_ops`, `ec_points`, `sn_secp256k1`, `sn_secp256r1` |
| 21 | `circuits` | 4 | 0 | 77 | `circuit_failure` |
| 22 | `options` | 4 | 0 | 81 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 23 | `ref-and-values` | 3 | 0 | 83 | `erc20_allowance`, `erc20_transfer` |
| 24 | `serde` | 3 | 0 | 86 | `erc20_event_serde`, `multicall_calldata`, `serde_roundtrip` |
| 25 | `consts` | 2 | 0 | 88 | `sn_calls`, `sn_events` |
| 26 | `testing` | 2 | 0 | 90 | `debug_branch`, `sn_cheatcode` |
| 27 | `integers` | 5 | 0 | 91 | `int_consts` |
| 28 | `u256` | 2 | 0 | 93 | `erc20_supply_u256`, `u256_checked_math` |
| 29 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 30 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 31 | `closures` | 1 | 1 | 97 | `closures` |
| 32 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 33 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 34 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

### Without gas, every placement

<!-- frontier: rank without-gas -->
20 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `loop-prices` | 45 | 8 | 28 | `amm_swap`, `felt_div`, `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib` and 2 more |
| 2 | `bitwise` | 12 | 3 | 33 | `bitwise_ops`, `bitwise_u256`, `shifts_pow2`, `u8_math`, `uint_narrow` |
| 3 | `for` | 21 | 0 | 35 | `range_iterator`, `range_signed` |
| 4 | `dictionaries` | 7 | 0 | 37 | `dict_entry`, `dict_felt` |
| 5 | `arrays` | 35 | 0 | 38 | `dict_entries` |
| 6 | `hashes` | 13 | 0 | 39 | `pedersen_hash` |
| 7 | `array-arguments` | 30 | 0 | 42 | `hash_mix`, `keccak_u256`, `poseidon_hash` |
| 8 | `snapshots` | 23 | 0 | 50 | `account_multisig`, `array_ops`, `felt_compare`, `insertion_sort`, `merkle_claim`, `nested_arrays` and 2 more |
| 9 | `layouts` | 11 | 2 | 53 | `enum_payloads`, `u256_math`, `wide_mul` |
| 10 | `strings` | 7 | 0 | 56 | `byte_array`, `bytes31_ops`, `panic_message` |
| 11 | `fixed-arrays` | 11 | 0 | 58 | `sha256_words`, `sha512_block` |
| 12 | `boxes` | 9 | 0 | 60 | `blake_blocks`, `forward_snapshots` |
| 13 | `syscalls` | 9 | 1 | 62 | `sn_exec_info`, `storage_roundtrip` |
| 14 | `generics` | 20 | 0 | 63 | `sn_storage` |
| 15 | `curves` | 4 | 1 | 66 | `ec_ops`, `sn_secp256k1`, `sn_secp256r1` |
| 16 | `gas` | 4 | 1 | 68 | `gas_balance`, `gas_with_builtins` |
| 17 | `attributes` | 13 | 0 | 69 | `sn_addresses` |
| 18 | `extern` | 11 | 0 | 74 | `ap_revocation`, `boxes_spans`, `ec_points`, `legacy_constants`, `unreachable_branch` |
| 19 | `circuits` | 4 | 0 | 75 | `circuit_failure` |
| 20 | `options` | 4 | 0 | 79 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 21 | `moves` | 5 | 0 | 81 | `boxed_enum_gas`, `snapshots_bytes31` |
| 22 | `serde` | 3 | 0 | 83 | `multicall_calldata`, `serde_roundtrip` |
| 23 | `ref-and-values` | 3 | 0 | 86 | `erc20_allowance`, `erc20_event_serde`, `erc20_transfer` |
| 24 | `consts` | 2 | 0 | 88 | `sn_calls`, `sn_events` |
| 25 | `testing` | 2 | 0 | 90 | `debug_branch`, `sn_cheatcode` |
| 26 | `integers` | 5 | 0 | 91 | `int_consts` |
| 27 | `u256` | 2 | 0 | 93 | `erc20_supply_u256`, `u256_checked_math` |
| 28 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 29 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 30 | `closures` | 1 | 0 | 97 | `closures` |
| 31 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 32 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 33 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

### Without gas, with a run for each call

<!-- frontier: rank without-gas-run -->
11 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `advice` | 43 | 9 | 20 | `i128_math`, `i128_ops`, `i8_math`, `integer_sqrt`, `sint_ops`, `struct_option` and 3 more |
| 2 | `loop-prices` | 45 | 5 | 28 | `amm_swap`, `felt_div`, `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib` and 2 more |
| 3 | `bitwise` | 12 | 1 | 33 | `bitwise_ops`, `bitwise_u256`, `shifts_pow2`, `u8_math`, `uint_narrow` |
| 4 | `for` | 21 | 0 | 35 | `range_iterator`, `range_signed` |
| 5 | `dictionaries` | 7 | 0 | 37 | `dict_entry`, `dict_felt` |
| 6 | `arrays` | 35 | 0 | 38 | `dict_entries` |
| 7 | `hashes` | 13 | 0 | 39 | `pedersen_hash` |
| 8 | `array-arguments` | 30 | 0 | 42 | `hash_mix`, `keccak_u256`, `poseidon_hash` |
| 9 | `snapshots` | 23 | 0 | 50 | `account_multisig`, `array_ops`, `felt_compare`, `insertion_sort`, `merkle_claim`, `nested_arrays` and 2 more |
| 10 | `layouts` | 11 | 1 | 53 | `enum_payloads`, `u256_math`, `wide_mul` |
| 11 | `strings` | 7 | 0 | 56 | `byte_array`, `bytes31_ops`, `panic_message` |
| 12 | `fixed-arrays` | 11 | 0 | 58 | `sha256_words`, `sha512_block` |
| 13 | `boxes` | 9 | 0 | 60 | `blake_blocks`, `forward_snapshots` |
| 14 | `syscalls` | 9 | 1 | 62 | `sn_exec_info`, `storage_roundtrip` |
| 15 | `generics` | 20 | 0 | 63 | `sn_storage` |
| 16 | `curves` | 4 | 1 | 66 | `ec_ops`, `sn_secp256k1`, `sn_secp256r1` |
| 17 | `gas` | 4 | 1 | 68 | `gas_balance`, `gas_with_builtins` |
| 18 | `attributes` | 13 | 0 | 69 | `sn_addresses` |
| 19 | `extern` | 11 | 0 | 74 | `ap_revocation`, `boxes_spans`, `ec_points`, `legacy_constants`, `unreachable_branch` |
| 20 | `circuits` | 4 | 0 | 75 | `circuit_failure` |
| 21 | `options` | 4 | 0 | 79 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 22 | `moves` | 5 | 0 | 81 | `boxed_enum_gas`, `snapshots_bytes31` |
| 23 | `serde` | 3 | 0 | 83 | `multicall_calldata`, `serde_roundtrip` |
| 24 | `ref-and-values` | 3 | 0 | 86 | `erc20_allowance`, `erc20_event_serde`, `erc20_transfer` |
| 25 | `consts` | 2 | 0 | 88 | `sn_calls`, `sn_events` |
| 26 | `testing` | 2 | 0 | 90 | `debug_branch`, `sn_cheatcode` |
| 27 | `integers` | 5 | 0 | 91 | `int_consts` |
| 28 | `u256` | 2 | 0 | 93 | `erc20_supply_u256`, `u256_checked_math` |
| 29 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 30 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 31 | `closures` | 1 | 0 | 97 | `closures` |
| 32 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 33 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 34 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

## Real code

The [examples of the guide](../guide/first-program.md) and the sources of the 17 pinned Starknet classes. The sources are not
copied into this repository. They are in the crate `cairo-lang-starknet` that `Cargo.lock` pins, and the components
that a contract names are part of it. For the classes, the later steps look at the pinned Sierra. We did not compile the four
contract examples, `allowance`, `counter`, `payment-vault` and `vault`, so only their source counts.

<!-- frontier: real code -->
| File | What it needs |
| --- | --- |
| `allowance` | `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `counter` | `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `traits` |
| `library` | `charged` |
| `payment-vault` | `arrays`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `strings`, `syscalls`, `traits` |
| `vault` | `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `account` | `array-arguments`, `arrays`, `boxes`, `contracts`, `curves`, `defaults`, `modules`, `moves`, `patterns`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `circuit_contract` | `array-arguments`, `arrays`, `circuits`, `contracts`, `fixed-arrays`, `generics`, `modules`, `moves`, `strings`, `token-costs` |
| `erc20` | `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `hello_starknet` | `array-arguments`, `arrays`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `libfuncs_coverage` | `array-arguments`, `arrays`, `attributes`, `bitwise`, `bounded`, `boxes`, `circuits`, `contracts`, `curves`, `defaults`, `dictionaries`, `fixed-arrays`, `for`, `gas`, `generics`, `hashes`, `integers`, `layouts`, `modules`, `moves`, `options`, `snapshots`, `strings`, `syscalls`, `token-costs`, `traits` |
| `max_entrypoint` | `array-arguments`, `arrays`, `attributes`, `bitwise`, `boxes`, `circuits`, `contracts`, `curves`, `fixed-arrays`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `options`, `ref-and-values`, `token-costs`, `traits` |
| `minimal_contract` | `array-arguments`, `arrays`, `contracts`, `modules`, `moves` |
| `mintable` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `multi_component` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `new_syntax_test_contract` | `array-arguments`, `arrays`, `contracts`, `generics`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `ownable_erc20` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `proxy` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `test_contract` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `dictionaries`, `fixed-arrays`, `generics`, `modules`, `moves`, `ref-and-values`, `serde`, `snapshots`, `syscalls`, `traits` |
| `token_bridge` | `array-arguments`, `arrays`, `attributes`, `consts`, `contracts`, `defaults`, `generics`, `modules`, `moves`, `patterns`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `upgradable_counter` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `generics`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `with_erc20` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `with_ownable` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
<!-- end of frontier -->

## How it works

* **The source.** `tools/_cairo_needs.py` walks the syntax tree of the pinned parser and gives everything that the reader in
  Lean does not take to one piece. A name or form that it does not know is an error.
* **The later steps.** `hc-check source-gaps` asks the table of each step about every statement of the Sierra program, and runs
  the real gates next to it. `tools/source_frontier.py` gives each operation and type to a piece. An operation that it does
  not know is an error too.

The run stops if one of these checks fails:

* The walk finds a reason exactly when the reader refuses the file.
* The declarations without a reason, put together, are a text that the reader accepts.
* If the reader accepts a file, the real step to Sierra runs. It accepts exactly the programs without a gap in its rules.
* A program that the typing gate accepts has no gap in the typing table. The same holds for the advice.
* A program without a claim has a reason, and a program with a claim has none, compared with
  [the coverage record](../../conformance/certify-coverage.json).

`tools/test_source_frontier.py` has one small text for each piece of the reader. The walk must find exactly that piece, and
the reader must refuse the text.

## Limits

* **A rule can still refuse a program that has no gap here.** The tables know operations and types. A rule also looks at the
  values that reach it, for example at the bounds of a number. So the lists of reasons are lower bounds, and the counts
  of finished programs are upper bounds.
* The step from the source to Sierra cannot run until the reader accepts the file. For those programs we know only the
  operations without a rule.
* For programs without costs, and for the classes, we know the tables but not the answers of the gates.
* The walk follows types only roughly. The reader infers less than the compiler, so it can ask for an annotation in a
  program that has no other reason.
* A piece is a group of related work, and the pieces differ in size. We did not estimate the effort.
