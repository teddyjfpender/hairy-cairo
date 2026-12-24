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
| With gas | compiled with gas | Every accepted run follows the source, at every placement of memory | A run that ends with `Out of gas`. For `i128_ops` and `sint_ops` the claim is exact. It comes from an older check that reads a few simple forms |
| Without gas | compiled without gas | The same. **No program has this claim today** | That a run exists |
| Without gas, honest | compiled without gas | A run exists for each call and follows the source | Every run with another placement of memory, such as the packed runs of the official prover |

A program that is accepted only because the checker knows its exact file does not count for any goal.

## The order of work

The last three columns count the programs and contracts that have no known reason left after the step.
**They are upper bounds**, for the reasons under [Limits](#limits).

<!-- frontier: order -->
| Step | Work | Pieces | With gas | Without gas | Contracts (of 17) |
| --- | --- | --- | --- | --- | --- |
| 1 | One claim for programs without a counter | `placement`, `no-counter` | 20 | 15 | 0 |
| 2 | Operations on values | `u256`, `u512`, `bitwise`, `integers`, `felt-division` | 32 | 23 | 0 |
| 3 | The gas gate | `charged`, `token-costs`, `loop-prices` | 35 | 33 | 0 |
| 4 | Arrays and loops over them | `arrays`, `array-arguments`, `for`, `snapshots`, `ref-and-values` | 44 | 42 | 0 |
| 5 | Hashes and dictionaries | `hashes`, `dictionaries` | 55 | 53 | 0 |
| 6 | Types with more parts | `layouts`, `strings`, `fixed-arrays`, `boxes` | 64 | 64 | 0 |
| 7 | Declarations | `modules`, `moves`, `traits`, `generics`, `attributes`, `aliases`, `consts`, `defaults` | 67 | 67 | 0 |
| 8 | Contracts | `syscalls`, `contracts`, `serde`, `curves` | 79 | 79 | 12 |
| 9 | The rest | `bounded`, `circuits`, `closures`, `extern`, `gas`, `options`, `patterns`, `qm31`, `testing` | 100 | 100 | 17 |
<!-- end of frontier -->

Why this order:

1. **One claim for programs without a counter.** This comes first because it needs no new rule. When a program is compiled
   with gas and has no loop, its Sierra usually has no gas counter. The gas gate refuses it, although the typing gate
   accepts it. The theorems `Covered.soundOnly` and `Covered.wordsSoundOnly` already speak about every accepted run of
   such a program at every placement of memory, and they need no advice of the reference prover. Only the composition with
   the claim from the source is missing. For every program that this step finishes with gas, the checker accepts both
   halves today. The same composition gives the first claims without gas at every placement.
2. **Operations on values.** These pieces need no arrays and no loops, and each one finishes some programs. Seven of the
   contracts need `u256` too.
3. **The gas gate.** With gas it finishes only three more programs, but 47 of the 68 programs that are left after step 2 need
   it. Without gas, 45 of 77 need it, and it finishes ten of them. The gas gate accepts only a few shapes of programs.
   Without gas, a program with a call cycle has no costs at all, so no step to CASM can speak about it.
4. **Arrays and loops over them.** No piece of this group finishes a program alone. More programs need `arrays` than any
   other piece of the source language, and all contracts do, because calldata is an array. `ref-and-values` is here because
   the reader does not keep the order of the parameters, and most contracts have such functions.
5. **Hashes and dictionaries**, then 6. **types with more parts.** They need arrays and the gas gate first.
7. **Declarations** and 8. **contracts.** The test programs need these pieces rarely, and real code needs them always. The
   declarations are work in the reader alone and do not depend on steps 1 to 6, so they can be done at the same time.

The greedy rankings below look only at the test programs. For the first two goals they start with step 1. The chosen
order differs where a group shares one theorem or where contracts need a piece. The honest goal has one piece of its own,
`advice`. We do not plan it here, because that claim says nothing about other placements of memory.

## The pieces

"With gas" and "Without gas" count the test programs that need the piece and do not have the claim. "Steps" says where it
is missing: in the reader of the source (`source`), in the rules from the source to Sierra (`rule`), in the typing gate
(`typing`), in the gas gate or the costs (`gas`), in the composed claim (`claim`), or because the program does not compile in
one of the modes (`compiler`).

<!-- frontier: pieces -->
| Piece | What it covers | With gas | Without gas | Steps | Contracts (of 17) |
| --- | --- | --- | --- | --- | --- |
| `placement` | runs at every placement of memory, without gas |  | 100 | claim 100 |  |
| `arrays` | `Array` and `Span`, `array!` and their methods | 35 | 35 | source 31, rule 32, typing 35 | 17 |
| `array-arguments` | arrays and spans as arguments of a function that the claim speaks about | 30 | 30 | source 18, typing 30 | 17 |
| `snapshots` | snapshots: `@T`, `@x` and `*x` | 23 | 23 | source 21, typing 6 | 14 |
| `loop-prices` | costs for loops and recursion without gas |  | 45 | gas 45 |  |
| `no-counter` | programs without a gas counter, compiled with gas | 43 |  | gas 43 |  |
| `for` | `for` over a range, an array or a span, and iterators | 21 | 21 | source 21, rule 2, typing 2 | 1 |
| `generics` | generic functions and types, and explicit type arguments | 20 | 20 | source 20 | 15 |
| `u256` | `u256`: values, literals, arithmetic and comparison | 20 | 20 | source 20, rule 8 | 7 |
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
| `integers` | more integer functions of the corelib | 7 | 7 | source 6, rule 3 | 1 |
| `moves` | types that do not derive both `Copy` and `Drop` | 5 | 5 | source 5 | 17 |
| `circuits` | circuits and `u96` | 4 | 4 | source 4, rule 4, typing 4 | 3 |
| `curves` | elliptic curve points and signatures | 4 | 4 | source 4, rule 4, typing 4 | 3 |
| `options` | more methods of `Option` and `Result` | 4 | 4 | source 4 | 2 |
| `gas` | functions that read or change the gas counter | 4 | 4 | source 4, rule 4, typing 2, compiler 1 | 1 |
| `ref-and-values` | value and `ref` parameters in one function, which only the step to Sierra refuses | 3 | 3 | rule 3 | 14 |
| `bounded` | `BoundedInt` and its helper traits | 3 | 3 | source 2, rule 2, typing 1 | 1 |
| `serde` | `Serde` | 3 | 3 | source 3 | 1 |
| `u512` | `u512` and wide division | 3 | 3 | source 2, rule 3 | 1 |
| `aliases` | type and impl aliases | 2 | 2 | source 2 | 8 |
| `consts` | `const` declarations | 2 | 2 | source 2 | 1 |
| `felt-division` | division of `felt252` | 2 | 2 | source 2, rule 2 | 1 |
| `testing` | functions that exist only in tests | 2 | 2 | source 1, rule 2, typing 2 |  |
| `traits` | `trait` and `impl` declarations, methods and operators of user types | 1 | 1 | source 1 | 15 |
| `defaults` | `Default`, `Clone`, `Zero`, `One` and similar traits of the corelib | 1 | 1 | source 1 | 9 |
| `closures` | closures | 1 | 1 | source 1 |  |
| `qm31` | `qm31` and `m31` | 1 | 1 | source 1, rule 1, typing 1 |  |
| `contracts` | contract modules: storage, events, components and entry points |  |  |  | 17 |
| `modules` | `mod`, `pub`, paths and imports of the program's own items |  |  |  | 17 |
| `patterns` | literal, nested, `\|` and `..` patterns, `let`-`else`, `match` on numbers |  |  |  | 2 |
| `advice` | advice of the reference prover for locals, casts and division |  |  |  |  |
<!-- end of frontier -->

## The greedy ranking

Each round takes the open pieces of one program: those that finish the most programs for each piece. If one piece
finishes a program alone, that is the plain greedy step. "Finishes alone" counts the programs that need only this piece.
"Finished with all above" is the total after this row.

### With gas

<!-- frontier: rank with-gas -->
7 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `no-counter` | 43 | 13 | 20 | `boolean_ops`, `conversions`, `div_rem`, `i128_math`, `i8_math`, `match_enum` and 7 more |
| 2 | `u256` | 20 | 1 | 23 | `u256_divmod`, `u256_math`, `wide_mul` |
| 3 | `u512` | 3 | 0 | 26 | `u256_inv_mod`, `u256_muldiv`, `u512_divmod` |
| 4 | `bitwise` | 12 | 0 | 28 | `bitwise_ops`, `u8_math` |
| 5 | `integers` | 7 | 0 | 30 | `integer_sqrt`, `uint_narrow` |
| 6 | `felt-division` | 2 | 1 | 32 | `felt_arith`, `felt_div` |
| 7 | `token-costs` | 14 | 0 | 34 | `bitwise_u256`, `shifts_pow2` |
| 8 | `charged` | 33 | 0 | 35 | `amm_swap` |
| 9 | `for` | 21 | 0 | 37 | `range_iterator`, `range_signed` |
| 10 | `arrays` | 35 | 0 | 37 |  |
| 11 | `array-arguments` | 30 | 0 | 39 | `erc20_supply_u256`, `u256_checked_math` |
| 12 | `snapshots` | 23 | 0 | 44 | `array_ops`, `felt_compare`, `insertion_sort`, `nested_arrays`, `span_slice` |
| 13 | `hashes` | 13 | 0 | 49 | `hash_mix`, `keccak_u256`, `merkle_claim`, `pedersen_hash`, `poseidon_hash` |
| 14 | `dictionaries` | 7 | 0 | 54 | `account_multisig`, `dict_entries`, `dict_entry`, `dict_felt`, `tx_nonce_hash` |
| 15 | `fixed-arrays` | 11 | 0 | 55 | `sha256_words` |
| 16 | `layouts` | 9 | 0 | 56 | `enum_payloads` |
| 17 | `strings` | 7 | 0 | 60 | `byte_array`, `bytes31_ops`, `panic_message`, `sha512_block` |
| 18 | `boxes` | 9 | 0 | 62 | `blake_blocks`, `forward_snapshots` |
| 19 | `syscalls` | 9 | 0 | 64 | `sn_exec_info`, `storage_roundtrip` |
| 20 | `gas` | 4 | 0 | 66 | `gas_balance`, `gas_with_builtins` |
| 21 | `generics` | 20 | 0 | 67 | `sn_storage` |
| 22 | `attributes` | 13 | 0 | 68 | `sn_addresses` |
| 23 | `extern` | 11 | 0 | 73 | `ap_revocation`, `boxes_spans`, `int_consts`, `legacy_constants`, `unreachable_branch` |
| 24 | `curves` | 4 | 0 | 77 | `ec_ops`, `ec_points`, `sn_secp256k1`, `sn_secp256r1` |
| 25 | `circuits` | 4 | 0 | 78 | `circuit_failure` |
| 26 | `options` | 4 | 0 | 82 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 27 | `moves` | 5 | 0 | 84 | `boxed_enum_gas`, `snapshots_bytes31` |
| 28 | `serde` | 3 | 0 | 86 | `multicall_calldata`, `serde_roundtrip` |
| 29 | `ref-and-values` | 3 | 0 | 89 | `erc20_allowance`, `erc20_event_serde`, `erc20_transfer` |
| 30 | `consts` | 2 | 0 | 91 | `sn_calls`, `sn_events` |
| 31 | `testing` | 2 | 0 | 93 | `debug_branch`, `sn_cheatcode` |
| 32 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 33 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 34 | `closures` | 1 | 1 | 97 | `closures` |
| 35 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 36 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 37 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

### Without gas, every placement

<!-- frontier: rank without-gas -->
0 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `placement` | 100 | 15 | 15 | `boolean_ops`, `conversions`, `div_rem`, `i128_math`, `i128_ops`, `i8_math` and 9 more |
| 2 | `loop-prices` | 45 | 0 | 20 | `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math` |
| 3 | `bitwise` | 12 | 0 | 23 | `bitwise_ops`, `shifts_pow2`, `u8_math` |
| 4 | `u256` | 20 | 0 | 26 | `amm_swap`, `bitwise_u256`, `u256_divmod` |
| 5 | `u512` | 3 | 0 | 29 | `u256_inv_mod`, `u256_muldiv`, `u512_divmod` |
| 6 | `for` | 21 | 0 | 31 | `range_iterator`, `range_signed` |
| 7 | `dictionaries` | 7 | 0 | 33 | `dict_entry`, `dict_felt` |
| 8 | `arrays` | 35 | 0 | 34 | `dict_entries` |
| 9 | `hashes` | 13 | 0 | 35 | `pedersen_hash` |
| 10 | `array-arguments` | 30 | 0 | 38 | `hash_mix`, `keccak_u256`, `poseidon_hash` |
| 11 | `snapshots` | 23 | 0 | 46 | `account_multisig`, `array_ops`, `felt_compare`, `insertion_sort`, `merkle_claim`, `nested_arrays` and 2 more |
| 12 | `integers` | 7 | 0 | 50 | `erc20_supply_u256`, `integer_sqrt`, `u256_checked_math`, `uint_narrow` |
| 13 | `layouts` | 11 | 0 | 53 | `enum_payloads`, `u256_math`, `wide_mul` |
| 14 | `strings` | 7 | 0 | 56 | `byte_array`, `bytes31_ops`, `panic_message` |
| 15 | `fixed-arrays` | 11 | 0 | 58 | `sha256_words`, `sha512_block` |
| 16 | `boxes` | 9 | 0 | 60 | `blake_blocks`, `forward_snapshots` |
| 17 | `syscalls` | 9 | 0 | 62 | `sn_exec_info`, `storage_roundtrip` |
| 18 | `generics` | 20 | 0 | 63 | `sn_storage` |
| 19 | `curves` | 4 | 0 | 66 | `ec_ops`, `sn_secp256k1`, `sn_secp256r1` |
| 20 | `gas` | 4 | 0 | 68 | `gas_balance`, `gas_with_builtins` |
| 21 | `attributes` | 13 | 0 | 69 | `sn_addresses` |
| 22 | `extern` | 11 | 0 | 75 | `ap_revocation`, `boxes_spans`, `ec_points`, `int_consts`, `legacy_constants`, `unreachable_branch` |
| 23 | `circuits` | 4 | 0 | 76 | `circuit_failure` |
| 24 | `options` | 4 | 0 | 80 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 25 | `moves` | 5 | 0 | 82 | `boxed_enum_gas`, `snapshots_bytes31` |
| 26 | `serde` | 3 | 0 | 84 | `multicall_calldata`, `serde_roundtrip` |
| 27 | `ref-and-values` | 3 | 0 | 87 | `erc20_allowance`, `erc20_event_serde`, `erc20_transfer` |
| 28 | `consts` | 2 | 0 | 89 | `sn_calls`, `sn_events` |
| 29 | `felt-division` | 2 | 0 | 91 | `felt_arith`, `felt_div` |
| 30 | `testing` | 2 | 0 | 93 | `debug_branch`, `sn_cheatcode` |
| 31 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 32 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 33 | `closures` | 1 | 0 | 97 | `closures` |
| 34 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 35 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 36 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

### Without gas, honest placement only

<!-- frontier: rank without-gas-honest -->
10 of 100 programs have this claim today.

| Order | Piece | Needed by | Finishes alone | Finished with all above | New programs |
| --- | --- | --- | --- | --- | --- |
| 1 | `advice` | 35 | 5 | 15 | `i128_math`, `i128_ops`, `i8_math`, `sint_ops`, `struct_option` |
| 2 | `loop-prices` | 45 | 4 | 20 | `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math` |
| 3 | `bitwise` | 12 | 1 | 23 | `bitwise_ops`, `shifts_pow2`, `u8_math` |
| 4 | `u256` | 20 | 0 | 26 | `amm_swap`, `bitwise_u256`, `u256_divmod` |
| 5 | `u512` | 3 | 0 | 29 | `u256_inv_mod`, `u256_muldiv`, `u512_divmod` |
| 6 | `for` | 21 | 0 | 31 | `range_iterator`, `range_signed` |
| 7 | `dictionaries` | 7 | 0 | 33 | `dict_entry`, `dict_felt` |
| 8 | `arrays` | 35 | 0 | 34 | `dict_entries` |
| 9 | `hashes` | 13 | 0 | 35 | `pedersen_hash` |
| 10 | `array-arguments` | 30 | 0 | 38 | `hash_mix`, `keccak_u256`, `poseidon_hash` |
| 11 | `snapshots` | 23 | 0 | 46 | `account_multisig`, `array_ops`, `felt_compare`, `insertion_sort`, `merkle_claim`, `nested_arrays` and 2 more |
| 12 | `integers` | 7 | 0 | 50 | `erc20_supply_u256`, `integer_sqrt`, `u256_checked_math`, `uint_narrow` |
| 13 | `layouts` | 11 | 0 | 53 | `enum_payloads`, `u256_math`, `wide_mul` |
| 14 | `strings` | 7 | 0 | 56 | `byte_array`, `bytes31_ops`, `panic_message` |
| 15 | `fixed-arrays` | 11 | 0 | 58 | `sha256_words`, `sha512_block` |
| 16 | `boxes` | 9 | 0 | 60 | `blake_blocks`, `forward_snapshots` |
| 17 | `syscalls` | 9 | 1 | 62 | `sn_exec_info`, `storage_roundtrip` |
| 18 | `generics` | 20 | 0 | 63 | `sn_storage` |
| 19 | `curves` | 4 | 1 | 66 | `ec_ops`, `sn_secp256k1`, `sn_secp256r1` |
| 20 | `gas` | 4 | 1 | 68 | `gas_balance`, `gas_with_builtins` |
| 21 | `attributes` | 13 | 0 | 69 | `sn_addresses` |
| 22 | `extern` | 11 | 0 | 75 | `ap_revocation`, `boxes_spans`, `ec_points`, `int_consts`, `legacy_constants`, `unreachable_branch` |
| 23 | `circuits` | 4 | 0 | 76 | `circuit_failure` |
| 24 | `options` | 4 | 0 | 80 | `circuit_inverse`, `circuit_modmul`, `circuit_shared`, `option_result` |
| 25 | `moves` | 5 | 0 | 82 | `boxed_enum_gas`, `snapshots_bytes31` |
| 26 | `serde` | 3 | 0 | 84 | `multicall_calldata`, `serde_roundtrip` |
| 27 | `ref-and-values` | 3 | 0 | 87 | `erc20_allowance`, `erc20_event_serde`, `erc20_transfer` |
| 28 | `consts` | 2 | 0 | 89 | `sn_calls`, `sn_events` |
| 29 | `felt-division` | 2 | 1 | 91 | `felt_arith`, `felt_div` |
| 30 | `testing` | 2 | 0 | 93 | `debug_branch`, `sn_cheatcode` |
| 31 | `bounded` | 3 | 0 | 94 | `bounded_nonzero` |
| 32 | `aliases` | 2 | 0 | 96 | `blake_guarantees`, `bounded_guarantees` |
| 33 | `closures` | 1 | 0 | 97 | `closures` |
| 34 | `defaults` | 1 | 0 | 98 | `nullable_box` |
| 35 | `qm31` | 1 | 0 | 99 | `qm31_ops` |
| 36 | `traits` | 1 | 0 | 100 | `generics_traits` |
<!-- end of frontier -->

## Real code

The [examples of the guide](../guide/first-program.md) and the sources of the 17 pinned Starknet classes. The sources are not
copied into this repository. They are in the crate `cairo-lang-starknet` that `Cargo.lock` pins, and the components
that a contract names are part of it. For the classes, the later steps look at the pinned Sierra. We did not compile the two
contract examples, `counter` and `vault`, so only their source counts.

<!-- frontier: real code -->
| File | What it needs |
| --- | --- |
| `counter` | `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `traits` |
| `library` | `charged` |
| `vault` | `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits`, `u256` |
| `account` | `array-arguments`, `arrays`, `boxes`, `contracts`, `curves`, `defaults`, `modules`, `moves`, `patterns`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits` |
| `circuit_contract` | `array-arguments`, `arrays`, `circuits`, `contracts`, `fixed-arrays`, `generics`, `modules`, `moves`, `strings`, `token-costs` |
| `erc20` | `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits`, `u256` |
| `hello_starknet` | `array-arguments`, `arrays`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `libfuncs_coverage` | `array-arguments`, `arrays`, `attributes`, `bitwise`, `bounded`, `boxes`, `circuits`, `contracts`, `curves`, `defaults`, `dictionaries`, `felt-division`, `fixed-arrays`, `for`, `gas`, `generics`, `hashes`, `integers`, `layouts`, `modules`, `moves`, `options`, `snapshots`, `strings`, `syscalls`, `token-costs`, `traits`, `u256`, `u512` |
| `max_entrypoint` | `array-arguments`, `arrays`, `attributes`, `bitwise`, `boxes`, `circuits`, `contracts`, `curves`, `fixed-arrays`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `options`, `ref-and-values`, `token-costs`, `traits` |
| `minimal_contract` | `array-arguments`, `arrays`, `contracts`, `modules`, `moves` |
| `mintable` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits`, `u256` |
| `multi_component` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits`, `u256` |
| `new_syntax_test_contract` | `array-arguments`, `arrays`, `contracts`, `generics`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `ownable_erc20` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits`, `u256` |
| `proxy` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `generics`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `test_contract` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `dictionaries`, `fixed-arrays`, `generics`, `modules`, `moves`, `ref-and-values`, `serde`, `snapshots`, `syscalls`, `traits` |
| `token_bridge` | `array-arguments`, `arrays`, `attributes`, `consts`, `contracts`, `defaults`, `generics`, `modules`, `moves`, `patterns`, `ref-and-values`, `snapshots`, `syscalls`, `traits`, `u256` |
| `upgradable_counter` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `generics`, `layouts`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `traits` |
| `with_erc20` | `aliases`, `array-arguments`, `arrays`, `attributes`, `contracts`, `defaults`, `generics`, `hashes`, `modules`, `moves`, `ref-and-values`, `snapshots`, `syscalls`, `token-costs`, `traits`, `u256` |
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
