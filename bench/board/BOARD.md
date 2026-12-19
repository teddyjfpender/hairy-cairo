# Benchmark board

Generated with Cairo 2.22.0 by `python3 -I bench/board/run.py --release`. See [method and limits](README.md) and [raw data](results.json).

`hairy` allows unchecked O1 rewrites. `strict` requires checker acceptance of O1 rewrites. Both require checker acceptance of O2, powering, typed range specialization, unrolling, narrow products, guarded folds and final compaction. The executable lifts are trusted.

Cells give steps / range checks / memory holes. Lower step ratios are better.

Comparison tools include Cairo 0 0.14.0.1 and starknet-innovation/cairo `953a81ec181d`. The release gate checked the complete workload set. The source and Sierra digests appear with each executed row.

## unmetered

Measured 131 programs and skipped 1.

| Variant | Programs compared | Step ratio vs upstream, geometric mean |
|---|---:|---:|
| fork | 131 | 0.9381 |
| o1 | 131 | 0.9605 |
| hairy | 131 | 0.5979 |
| hairy_strict | 131 | 0.6021 |

On the 18 Cairo 0 comparisons, the geometric mean step ratios were 1.5752 for upstream, 0.0505 for hairy and 0.0505 for strict. Strict matched or beat Cairo 0 in steps on 18 rows.

On the 7 runtime-input comparisons, the strict step ratio was 0.1074 against Cairo 0. The raw data includes short runs and bytecode sizes for powered, unrolled and folded loops.

Counting each of the 11 kernels once, using the O1 row where available, the strict step ratio was 0.0365 against Cairo 0.

The recursive benchmark benefits from replacing a two-call tree with a loop. The supplied Cairo 0 program uses naive recursion. This algorithmic change has a large effect on the aggregate and does not measure a speedup over hand-optimized iterative Cairo 0. The seven runtime comparisons above exclude that workload.

The strict path met the [resource parity criterion](../../docs/adr/0009-cairo0-parity-north-star.md) on 2 of 11 distinct kernels. This requires steps, holes and every builtin count to fit the Cairo 0 baseline together. Bytecode size is reported separately. Ratios use only pairs with two positive counts.

| Resource | At or below | Positive pairs | Geometric mean ratio | Exceeded a zero baseline |
|---|---:|---:|---:|---:|
| steps | 11/11 | 11 | 0.0365 | 0 |
| memory_holes | 2/11 | 2 | 0.0017 | 9 |
| pedersen_builtin | 11/11 | 1 | 1.0 | 0 |
| poseidon_builtin | 11/11 | 1 | 1.0 | 0 |
| range_check_builtin | 11/11 | 6 | 0.0128 | 0 |
| bytecode_len | 0/11 | 11 | 3.5626 | 0 |

### Standalone unmetered VM

The paired runner re-executed the same checked code on 131 programs without installing the runtime cost table. Each pair must match the stock return or panic, gas counter, steps and builtin counts. Both hole counts come directly from the VM.

With this runtime, 11 of 11 distinct kernels met the same joint resource criterion. The stock scores above retain the original runtime.

| Kernel | Stock holes | Standalone holes | Cairo 0 holes | Standalone costs above Cairo 0 |
|---|---:|---:|---:|---|
| parity/array_sort | 2 | 1 | 62 | — |
| parity/dict_transfers | 1 | 0 | 0 | — |
| parity/fib_rec | 1 | 0 | 10946 | — |
| parity/u256_arith | 1 | 0 | 0 | — |
| o1/felt_loop | 1 | 0 | 0 | — |
| o1/fib | 1 | 0 | 0 | — |
| o1/recurrence | 1 | 0 | 0 | — |
| o1/u128_checked | 1 | 0 | 0 | — |
| o1/div12289 | 1 | 0 | 0 | — |
| o1/pedersen_chain | 1 | 0 | 0 | — |
| o1/poseidon_chain | 1 | 0 | 0 | — |

### Checked final compaction

Each row compares the strict pipeline immediately before and after the final pass. The same VM runs both artifacts with the same inputs. Totals are unweighted.

| Resource | Improved | Unchanged | Increased | Before | After |
|---|---:|---:|---:|---:|---:|
| Bytecode words | 30 | 0 | 0 | 17034 | 16854 |
| Steps | 26 | 4 | 0 | 101562 | 99994 |
| Memory holes | 0 | 30 | 0 | 3571 | 3571 |
| Range checks | 0 | 30 | 0 | 26978 | 26978 |

### Checked algorithms

The reference run and the most expensive sampled change in steps use the same generated code. The latter includes short inputs and fallbacks where available. An unsampled input may cost more.

| Program | Algorithm | Reference steps before → after | Words before → after | Largest sampled step change | Input | Outcome |
|---|---|---:|---:|---:|---|---|
| parity/array_sort | merge | 94895 → 10972 | 538 → 695 | +7 | 0 | panic |
| parity/dict_transfers | ledger | 8271 → 44 | 913 → 1039 | +33 | 8, 8, 88 | success |
| parity/div12289 | division | 10770 → 248 | 259 → 393 | +22 | 2, 4294967295, 1 | panic |
| parity/fib_rec | second_order | 177712 → 63 | 29 → 49 | -109769 | 19 | success |
| parity/recurrence | recurrence | 6424 → 93 | 133 → 891 | +11 | 12289, 1 | success |
| parity/u128_checked | square | 20126 → 38 | 272 → 357 | +20 | 2, 4294967296, 0 | panic |
| parity/u256_arith | wide | 5367 → 37 | 441 → 550 | -5165 | 31, 24197857200151252728969465429440056815, 1, 78876037347534273875487275672 | success |
| o1/recurrence | recurrence | 6406 → 93 | 152 → 911 | +8 | 1 | success |
| o1/u128_checked | square | 20124 → 38 | 272 → 355 | -18 | 0 | success |
| o1/div12289 | division | 10768 → 248 | 261 → 394 | +20 | 257 | panic |

### All programs

Strict used fewer steps than upstream on 65 programs and more on 0.
Hairy used fewer steps than upstream on 71 programs and more on 1. The checker accepted O2 changes to 50 functions in this variant.

| program | upstream | fork | o1 | hairy | strict | strict/up | Cairo 0 | strict/C0 | Rewrite for hairy | gas up → hairy |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| corpus/account_multisig | 1306/22/50 | 1306/22/50 | 1336/22/50 | 1263/22/50 | 1263/22/50 | 0.9671 | - | - | certified (o2, skip 0) |  |
| corpus/amm_swap | 3076/688/226 | 1809/364/241 | 3076/688/226 | 3029/688/226 | 3029/688/226 | 0.9847 | - | - | superopt |  |
| corpus/ap_revocation | 7/0/1 | 7/0/1 | 7/0/1 | 7/0/1 | 7/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/array_ops | 1024/64/1 | 1024/64/1 | 997/64/1 | 902/64/1 | 902/64/1 | 0.8809 | - | - | certified (o2, skip 0) |  |
| corpus/bitwise_ops | 20/0/1 | 18/0/1 | 20/0/1 | 20/0/1 | 20/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/bitwise_u256 | 306/0/1 | 306/0/1 | 278/0/1 | 255/0/1 | 255/0/1 | 0.8333 | - | - | certified (o2, skip 0) |  |
| corpus/blake_blocks | 46/0/1 | 46/0/1 | 46/0/1 | 46/0/1 | 46/0/1 | 1.0 | - | - | unsupported |  |
| corpus/blake_guarantees | 116/0/1 | 116/0/1 | 116/0/1 | 116/0/1 | 116/0/1 | 1.0 | - | - | unsupported |  |
| corpus/boolean_ops | 27/0/1 | 27/0/1 | 27/0/1 | 27/0/1 | 27/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/bounded_guarantees | 67/16/1 | 67/16/1 | 67/16/1 | 67/16/1 | 67/16/1 | 1.0 | - | - | no-rewrite |  |
| corpus/bounded_nonzero | 5/0/1 | 5/0/1 | 5/0/1 | 5/0/1 | 5/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/boxed_enum_gas | skipped upstream cannot compile in this mode: exit 1: error[E0006]:  | | | | | | | | | |
| corpus/boxes_spans | 140/4/10 | 140/4/10 | 140/4/10 | 140/4/10 | 140/4/10 | 1.0 | - | - | unsupported |  |
| corpus/byte_array | 1654/218/3 | 1295/139/3 | 1418/139/3 | 1418/139/3 | 1654/218/3 | 1.0 | - | - | superopt |  |
| corpus/bytes31_ops | 2648/406/78 | 2586/406/78 | 2589/406/78 | 2574/406/78 | 2633/406/78 | 0.9943 | - | - | superopt |  |
| corpus/circuit_failure | 128/0/1 | 128/0/1 | 128/0/1 | 128/0/1 | 128/0/1 | 1.0 | - | - | unsupported |  |
| corpus/circuit_inverse | 101/0/20 | 101/0/20 | 101/0/20 | 101/0/20 | 101/0/20 | 1.0 | - | - | unsupported |  |
| corpus/circuit_modmul | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 1.0 | - | - | unsupported |  |
| corpus/circuit_shared | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 1.0 | - | - | unsupported |  |
| corpus/closures | 551/58/1 | 495/39/1 | 478/58/1 | 440/58/1 | 440/58/1 | 0.7985 | - | - | certified (o2, skip 0) |  |
| corpus/conversions | 46/3/1 | 46/3/1 | 46/3/1 | 46/3/1 | 46/3/1 | 1.0 | - | - | no-rewrite |  |
| corpus/debug_branch | 7/0/4 | 7/0/4 | 7/0/4 | 7/0/4 | 7/0/4 | 1.0 | - | - | no-rewrite |  |
| corpus/dict_entries | 152/9/2 | 151/9/2 | 152/9/2 | 152/9/2 | 152/9/2 | 1.0 | - | - | no-rewrite |  |
| corpus/dict_entry | 852/98/74 | 820/98/74 | 852/98/74 | 852/98/74 | 852/98/74 | 1.0 | - | - | no-rewrite |  |
| corpus/dict_felt | 2304/393/44 | 2304/393/44 | 2304/393/44 | 2304/393/44 | 2304/393/44 | 1.0 | - | - | no-rewrite |  |
| corpus/div_rem | 54/15/11 | 33/9/1 | 54/15/11 | 54/15/11 | 54/15/11 | 1.0 | - | - | no-rewrite |  |
| corpus/ec_ops | 57/0/2 | 57/0/2 | 57/0/2 | 57/0/2 | 57/0/2 | 1.0 | - | - | no-rewrite |  |
| corpus/ec_points | 115/3/1 | 115/3/1 | 115/3/1 | 115/3/1 | 115/3/1 | 1.0 | - | - | no-rewrite |  |
| corpus/enum_payloads | 200/3/11 | 200/3/11 | 200/3/11 | 200/3/11 | 200/3/11 | 1.0 | - | - | no-rewrite |  |
| corpus/erc20_allowance | 837/49/26 | 818/43/14 | 837/49/26 | 837/49/26 | 837/49/26 | 1.0 | - | - | no-rewrite |  |
| corpus/erc20_event_serde | 312/0/1 | 312/0/1 | 306/0/1 | 272/0/1 | 272/0/1 | 0.8718 | - | - | certified (o2, skip 1) + superopt |  |
| corpus/erc20_supply_u256 | 388/16/57 | 330/16/35 | 388/16/57 | 378/16/57 | 378/16/57 | 0.9742 | - | - | superopt |  |
| corpus/erc20_transfer | 652/42/37 | 640/38/27 | 652/42/37 | 652/42/37 | 652/42/37 | 1.0 | - | - | no-rewrite |  |
| corpus/felt_arith | 14/0/1 | 14/0/1 | 14/0/1 | 14/0/1 | 14/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/felt_compare | 247/18/42 | 247/18/42 | 247/18/42 | 247/18/42 | 247/18/42 | 1.0 | - | - | no-rewrite |  |
| corpus/felt_div | 124/0/1 | 124/0/1 | 106/0/1 | 106/0/1 | 124/0/1 | 1.0 | - | - | refused |  |
| corpus/forward_snapshots | 37/0/7 | 37/0/7 | 37/0/7 | 37/0/7 | 37/0/7 | 1.0 | - | - | no-rewrite |  |
| corpus/gas_balance | 4/0/1 | 4/0/1 | 4/0/1 | 4/0/1 | 4/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/gas_with_builtins | 18/0/1 | 18/0/1 | 18/0/1 | 18/0/1 | 18/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/generics_traits | 116/5/1 | 116/5/1 | 123/5/1 | 116/5/1 | 116/5/1 | 1.0 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/hash_mix | 95/0/1 | 95/0/1 | 99/0/1 | 91/0/1 | 91/0/1 | 0.9579 | - | - | certified (o2, skip 0) |  |
| corpus/i128_math | 375/77/93 | 375/77/93 | 375/77/93 | 375/77/93 | 375/77/93 | 1.0 | - | - | no-rewrite |  |
| corpus/i128_ops | 238/20/20 | 238/20/20 | 238/20/20 | 229/20/20 | 229/20/20 | 0.9622 | - | - | superopt |  |
| corpus/i8_math | 76/14/19 | 76/14/19 | 76/14/19 | 76/14/19 | 76/14/19 | 1.0 | - | - | no-rewrite |  |
| corpus/insertion_sort | 1391/30/82 | 1391/30/82 | 1391/30/82 | 1375/30/82 | 1375/30/82 | 0.9885 | - | - | superopt |  |
| corpus/int_consts | 28/0/1 | 28/0/1 | 28/0/1 | 28/0/1 | 28/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/integer_sqrt | 67/17/12 | 65/16/11 | 65/16/12 | 65/16/12 | 67/17/12 | 1.0 | - | - | no-rewrite |  |
| corpus/keccak_u256 | 480/52/8 | 373/24/12 | 481/51/8 | 435/51/8 | 437/52/8 | 0.9104 | - | - | certified (o2, skip 0) |  |
| corpus/legacy_constants | 3/0/1 | 3/0/1 | 3/0/1 | 3/0/1 | 3/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/loop_break | 11936/1306/1 | 10000/1306/1 | 10111/1306/1 | 9413/1306/1 | 9413/1306/1 | 0.7886 | - | - | certified (o2, skip 0) |  |
| corpus/loop_sum | 3399/397/1 | 3399/397/1 | 3201/396/1 | 2805/396/1 | 2808/397/1 | 0.8261 | - | - | certified (o2, skip 0) |  |
| corpus/match_enum | 69/4/41 | 69/4/41 | 69/4/41 | 68/4/41 | 68/4/41 | 0.9855 | - | - | superopt |  |
| corpus/merkle_claim | 473/49/22 | 434/49/22 | 479/49/22 | 479/49/22 | 473/49/22 | 1.0 | - | - | superopt |  |
| corpus/multicall_calldata | 422/17/9 | 418/17/9 | 428/17/9 | 407/17/9 | 419/17/9 | 0.9929 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/mutual_recursion | 2856/14/1 | 2856/14/1 | 2856/14/1 | 2856/14/1 | 2856/14/1 | 1.0 | - | - | no-rewrite |  |
| corpus/nested_arrays | 639/45/1 | 639/45/1 | 594/45/1 | 576/45/1 | 576/45/1 | 0.9014 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/nullable_box | 77/2/1 | 77/2/1 | 77/2/1 | 77/2/1 | 77/2/1 | 1.0 | - | - | unsupported |  |
| corpus/option_result | 249/20/48 | 217/16/1 | 255/20/48 | 245/20/48 | 245/20/48 | 0.9839 | - | - | certified (o2_checked, skip 0) + superopt |  |
| corpus/panic_message | 416/32/88 | 413/31/88 | 420/32/88 | 415/32/88 | 415/32/88 | 0.9976 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/panic_path | 13/0/1 | 13/0/1 | 13/0/1 | 13/0/1 | 13/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/pedersen_hash | 83/0/1 | 82/0/1 | 79/0/1 | 72/0/1 | 72/0/1 | 0.8675 | - | - | certified (o2, skip 0) |  |
| corpus/poseidon_hash | 110/0/1 | 110/0/1 | 113/0/1 | 102/0/1 | 102/0/1 | 0.9273 | - | - | certified (o2, skip 0) |  |
| corpus/qm31_ops | 58/10/1 | 58/10/1 | 58/10/1 | 58/10/1 | 58/10/1 | 1.0 | - | - | unsupported |  |
| corpus/range_iterator | 169/3/1 | 169/3/1 | 167/3/1 | 142/3/1 | 142/3/1 | 0.8402 | - | - | certified (o2, skip 0) |  |
| corpus/range_signed | 202/2/1 | 202/2/1 | 187/2/1 | 143/2/1 | 143/2/1 | 0.7079 | - | - | certified (o2, skip 0) |  |
| corpus/recursion_fib | 16013/0/988 | 16013/0/988 | 16013/0/988 | 16013/0/988 | 16013/0/988 | 1.0 | - | - | no-rewrite |  |
| corpus/serde_roundtrip | 414/6/1 | 414/6/1 | 410/6/1 | 352/6/1 | 352/6/1 | 0.8502 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/sha256_words | 452/24/6 | 443/24/6 | 452/24/6 | 452/24/6 | 452/24/6 | 1.0 | - | - | unsupported |  |
| corpus/sha512_block | 1238/128/842 | 638/61/307 | 1238/128/842 | 1238/128/842 | 1238/128/842 | 1.0 | - | - | unsupported |  |
| corpus/shifts_pow2 | 254/31/1 | 208/15/1 | 233/31/1 | 209/31/4 | 209/31/4 | 0.8228 | - | - | certified (o2, skip 0) |  |
| corpus/sint_ops | 767/95/50 | 767/95/50 | 767/95/50 | 762/95/50 | 762/95/50 | 0.9935 | - | - | superopt |  |
| corpus/small_checks | 46/2/19 | 46/2/19 | 42/0/20 | 42/0/20 | 46/2/19 | 1.0 | - | - | no-rewrite |  |
| corpus/sn_addresses | 84/15/3 | 84/15/3 | 84/15/3 | 82/15/3 | 82/15/3 | 0.9762 | - | - | superopt |  |
| corpus/sn_calls | 272/6/3 | 272/6/3 | 282/6/3 | 267/6/3 | 267/6/3 | 0.9816 | - | - | certified (o2, skip 0) |  |
| corpus/sn_cheatcode | 40/1/13 | 40/1/13 | 40/1/13 | 40/1/13 | 40/1/13 | 1.0 | - | - | unsupported |  |
| corpus/sn_events | 42/0/40 | 42/0/40 | 42/0/40 | 42/0/40 | 42/0/40 | 1.0 | - | - | no-rewrite |  |
| corpus/sn_exec_info | 23/0/70 | 23/0/70 | 23/0/70 | 23/0/70 | 23/0/70 | 1.0 | - | - | no-rewrite |  |
| corpus/sn_secp256k1 | 30/0/85 | 30/0/74 | 30/0/85 | 30/0/85 | 30/0/85 | 1.0 | - | - | no-rewrite |  |
| corpus/sn_secp256r1 | 30/0/85 | 30/0/74 | 30/0/85 | 30/0/85 | 30/0/85 | 1.0 | - | - | no-rewrite |  |
| corpus/sn_storage | 43/3/154 | 43/3/153 | 43/3/154 | 43/3/154 | 43/3/154 | 1.0 | - | - | no-rewrite |  |
| corpus/snapshots_bytes31 | 49/0/2 | 49/0/2 | 49/0/2 | 48/0/2 | 48/0/2 | 0.9796 | - | - | superopt |  |
| corpus/span_slice | 190/11/1 | 190/11/1 | 190/11/1 | 190/11/1 | 190/11/1 | 1.0 | - | - | no-rewrite |  |
| corpus/storage_roundtrip | 17/3/10 | 17/3/10 | 17/3/10 | 17/3/10 | 17/3/10 | 1.0 | - | - | no-rewrite |  |
| corpus/struct_option | 92/11/31 | 92/11/31 | 92/11/31 | 92/11/31 | 92/11/31 | 1.0 | - | - | no-rewrite |  |
| corpus/tuple_struct | 55/8/9 | 55/8/9 | 55/8/9 | 54/8/9 | 54/8/9 | 0.9818 | - | - | superopt |  |
| corpus/tx_nonce_hash | 977/19/53 | 975/19/59 | 1012/19/53 | 957/19/53 | 957/19/53 | 0.9795 | - | - | certified (o2, skip 0) |  |
| corpus/u128_math | 65/16/11 | 42/7/16 | 65/16/11 | 65/16/11 | 65/16/11 | 1.0 | - | - | superopt |  |
| corpus/u16_math | 3159/584/1 | 2377/374/1 | 3159/584/1 | 3159/584/1 | 3159/584/1 | 1.0 | - | - | no-rewrite |  |
| corpus/u256_checked_math | 1399/237/92 | 1333/237/74 | 1402/237/92 | 1368/237/92 | 1368/237/92 | 0.9778 | - | - | certified (o2, skip 0) + superopt |  |
| corpus/u256_divmod | 3814/986/1 | 3814/986/1 | 3814/986/1 | 3814/986/1 | 3814/986/1 | 1.0 | - | - | no-rewrite |  |
| corpus/u256_inv_mod | 1234/392/256 | 1176/378/251 | 1234/392/256 | 1228/392/256 | 1228/392/256 | 0.9951 | - | - | superopt |  |
| corpus/u256_math | 262/64/22 | 245/64/20 | 262/64/22 | 259/64/22 | 259/64/22 | 0.9885 | - | - | superopt |  |
| corpus/u256_muldiv | 1035/297/55 | 861/255/42 | 1035/297/55 | 1019/297/55 | 1019/297/55 | 0.9845 | - | - | superopt |  |
| corpus/u32_math | 38/9/9 | 21/4/5 | 29/6/1 | 29/6/1 | 38/9/9 | 1.0 | - | - | no-rewrite |  |
| corpus/u512_divmod | 330/99/9 | 272/85/4 | 330/99/9 | 324/99/9 | 324/99/9 | 0.9818 | - | - | superopt |  |
| corpus/u64_math | 30/4/12 | 26/3/13 | 27/3/12 | 26/3/12 | 29/4/12 | 0.9667 | - | - | superopt |  |
| corpus/u8_math | 71/12/10 | 60/11/2 | 67/11/2 | 66/11/2 | 70/12/10 | 0.9859 | - | - | superopt |  |
| corpus/uint_narrow | 335/63/46 | 331/63/46 | 335/63/46 | 335/63/46 | 335/63/46 | 1.0 | - | - | no-rewrite |  |
| corpus/unreachable_branch | 6/0/1 | 6/0/1 | 6/0/1 | 6/0/1 | 6/0/1 | 1.0 | - | - | no-rewrite |  |
| corpus/wide_mul | 45/10/9 | 45/10/9 | 45/10/9 | 45/10/9 | 45/10/9 | 1.0 | - | - | no-rewrite |  |
| programs/bubble_sort | 276239/17577/1 | 227536/17482/1 | 275211/17292/1 | 274358/17292/6 | 276239/17577/1 | 1.0 | - | - | certified (o2, skip 0) |  |
| programs/dict_heavy | 46008/8446/804 | 46008/8446/804 | 45980/8446/804 | 45949/8446/804 | 45949/8446/804 | 0.9987 | - | - | certified (o2, skip 0) |  |
| programs/ec_scalar_chain | 474/0/1 | 474/0/1 | 404/0/1 | 364/0/1 | 364/0/1 | 0.7679 | - | - | certified (o2, skip 0) |  |
| programs/fib_iterative | 50014/0/1 | 50014/0/1 | 40021/0/1 | 30025/0/4 | 30025/0/4 | 0.6003 | - | - | certified (o2, skip 0) |  |
| programs/fib_u128 | 7653/946/1 | 7296/844/1 | 7653/946/1 | 7653/946/1 | 7653/946/1 | 1.0 | - | - | no-rewrite |  |
| programs/pedersen_chain | 3092/0/1 | 3091/0/1 | 2585/0/1 | 2329/0/1 | 2329/0/1 | 0.7532 | - | - | certified (o2, skip 0) |  |
| programs/poseidon_chain | 3863/0/1 | 3863/0/1 | 3358/0/1 | 3102/0/1 | 3102/0/1 | 0.803 | - | - | certified (o2, skip 0) |  |
| programs/sha256_block | 5516/515/2 | 5494/515/2 | 5516/515/2 | 5516/515/2 | 5516/515/2 | 1.0 | - | - | unsupported |  |
| programs/u256_mulmod | 68024/19800/1601 | 56424/17000/601 | 66834/19800/1601 | 64838/19800/1601 | 64838/19800/1601 | 0.9532 | - | - | certified (o2, skip 0) + superopt |  |
| programs/u512_divmod_chain | 13391/4000/277 | 11071/3440/121 | 13391/4000/277 | 13195/4000/277 | 13195/4000/277 | 0.9854 | - | - | superopt |  |
| parity/array_sort | 94895/4161/2947 | 69041/4099/2 | 94595/4161/2947 | 10972/511/2 | 10972/511/2 | 0.1156 | 100907/3907/62 | 0.1087 | guarded + fold |  |
| parity/dict_transfers | 8271/1204/761 | 6799/628/937 | 8258/1204/761 | 44/5/1 | 44/5/1 | 0.0053 | 8063/416/0 | 0.0055 | guarded + fold |  |
| parity/div12289 | 10770/1791/1 | 10258/1791/1 | 10010/1791/1 | 248/56/1 | 248/56/1 | 0.023 | 7953/1280/2 | 0.0312 | guarded + fold |  |
| parity/felt_loop | 8011/0/1 | 8011/0/1 | 6013/0/1 | 422/0/1 | 422/0/1 | 0.0527 | 5009/0/0 | 0.0842 | certified (o2, skip 0) + power |  |
| parity/fib | 8023/1/1 | 8023/1/1 | 7027/1/1 | 568/0/1 | 568/0/1 | 0.0708 | 4008/0/0 | 0.1417 | certified (o2, skip 0) + power |  |
| parity/fib_rec | 177712/0/10947 | 177712/0/10947 | 177712/0/10947 | 63/0/1 | 63/0/1 | 0.0004 | 177713/0/10946 | 0.0004 | guarded + fold |  |
| parity/pedersen_chain | 654/0/1 | 654/0/1 | 529/0/1 | 417/0/1 | 417/0/1 | 0.6376 | 460/0/0 | 0.9065 | certified (o2, skip 0) + unroll |  |
| parity/poseidon_chain | 782/0/1 | 782/0/1 | 657/0/1 | 482/0/1 | 482/0/1 | 0.6164 | 526/0/0 | 0.9163 | certified (o2, skip 0) + unroll |  |
| parity/recurrence | 6424/1281/1 | 5912/1281/1 | 6172/1281/1 | 93/10/1 | 93/10/1 | 0.0145 | 3852/768/2 | 0.0241 | guarded + fold |  |
| parity/u128_checked | 20126/4201/2701 | 12626/1501/2701 | 12030/1501/2701 | 38/2/1 | 38/2/1 | 0.0019 | 9612/1200/0 | 0.004 | guarded + fold |  |
| parity/u256_arith | 5367/1089/394 | 5071/1089/362 | 5212/1089/394 | 37/7/1 | 37/7/1 | 0.0069 | 8272/1120/0 | 0.0045 | guarded + fold |  |
| o1/felt_loop | 8011/0/1 | 8011/0/1 | 6013/0/1 | 422/0/1 | 422/0/1 | 0.0527 | 4011/0/0 | 0.1052 | certified (o2, skip 0) + power |  |
| o1/fib | 8023/1/1 | 8023/1/1 | 7027/1/1 | 568/0/1 | 568/0/1 | 0.0708 | 3012/0/0 | 0.1886 | certified (o2, skip 0) + power |  |
| o1/recurrence | 6406/1276/1 | 5896/1276/1 | 4625/766/1 | 93/10/1 | 93/10/1 | 0.0145 | 2831/768/0 | 0.0329 | guarded + fold |  |
| o1/u128_checked | 20124/4201/2701 | 12624/1501/2701 | 12628/1501/2701 | 38/2/1 | 38/2/1 | 0.0019 | 6614/1800/0 | 0.0057 | guarded + fold |  |
| o1/div12289 | 10768/1791/1 | 10256/1791/1 | 10518/1791/1 | 248/56/1 | 248/56/1 | 0.023 | 4627/1792/0 | 0.0536 | guarded + fold |  |
| o1/pedersen_chain | 654/0/1 | 654/0/1 | 529/0/1 | 417/0/1 | 417/0/1 | 0.6376 | 463/0/0 | 0.9006 | certified (o2, skip 0) + unroll |  |
| o1/poseidon_chain | 782/0/1 | 782/0/1 | 657/0/1 | 482/0/1 | 482/0/1 | 0.6164 | 529/0/0 | 0.9112 | certified (o2, skip 0) + unroll |  |
| ccc/ccc_blake2s | 2514/1/17 | 2514/1/17 | 2514/1/17 | 2514/1/17 | 2514/1/17 | 1.0 | - | - | unsupported |  |
| ccc/ccc_division | 16/3/1 | 14/3/1 | 16/3/1 | 16/3/1 | 16/3/1 | 1.0 | - | - | no-rewrite |  |
| ccc/ccc_residue | 8216/1281/1 | 7704/1281/1 | 7964/1281/1 | 6427/1281/1 | 6427/1281/1 | 0.7823 | - | - | certified (o2_checked, skip 0) |  |
| ccc/ccc_transfer_batch | 4952/383/482 | 3832/351/98 | 4866/383/482 | 4419/383/484 | 4419/383/484 | 0.8924 | - | - | certified (o2, skip 0) + superopt |  |

### O2 loop refusal counts

- 3 × `pc N reached with two ap offsets (N, N)`
- 1 × `recursive call to the function at N`

## metered

Measured 132 programs and skipped 0.

| Variant | Programs compared | Step ratio vs upstream, geometric mean |
|---|---:|---:|
| fork | 132 | 0.939 |
| o1 | 132 | 0.9671 |
| hairy | 132 | 0.94 |
| hairy_strict | 132 | 1.0 |

Strict used fewer steps than upstream on 0 programs and more on 0.
Hairy used fewer steps than upstream on 51 programs and more on 3. The checker accepted O2 changes to 42 functions in this variant.

| program | upstream | fork | o1 | hairy | strict | strict/up | Cairo 0 | strict/C0 | Rewrite for hairy | gas up → hairy |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| corpus/account_multisig | 1668/54/63 | 1668/54/63 | 1668/54/63 | 1668/54/63 | 1668/54/63 | 1.0 | - | - | no-rewrite | 192430 → 192430 (gas-exact) |
| corpus/amm_swap | 3116/695/226 | 1844/371/241 | 3116/695/226 | 3116/695/226 | 3116/695/226 | 1.0 | - | - | no-rewrite | 384120 → 384120 (gas-exact) |
| corpus/ap_revocation | 7/0/1 | 7/0/1 | 7/0/1 | 7/0/1 | 7/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/array_ops | 1291/130/1 | 1291/130/1 | 1260/130/1 | 1145/130/5 | 1291/130/1 | 1.0 | - | - | certified (o2, skip 0) | 138100 → 135000 (gas-monotone) |
| corpus/bitwise_ops | 20/0/1 | 18/0/1 | 20/0/1 | 20/0/1 | 20/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/bitwise_u256 | 439/10/6 | 439/10/6 | 407/10/6 | 407/10/6 | 439/10/6 | 1.0 | - | - | no-rewrite | 75982 → 72782 (gas-monotone) |
| corpus/blake_blocks | 46/0/1 | 46/0/1 | 46/0/1 | 46/0/1 | 46/0/1 | 1.0 | - | - | unsupported | unmeasured |
| corpus/blake_guarantees | 116/0/1 | 116/0/1 | 116/0/1 | 116/0/1 | 116/0/1 | 1.0 | - | - | unsupported | unmeasured |
| corpus/boolean_ops | 27/0/1 | 27/0/1 | 27/0/1 | 27/0/1 | 27/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/bounded_guarantees | 67/16/1 | 67/16/1 | 67/16/1 | 67/16/1 | 67/16/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/bounded_nonzero | 5/0/1 | 5/0/1 | 5/0/1 | 5/0/1 | 5/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/boxed_enum_gas | 26/1/1 | 26/1/1 | 26/1/1 | 26/1/1 | 26/1/1 | 1.0 | - | - | unsupported | 2580 → 2580 (gas-exact) |
| corpus/boxes_spans | 167/7/10 | 167/7/10 | 167/7/10 | 167/7/10 | 167/7/10 | 1.0 | - | - | unsupported | 18110 → 18110 (gas-exact) |
| corpus/byte_array | 1862/259/3 | 1503/180/3 | 1626/180/3 | 1626/180/3 | 1862/259/3 | 1.0 | - | - | no-rewrite | 204540 → 175410 (gas-monotone) |
| corpus/bytes31_ops | 2779/438/78 | 2717/438/78 | 2717/438/78 | 2717/438/78 | 2779/438/78 | 1.0 | - | - | no-rewrite | 316770 → 310570 (gas-monotone) |
| corpus/circuit_failure | 128/0/1 | 128/0/1 | 128/0/1 | 128/0/1 | 128/0/1 | 1.0 | - | - | unsupported | unmeasured |
| corpus/circuit_inverse | 101/0/20 | 101/0/20 | 101/0/20 | 101/0/20 | 101/0/20 | 1.0 | - | - | unsupported | unmeasured |
| corpus/circuit_modmul | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 1.0 | - | - | unsupported | unmeasured |
| corpus/circuit_shared | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 108/0/20 | 1.0 | - | - | unsupported | unmeasured |
| corpus/closures | 638/79/1 | 582/60/1 | 562/79/1 | 514/79/12 | 638/79/1 | 1.0 | - | - | certified (o2, skip 0) | 69230 → 61630 (gas-monotone) |
| corpus/conversions | 46/3/1 | 46/3/1 | 46/3/1 | 46/3/1 | 46/3/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/debug_branch | 7/0/4 | 7/0/4 | 7/0/4 | 7/0/4 | 7/0/4 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/dict_entries | 152/9/2 | 151/9/2 | 152/9/2 | 152/9/2 | 152/9/2 | 1.0 | - | - | no-rewrite | 21520 → 21520 (gas-exact) |
| corpus/dict_entry | 906/116/74 | 874/116/74 | 906/116/74 | 906/116/74 | 906/116/74 | 1.0 | - | - | no-rewrite | 108550 → 108550 (gas-exact) |
| corpus/dict_felt | 2407/414/44 | 2407/414/44 | 2407/414/44 | 2407/414/44 | 2407/414/44 | 1.0 | - | - | no-rewrite | 281210 → 281210 (gas-exact) |
| corpus/div_rem | 54/15/11 | 33/9/1 | 54/15/11 | 54/15/11 | 54/15/11 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/ec_ops | 57/0/2 | 57/0/2 | 57/0/2 | 57/0/2 | 57/0/2 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/ec_points | 115/3/1 | 115/3/1 | 115/3/1 | 115/3/1 | 115/3/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/enum_payloads | 241/10/16 | 241/10/16 | 241/10/16 | 241/10/16 | 241/10/16 | 1.0 | - | - | no-rewrite | 24850 → 24850 (gas-exact) |
| corpus/erc20_allowance | 898/54/31 | 879/48/19 | 898/54/31 | 898/54/31 | 898/54/31 | 1.0 | - | - | no-rewrite | 109742 → 109742 (gas-exact) |
| corpus/erc20_event_serde | 432/21/1 | 432/21/1 | 414/21/1 | 385/21/7 | 432/21/1 | 1.0 | - | - | certified (o2, skip 1) | 44570 → 42770 (gas-monotone) |
| corpus/erc20_supply_u256 | 454/22/57 | 396/22/35 | 454/22/57 | 454/22/57 | 454/22/57 | 1.0 | - | - | no-rewrite | 52890 → 52890 (gas-exact) |
| corpus/erc20_transfer | 675/48/37 | 663/44/27 | 675/48/37 | 675/48/37 | 675/48/37 | 1.0 | - | - | no-rewrite | 78610 → 78610 (gas-exact) |
| corpus/felt_arith | 14/0/1 | 14/0/1 | 14/0/1 | 14/0/1 | 14/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/felt_compare | 294/25/45 | 272/25/33 | 294/25/45 | 294/25/45 | 294/25/45 | 1.0 | - | - | no-rewrite | 31490 → 31490 (gas-exact) |
| corpus/felt_div | 194/12/1 | 194/12/1 | 172/12/1 | 172/12/1 | 194/12/1 | 1.0 | - | - | refused | 24540 → 22340 (gas-monotone) |
| corpus/forward_snapshots | 37/0/7 | 37/0/7 | 37/0/7 | 37/0/7 | 37/0/7 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/gas_balance | 4/0/1 | 4/0/1 | 4/0/1 | 4/0/1 | 4/0/1 | 1.0 | - | - | no-rewrite | 300 → 300 (gas-exact) |
| corpus/gas_with_builtins | 25/0/6 | 25/0/6 | 25/0/6 | 25/0/6 | 25/0/6 | 1.0 | - | - | no-rewrite | 10500 → 10500 (gas-exact) |
| corpus/generics_traits | 143/10/1 | 143/10/1 | 142/10/1 | 147/10/9 | 143/10/1 | 1.0 | - | - | certified (o2, skip 0) | 14900 → 14800 (gas-monotone) |
| corpus/hash_mix | 123/2/6 | 123/2/6 | 123/2/6 | 123/2/6 | 123/2/6 | 1.0 | - | - | no-rewrite | 21913 → 21913 (gas-exact) |
| corpus/i128_math | 375/77/93 | 375/77/93 | 375/77/93 | 375/77/93 | 375/77/93 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/i128_ops | 238/20/20 | 238/20/20 | 238/20/20 | 238/20/20 | 238/20/20 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/i8_math | 76/14/19 | 76/14/19 | 76/14/19 | 76/14/19 | 76/14/19 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/insertion_sort | 1764/96/82 | 1733/96/82 | 1764/96/82 | 1764/96/82 | 1764/96/82 | 1.0 | - | - | no-rewrite | 183830 → 183830 (gas-exact) |
| corpus/int_consts | 28/0/1 | 28/0/1 | 28/0/1 | 28/0/1 | 28/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/integer_sqrt | 67/17/12 | 65/16/11 | 65/16/12 | 65/16/12 | 67/17/12 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/keccak_u256 | 566/60/13 | 454/32/17 | 558/59/13 | 558/59/13 | 566/60/13 | 1.0 | - | - | no-rewrite | 265482 → 264612 (gas-monotone) |
| corpus/legacy_constants | 3/0/1 | 3/0/1 | 3/0/1 | 3/0/1 | 3/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/loop_break | 14627/1974/1 | 12691/1974/1 | 12770/1974/1 | 10930/1974/113 | 14627/1974/1 | 1.0 | - | - | certified (o2, skip 0) | 1600780 → 1415080 (gas-monotone) |
| corpus/loop_sum | 4205/598/1 | 4205/598/1 | 4004/597/1 | 3419/597/7 | 4205/598/1 | 1.0 | - | - | certified (o2, skip 0) | 462260 → 442090 (gas-monotone) |
| corpus/match_enum | 69/4/41 | 69/4/41 | 69/4/41 | 69/4/41 | 69/4/41 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/merkle_claim | 563/55/27 | 524/55/27 | 559/55/27 | 559/55/27 | 563/55/27 | 1.0 | - | - | no-rewrite | 134490 → 134090 (gas-monotone) |
| corpus/multicall_calldata | 516/34/8 | 512/34/8 | 507/34/8 | 505/34/12 | 516/34/8 | 1.0 | - | - | certified (o2, skip 0) | 54820 → 53920 (gas-monotone) |
| corpus/mutual_recursion | 4722/285/1 | 4722/285/1 | 4722/285/1 | 4722/285/1 | 4722/285/1 | 1.0 | - | - | no-rewrite | 492050 → 492050 (gas-exact) |
| corpus/nested_arrays | 709/61/1 | 709/61/1 | 655/61/1 | 658/61/94 | 709/61/1 | 1.0 | - | - | certified (o2, skip 0) | 75070 → 69670 (gas-monotone) |
| corpus/nullable_box | 99/6/1 | 99/6/1 | 99/6/1 | 99/6/1 | 99/6/1 | 1.0 | - | - | unsupported | 10220 → 10220 (gas-exact) |
| corpus/option_result | 282/26/48 | 250/22/1 | 280/26/48 | 281/26/80 | 282/26/48 | 1.0 | - | - | certified (o2_checked, skip 0) | 35090 → 34890 (gas-monotone) |
| corpus/panic_message | 486/43/91 | 483/42/91 | 482/43/91 | 492/43/109 | 486/43/91 | 1.0 | - | - | certified (o2, skip 0) | 59630 → 59230 (gas-monotone) |
| corpus/panic_path | 13/0/1 | 13/0/1 | 13/0/1 | 13/0/1 | 13/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/pedersen_hash | 198/9/6 | 195/9/6 | 190/9/6 | 190/9/6 | 198/9/6 | 1.0 | - | - | no-rewrite | 52730 → 51930 (gas-monotone) |
| corpus/poseidon_hash | 144/3/6 | 144/3/6 | 144/3/6 | 144/3/6 | 144/3/6 | 1.0 | - | - | no-rewrite | 16474 → 16474 (gas-exact) |
| corpus/qm31_ops | 58/10/1 | 58/10/1 | 58/10/1 | 58/10/1 | 58/10/1 | 1.0 | - | - | unsupported | unmeasured |
| corpus/range_iterator | 259/17/1 | 259/17/1 | 248/17/1 | 223/17/3 | 259/17/1 | 1.0 | - | - | certified (o2, skip 0) | 26990 → 25890 (gas-monotone) |
| corpus/range_signed | 331/25/1 | 331/25/1 | 310/25/1 | 255/25/1 | 331/25/1 | 1.0 | - | - | certified (o2, skip 0) | 34750 → 32650 (gas-monotone) |
| corpus/recursion_fib | 35742/1973/988 | 35742/1973/988 | 35742/1973/988 | 35742/1973/988 | 35742/1973/988 | 1.0 | - | - | no-rewrite | 3722080 → 3722080 (gas-exact) |
| corpus/serde_roundtrip | 554/30/1 | 554/30/1 | 534/30/1 | 501/30/13 | 554/30/1 | 1.0 | - | - | certified (o2, skip 0) | 57400 → 55400 (gas-monotone) |
| corpus/sha256_words | 586/50/14 | 577/50/14 | 586/50/14 | 586/50/14 | 586/50/14 | 1.0 | - | - | unsupported | 1788786 → 1788786 (gas-exact) |
| corpus/sha512_block | 2574/266/1731 | 1398/132/661 | 2574/266/1731 | 2574/266/1731 | 2574/266/1731 | 1.0 | - | - | unsupported | 5266695 → 5266695 (gas-exact) |
| corpus/shifts_pow2 | 313/45/1 | 267/29/1 | 289/45/1 | 289/45/1 | 313/45/1 | 1.0 | - | - | no-rewrite | 35133 → 32733 (gas-monotone) |
| corpus/sint_ops | 767/95/50 | 767/95/50 | 767/95/50 | 767/95/50 | 767/95/50 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/small_checks | 46/2/19 | 46/2/19 | 42/0/20 | 42/0/20 | 46/2/19 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/sn_addresses | 84/15/3 | 84/15/3 | 84/15/3 | 84/15/3 | 84/15/3 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/sn_calls | 328/15/3 | 328/15/3 | 323/15/3 | 340/15/11 | 328/15/3 | 1.0 | - | - | certified (o2, skip 0) | 295770 → 295270 (gas-monotone) |
| corpus/sn_cheatcode | 46/1/30 | 46/1/30 | 46/1/30 | 46/1/30 | 46/1/30 | 1.0 | - | - | unsupported | 15710 → 15710 (gas-exact) |
| corpus/sn_events | 105/0/1 | 105/0/1 | 105/0/1 | 105/0/1 | 105/0/1 | 1.0 | - | - | no-rewrite | 47400 → 47400 (gas-exact) |
| corpus/sn_exec_info | 105/0/78 | 105/0/78 | 105/0/78 | 105/0/78 | 105/0/78 | 1.0 | - | - | no-rewrite | 69470 → 69470 (gas-exact) |
| corpus/sn_secp256k1 | 164/4/20 | 144/4/18 | 164/4/20 | 164/4/20 | 164/4/20 | 1.0 | - | - | no-rewrite | 13169402 → 13169402 (gas-exact) |
| corpus/sn_secp256r1 | 164/4/20 | 144/4/18 | 164/4/20 | 164/4/20 | 164/4/20 | 1.0 | - | - | no-rewrite | 13169402 → 13169402 (gas-exact) |
| corpus/sn_storage | 273/15/10 | 272/15/10 | 273/15/10 | 273/15/10 | 273/15/10 | 1.0 | - | - | no-rewrite | 223430 → 223430 (gas-exact) |
| corpus/snapshots_bytes31 | 49/0/2 | 49/0/2 | 49/0/2 | 49/0/2 | 49/0/2 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/span_slice | 221/16/1 | 209/16/1 | 221/16/1 | 221/16/1 | 221/16/1 | 1.0 | - | - | no-rewrite | 23120 → 23120 (gas-exact) |
| corpus/storage_roundtrip | 17/3/10 | 17/3/10 | 17/3/10 | 17/3/10 | 17/3/10 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/struct_option | 92/11/31 | 92/11/31 | 92/11/31 | 92/11/31 | 92/11/31 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/tuple_struct | 55/8/9 | 55/8/9 | 55/8/9 | 55/8/9 | 55/8/9 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/tx_nonce_hash | 1228/38/60 | 1225/38/65 | 1228/38/60 | 1228/38/60 | 1228/38/60 | 1.0 | - | - | no-rewrite | 140741 → 140741 (gas-exact) |
| corpus/u128_math | 65/16/11 | 42/7/16 | 65/16/11 | 65/16/11 | 65/16/11 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u16_math | 3721/696/1 | 2939/486/1 | 3721/696/1 | 3721/696/1 | 3721/696/1 | 1.0 | - | - | no-rewrite | 420720 → 420720 (gas-exact) |
| corpus/u256_checked_math | 1474/243/97 | 1408/243/79 | 1470/243/97 | 1470/243/97 | 1474/243/97 | 1.0 | - | - | no-rewrite | 203850 → 203450 (gas-monotone) |
| corpus/u256_divmod | 4111/1045/1 | 4111/1045/1 | 4111/1045/1 | 4111/1045/1 | 4111/1045/1 | 1.0 | - | - | no-rewrite | 488150 → 488150 (gas-exact) |
| corpus/u256_inv_mod | 1234/392/256 | 1176/378/251 | 1234/392/256 | 1234/392/256 | 1234/392/256 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u256_math | 262/64/22 | 245/64/20 | 262/64/22 | 262/64/22 | 262/64/22 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u256_muldiv | 1035/297/55 | 861/255/42 | 1035/297/55 | 1035/297/55 | 1035/297/55 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u32_math | 38/9/9 | 21/4/5 | 29/6/1 | 29/6/1 | 38/9/9 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u512_divmod | 330/99/9 | 272/85/4 | 330/99/9 | 330/99/9 | 330/99/9 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u64_math | 30/4/12 | 26/3/13 | 27/3/12 | 27/3/12 | 30/4/12 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/u8_math | 71/12/10 | 60/11/2 | 67/11/2 | 67/11/2 | 71/12/10 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/uint_narrow | 335/63/46 | 331/63/46 | 335/63/46 | 335/63/46 | 335/63/46 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/unreachable_branch | 6/0/1 | 6/0/1 | 6/0/1 | 6/0/1 | 6/0/1 | 1.0 | - | - | no-rewrite | unmeasured |
| corpus/wide_mul | 45/10/9 | 45/10/9 | 45/10/9 | 45/10/9 | 45/10/9 | 1.0 | - | - | no-rewrite | unmeasured |
| programs/bubble_sort | 319224/26210/1 | 270521/26115/1 | 318187/25925/1 | 317444/25925/14 | 319224/26210/1 | 1.0 | - | - | certified (o2_r3, skip 0) | 33757000 → 33633350 (gas-monotone) |
| programs/dict_heavy | 48212/8880/804 | 48212/8880/804 | 48150/8880/804 | 48150/8880/804 | 48212/8880/804 | 1.0 | - | - | no-rewrite | 5548010 → 5541810 (gas-monotone) |
| programs/ec_scalar_chain | 717/21/6 | 717/21/6 | 641/21/6 | 641/21/6 | 717/21/6 | 1.0 | - | - | no-rewrite | 154770 → 147170 (gas-monotone) |
| programs/fib_iterative | 75025/5001/1 | 75025/5001/1 | 65029/5001/1 | 50045/5001/5 | 75025/5001/1 | 1.0 | - | - | certified (o2, skip 0) | 7852470 → 6852870 (gas-monotone) |
| programs/fib_u128 | 9159/1247/1 | 8802/1145/1 | 9159/1247/1 | 9159/1247/1 | 9159/1247/1 | 1.0 | - | - | no-rewrite | 1003090 → 1003090 (gas-exact) |
| programs/pedersen_chain | 5934/257/6 | 5930/257/6 | 5422/257/6 | 5422/257/6 | 5934/257/6 | 1.0 | - | - | no-rewrite | 1648090 → 1596890 (gas-monotone) |
| programs/poseidon_chain | 6706/257/6 | 6706/257/6 | 6194/257/6 | 6194/257/6 | 6706/257/6 | 1.0 | - | - | no-rewrite | 814186 → 762986 (gas-monotone) |
| programs/sha256_block | 6954/807/130 | 6940/807/130 | 6954/807/130 | 6954/807/130 | 6954/807/130 | 1.0 | - | - | unsupported | 15411191 → 15411191 (gas-exact) |
| programs/u256_mulmod | 68840/20001/1601 | 57240/17201/601 | 67640/20001/1601 | 66652/20001/1845 | 68840/20001/1601 | 1.0 | - | - | certified (o2, skip 0) | 8393970 → 8273970 (gas-monotone) |
| programs/u512_divmod_chain | 13598/4041/277 | 11278/3481/121 | 13598/4041/277 | 13598/4041/277 | 13598/4041/277 | 1.0 | - | - | no-rewrite | 1664570 → 1664570 (gas-exact) |
| parity/array_sort | 115959/8386/2947 | 86199/8324/2 | 115643/8386/2947 | 114970/8386/2960 | 115959/8386/2947 | 1.0 | - | - | certified (o2, skip 0) | 12212280 → 12180680 (gas-monotone) |
| parity/dict_transfers | 8675/1303/761 | 7203/727/937 | 8651/1303/761 | 8651/1303/761 | 8675/1303/761 | 1.0 | - | - | no-rewrite | 982250 → 979850 (gas-monotone) |
| parity/div12289 | 11800/2048/1 | 11288/2048/1 | 11035/2048/1 | 9772/2048/25 | 11800/2048/1 | 1.0 | - | - | certified (o2_checked, skip 0) | 1323260 → 1246760 (gas-monotone) |
| parity/felt_loop | 13024/1001/1 | 13024/1001/1 | 11024/1001/1 | 9031/1001/3 | 13024/1001/1 | 1.0 | - | - | certified (o2, skip 0) | 1372370 → 1172370 (gas-monotone) |
| parity/fib | 13032/1002/1 | 13032/1002/1 | 12032/1002/1 | 8043/1002/1 | 13032/1002/1 | 1.0 | - | - | certified (o2, skip 0) | 1373240 → 1273240 (gas-monotone) |
| parity/fib_rec | 396621/21891/10947 | 396621/21891/10947 | 396621/21891/10947 | 396621/21891/10947 | 396621/21891/10947 | 1.0 | - | - | no-rewrite | 41303830 → 41303830 (gas-exact) |
| parity/pedersen_chain | 1383/65/6 | 1383/65/6 | 1255/65/6 | 1255/65/6 | 1383/65/6 | 1.0 | - | - | no-rewrite | 401950 → 389150 (gas-monotone) |
| parity/poseidon_chain | 1511/65/6 | 1511/65/6 | 1383/65/6 | 1383/65/6 | 1511/65/6 | 1.0 | - | - | no-rewrite | 186974 → 174174 (gas-monotone) |
| parity/recurrence | 7454/1538/1 | 6942/1538/1 | 7198/1538/1 | 5674/1538/12 | 7454/1538/1 | 1.0 | - | - | certified (o2_r3, skip 0) | 852960 → 827360 (gas-monotone) |
| parity/u128_checked | 21332/4502/2701 | 13832/1802/2701 | 13232/1802/2701 | 11743/1802/2735 | 21332/4502/2701 | 1.0 | - | - | certified (o2_checked, skip 0) | 2748240 → 1749240 (gas-monotone) |
| parity/u256_arith | 5501/1122/394 | 5205/1122/362 | 5341/1122/394 | 5162/1122/511 | 5501/1122/394 | 1.0 | - | - | certified (o2_checked, skip 0) | 661990 → 645990 (gas-monotone) |
| o1/felt_loop | 13024/1001/1 | 13024/1001/1 | 11024/1001/1 | 9031/1001/3 | 13024/1001/1 | 1.0 | - | - | certified (o2, skip 0) | 1372370 → 1172370 (gas-monotone) |
| o1/fib | 13032/1002/1 | 13032/1002/1 | 12032/1002/1 | 8043/1002/1 | 13032/1002/1 | 1.0 | - | - | certified (o2, skip 0) | 1373240 → 1273240 (gas-monotone) |
| o1/recurrence | 7436/1533/1 | 6926/1533/1 | 5651/1023/1 | 4133/1023/8 | 7436/1533/1 | 1.0 | - | - | certified (o2_r3, skip 0) | 850810 → 636610 (gas-monotone) |
| o1/u128_checked | 21330/4502/2701 | 13830/1802/2701 | 13830/1802/2701 | 11743/1802/2735 | 21330/4502/2701 | 1.0 | - | - | certified (o2_checked, skip 0) | 2748040 → 1809040 (gas-monotone) |
| o1/div12289 | 11798/2048/1 | 11286/2048/1 | 11543/2048/1 | 9772/2048/25 | 11798/2048/1 | 1.0 | - | - | certified (o2_checked, skip 0) | 1323060 → 1297560 (gas-monotone) |
| o1/pedersen_chain | 1383/65/6 | 1383/65/6 | 1255/65/6 | 1255/65/6 | 1383/65/6 | 1.0 | - | - | no-rewrite | 401950 → 389150 (gas-monotone) |
| o1/poseidon_chain | 1511/65/6 | 1511/65/6 | 1383/65/6 | 1383/65/6 | 1511/65/6 | 1.0 | - | - | no-rewrite | 186974 → 174174 (gas-monotone) |
| ccc/ccc_blake2s | 3140/66/23 | 3140/66/23 | 3140/66/23 | 3140/66/23 | 3140/66/23 | 1.0 | - | - | unsupported | 525666 → 525666 (gas-exact) |
| ccc/ccc_division | 16/3/1 | 14/3/1 | 16/3/1 | 16/3/1 | 16/3/1 | 1.0 | - | - | no-rewrite | unmeasured |
| ccc/ccc_residue | 9246/1538/1 | 8734/1538/1 | 8990/1538/1 | 7466/1538/18 | 9246/1538/1 | 1.0 | - | - | certified (o2_checked, skip 0) | 1032160 → 1006560 (gas-monotone) |
| ccc/ccc_transfer_batch | 5738/546/482 | 4298/514/2 | 5643/546/482 | 5129/546/487 | 5738/546/482 | 1.0 | - | - | certified (o2, skip 0) | 680090 → 670590 (gas-monotone) |

### O2 loop refusal counts

- 4 × `prologue instruction is not a push: jmp rel N if [ap + N] != N, ap++; preheader: recursive`
- 2 × `prologue instruction is not a push: jmp rel N if [ap + N] != N, ap++; preheader: pc N reac`
