# M1 status: certified Sierra→CASM on a libfunc subset

Measured on `main` at commit `7c26350` (the merge of `m1/lean`, `m1/hs` and `m1/rs` plus the
integration commit), clean tree, macOS aarch64 (Apple M5 Max), 2026-12-17/18. Every number
below comes from a command listed in [Commands](#commands); nothing is estimated.

**Verdict: M1 is not exited.** The pipeline runs end to end, but `hc-check` accepts 37
forgeries that the certificate claims (a soundness gap, §5), and the exit criteria of
[13-roadmap](../spec/13-roadmap.md) are not met (§7).

## 1. The pipeline as wired

```
corpus/<case>/program.cairo
  └─ oracle (cairo-lang 2.19.6)      → pinned program.sierra.json, program.casm.json, run.json
       └─ hc-hs compile --cert-v1    → casm.json + hc-cert/sierra-casm/v1 certificate
            ├─ = pinned CASM          every field but `producer` (bytecode, pc, size, text, hints)
            ├─ = oracle certificate   byte for byte (hc-oracle cert, canonical JSON)
            └─ hc-check sierra-casm   accept
forgeries/sierra-casm/*.json (recipes over the oracle's genuine triples)
  └─ hc-check sierra-casm             every claimed forgery must be rejected
```

`make conform` runs all of it (`hc-conform verify`, `differential --checker`, the M0 envelope
round trip, `forgeries`).

## 2. Libfuncs covered

From `libfuncs/*/libfunc.toml` (287 generic libfuncs of upstream 2.19.6):

| Status | Count | Meaning |
|--------|------:|---------|
| `certified` | 30 | Lean refinement proof of upstream's implementation (`lean_module`) |
| `reproduced` | 19 | byte-identical to upstream through `hs/hc-compile` on at least one corpus program; not proved |
| `unimplemented` | 238 | |
| **covered** | **49 / 287** | certified or reproduced |

Of the 37 generic libfuncs the 8 byte-identical programs use, 18 are certified and 19 were
marked `reproduced` in this integration. Of the 28 libfuncs the roadmap names as the M1 subset,
16 are certified, 3 reproduced (`u128_guarantee_mul`, `struct_construct`,
`struct_deconstruct`) and 9 unimplemented (`u128s_from_felt252`, `store_local`, `alloc_local`,
`finalize_locals`, `withdraw_gas`, `redeposit_gas`, `revoke_ap_tracking`,
`disable_ap_tracking`, `enable_ap_tracking`).

## 3. Corpus: byte-identical / total

| Compiler | Identical to the oracle | Unsupported (declined, exit 3) | Pending | Total |
|----------|------------------------:|-------------------------------:|--------:|------:|
| Haskell (`hc-hs compile`) | **8** | 41 | 0 | 49 |
| Rust (`hc compile`) | 0 | 0 | 49 (no `compile` subcommand) | 49 |

The 8: `conversions`, `div_rem`, `felt_arith`, `match_enum`, `panic_path`, `u32_math`,
`u64_math`, `u128_math`. "Identical" means every field of the CASM artifact but `producer`:
bytecode, each instruction's pc, size and text (hint lines included), and each hint's rendering.
The oracle itself re-verifies 49 / 49 pinned programs byte for byte (`hc-conform verify`).

First unsupported libfunc of the 41 declined programs: `redeposit_gas` 19, `alloc_local` 5,
`bounded_int_trim_max` 3, `get_builtin_costs` 2, `i64_diff` 2, and one each of `bitwise`,
`bounded_int_div_rem`, `ec_point_try_new_nz`, `i128_overflowing_sub_impl`,
`i8_overflowing_sub_impl`, `try_into_circuit_modulus`, `u128s_from_felt252`,
`u512_safe_divmod_by_u256`, `u64_sqrt`, `withdraw_gas`. Gas (`withdraw_gas`, `redeposit_gas`,
`get_builtin_costs`) and locals (`alloc_local`) account for 27 of the 41.

Sierra readers: Rust = Haskell on 49 / 49 (`sierra-sections`). `sierra-text` is PENDING in both
implementations.

## 4. Certificates

| What | Result |
|------|--------|
| Haskell v1 certificates byte-identical to the oracle's | 8 / 8 compiled programs |
| Haskell v1 certificates accepted by `hc-check sierra-casm` (against the Haskell CASM) | 8 / 8 |
| Oracle v1 certificates accepted (genuine triples, all corpus programs) | 49 / 49, all `partial` |
| Statements in those 49 certificates | 12 091: 8 215 certified, 1 405 glue (`function_call`, `return`), 2 471 uncertified; 100 hints cited |
| `complete` certificates | only the hand-made fixture `checker/test/fixtures/u128_add_call` (`checker/test`) |
| M0 `casm-encoding` envelopes (`hc-hs cert-casm`) accepted | 49 / 49 |
| Checker test-suite (`make test-lean`) | 26 ok, 0 BAD (16 accept, 10 reject) |

The claimable-size table the checker uses (inferred, not read from `type_sizes.rs`) agrees with
upstream's type sizes on every type of every corpus program where it is defined
(`rs/hc-oracle` test `claimable_sizes_agree_with_upstream`, passing).

## 5. Forgeries

595 Sierra→CASM recipes (`make forge`, one site per operator and case over 49 cases), replayed
digest-exactly, all 49 genuine triples accepted. *Claimed*: the genuine certificate claims the
edited site, so the forgery must be rejected. *Unclaimed*: the edit lies in a statement the
`partial` certificate leaves uncertified, so the certificate asserts nothing about it.

| Class | Claimed: rejected | Claimed: **ACCEPTED** | Unclaimed: rejected | Unclaimed: accepted |
|-------|------------------:|----------------------:|--------------------:|--------------------:|
| F-AP | 110 | **37** | 0 | 0 |
| F-BIND | 49 | 0 | 0 | 0 |
| F-BRANCH | 94 | 0 | 1 | 1 |
| F-ENTRY | 49 | 0 | 0 | 0 |
| F-GAS | 0 | 0 | 0 | 29 |
| F-HINT | 62 | 0 | 0 | 16 |
| F-INSTANCE | 97 | 0 | 0 | 1 |
| F-REFS | 49 | 0 | 0 | 0 |
| **Total** | **510** | **37** | **1** | **47** |

Claimed forgeries rejected: **510 / 547**. By operator (claimed / exit status of `hc-check`):

| Operator | Class | Claimed rejected | Claimed accepted | Unclaimed (accepted) |
|----------|-------|-----------------:|-----------------:|---------------------:|
| `drop-hint-assert` | F-HINT | 31 | 0 | 16 (16) |
| `cite-wrong-lemma` | F-HINT | 31 | 0 | 0 |
| `drop-ap-increment` | F-AP | 49 | 0 | 0 |
| `call-ap-change` | F-AP | 12 | **37** | 0 |
| `branch-ap-change` | F-AP | 49 | 0 | 0 |
| `retarget-jump` | F-BRANCH | 46 | 0 | 1 (1) |
| `shrink-pc-range` | F-BRANCH | 48 | 0 | 1 (0) |
| `perturb-refs-out` | F-REFS | 49 | 0 | 0 |
| `perturb-params` | F-ENTRY | 49 | 0 | 0 |
| `perturb-gas-constant` | F-GAS | 0 | 0 | 29 (29) |
| `swap-operands` | F-INSTANCE | 49 | 0 | 0 |
| `truncate-body` | F-INSTANCE | 48 | 0 | 1 (1) |
| `bind-other-programs` | F-BIND | 49 | 0 | 0 |

M0 precursor forgeries: 251 rejected (hand-written `encoding/` and `envelope/` plus F-ENCODE
mutants of the 49 genuine envelopes), 0 failures.

### Accepted claimed forgeries (soundness bug)

All 37 are `call-ap-change` (class F-AP, expected OBL-GLUE-AP): the certificate claims that a
`function_call` statement changes `ap` by one more than it does, and `hc-check` accepts.
Example, `conformance/forgeries/sierra-casm/f-ap/felt_arith.call-ap-change.json`: "statement 26
(function_call) branch 0: certificate claims ap change 12 instead of 11".

Cases: `bitwise_ops`, `bitwise_u256`, `byte_array`, `bytes31_ops`, `circuit_modmul`,
`conversions`, `dict_entry`, `dict_felt`, `div_rem`, `ec_ops`, `felt_arith`, `felt_compare`,
`felt_div`, `hash_mix`, `i128_math`, `insertion_sort`, `integer_sqrt`, `keccak_u256`,
`loop_break`, `loop_sum`, `mutual_recursion`, `nullable_box`, `panic_message`, `panic_path`,
`pedersen_hash`, `poseidon_hash`, `recursion_fib`, `sha256_words`, `u128_math`, `u16_math`,
`u256_divmod`, `u256_math`, `u32_math`, `u512_divmod`, `u64_math`, `u8_math`, `wide_mul`
(each `conformance/forgeries/sierra-casm/f-ap/<case>.call-ap-change.json`).

Cause: `checker/HairyCairoChecker/SierraCasm.lean` takes the ap change after a call from the
certificate (`outs := [(b.apChange, b.refsOut)]`) and never derives it from the callee. The
checker shifts every surviving `ap`-based reference by that amount, so a compiler that
miscomputes a callee's ap change, and reads a stale `ap`-relative cell after the call, can
present a self-consistent certificate that is accepted. The 12 rejected cases are rejected only
because the original code no longer matches the shifted references, not because the claim is
checked. This was listed as open by the Lean branch (OBL-GLUE-AP for `function_call`); the
forgeries now demonstrate it. Fix: derive each function's ap change (the sum along every path to
`ret`, or unknown) and require the call's claim to equal it. Needs review before any security
reliance on these results.

Unclaimed acceptances are not soundness failures of the checker, but they mark what `partial`
certificates leave open. The 16 accepted dropped hint assertions lie in uncertified
`withdraw_gas` (5), `withdraw_gas_all` (2) and one each of `i64_overflowing_sub_impl`,
`u128_safe_divmod`, `u16_safe_divmod`, `u32_safe_divmod`, `u128_mul_guarantee_verify`,
`bounded_int_div_rem`, `downcast`, `ec_state_init` and `circuit_failure_guarantee_verify`; the
29 perturbed gas constants all lie in `withdraw_gas` bodies. Each becomes claimed, and must be
rejected, when its libfunc is certified. Several of these libfuncs are `reproduced` by the
Haskell compiler but not proved, which is exactly the unconstrained-hint risk the checker exists
to close.

## 6. Benchmark baseline (upstream only)

`bench/results/baseline-upstream-2.19.6.json` (`make bench`, commit `7c26350`, `git_dirty`
false). Deterministic counts from the upstream runner; nothing of ours is benchmarked yet, so
every comparison is UNMEASURED. `estimated_cells` is UNCALIBRATED and not quoted.

| Group | Programs | Steps | Memory holes | range_check | range_check96 | Bytecode words | Sierra→CASM (sum of medians) | Cairo→Sierra (sum of medians) |
|-------|---------:|------:|-------------:|------------:|--------------:|---------------:|-----------------------------:|------------------------------:|
| `bench/programs` | 10 | 554 375 | 2 833 | 66 722 | 0 | 4 471 | 6 903 µs | 4 679 428 µs |
| `conformance/corpus` | 49 | 85 549 | 1 974 | 8 854 | 29 | 17 166 | 29 087 µs | 23 249 040 µs |
| **All** | **59** | **639 924** | **4 807** | **75 576** | **29** | **21 637** | **35 990 µs** | **27 928 468 µs** |

Benchmark programs:

| Program | Status | Steps | Holes | range_check | Bytecode | Other builtins |
|---------|--------|------:|------:|------------:|---------:|----------------|
| `bubble_sort` | success | 319 224 | 1 | 26 210 | 655 | — |
| `dict_heavy` | success | 48 212 | 804 | 8 880 | 634 | — |
| `ec_scalar_chain` | success | 717 | 6 | 21 | 308 | ec_op 20 |
| `fib_iterative` | success | 75 025 | 1 | 5 001 | 225 | — |
| `fib_u128` | success | 9 165 | 1 | 1 247 | 405 | — |
| `pedersen_chain` | success | 5 934 | 6 | 257 | 135 | pedersen 256 |
| `poseidon_chain` | success | 6 706 | 6 | 257 | 152 | poseidon 256 |
| `sha256_block` | success | 6 954 | 130 | 807 | 638 | bitwise 7 |
| `u256_mulmod` | success | 68 840 | 1 601 | 20 001 | 646 | — |
| `u512_divmod_chain` | success | 13 598 | 277 | 4 041 | 673 | — |

Deterministic counts are unchanged from the `m1/rs` baseline (only timings, provenance and the
re-pinned `closures` Sierra digest differ). Wall times are machine-dependent; Cairo→Sierra
includes compiling corelib each time. sha256 and keccak syscalls run outside the VM and are not
in the step counts.

## 7. What blocks M1 exit

Against the exit criteria of [13-roadmap §M1](../spec/13-roadmap.md):

1. **Soundness gap (§5):** OBL-GLUE-AP for `function_call` is unchecked; 37 claimed forgeries are
   accepted. `make check` and `make conform` exit non-zero on exactly these.
2. **`check_sound` is not proved:** per-statement proofs (`Impl.build_sound`) exist, but the
   composition over a whole run is not. Also unchecked: gas (OBL-LF-COST, OBL-GLUE-GAS; v1 has no
   gas fields), `FrameState`, relocations beyond relative jumps and calls, and canonical JSON.
3. **Subset not certified:** 9 of the 28 roadmap subset libfuncs are unimplemented and 3 only
   reproduced (§2). Gas and locals are the main gap: they decline 27 of 41 corpus programs.
4. **Rust compiler absent:** `hc compile` and `sierra-text` do not exist, so D-HS-RS (Rust =
   Haskell, CASM and certificates) is unmeasured; only the Rust Sierra reader is compared.
5. **No complete certificates** on corpus programs: all 49 are `partial` (only the fixture
   `u128_add_call` is complete). Enums with more than two variants, `felt252_div` and multi-cell
   constants are uncertified.
6. **Forgery coverage:** F-STACK, F-RELOC and F-COST are not generated; CASM mutants are not
   confirmed by execution (D-EXEC, TODO(M3)); recipes are not yet one per subset libfunc.

## 8. Fixed during integration

- The Haskell compiler now renders hints as upstream does (Rust `Debug` and the Python form in
  `text`), so its CASM equals the oracle's artifact field for field, not only in bytecode.
- Both producers emit the v1 certificate the checker reads (`hc-oracle cert`, `hc-hs compile
  --cert-v1`) under documented claim rules ([04 §4.2.1](../spec/04-certificates.md)); they agree
  byte for byte on all 8 shared programs. The previous `v1-draft` survives only as upstream's
  lowering record (`hc-oracle cert --draft`), used to find forgery sites.
- The pinned `closures` Sierra embedded the absolute path of the `m1/rs` worktree in closure
  type names, so `hc-conform verify` failed on any other checkout. The oracle now mounts single
  files at a virtual root (`/hc-oracle`); `closures` was re-pinned (Sierra debug names only; CASM
  unchanged).
- The Haskell golden test predated the 35 new corpus programs; it now lists the expected first
  unsupported libfunc for all 41 declined programs and compares full text and hint renderings.

## Commands

Run from the repository root at `7c26350` after `make clean && rm -rf build`:

| Command | Result |
|---------|--------|
| `/usr/bin/time -p make check` | exit 2 at `conform` (the 37 accepted forgeries), real 247.63 s; everything before it passes: `lint_structure: 0 problem(s)`; axiom audit 1315 theorems within `propext`, `Classical.choice`, `Quot.sound`; cargo fmt, clippy `-D warnings`, `cargo test` (all suites ok); 8 Haskell suites PASS (with `HC_CHECK`); checker tests 26 ok |
| `/usr/bin/time -p make conform` | exit 2 (same 37), real 93.38 s; `49 programs, 0 failure(s)`; differential as §3–4; `casm-encoding forgeries: 251 forgeries, 49 genuine, 0 failure(s)`; Sierra→CASM table as §5 |
| `/usr/bin/time -p make bench` | exit 0, real 141.26 s; writes `bench/results/baseline-upstream-2.19.6.json` |
| `grep -h '^status' libfuncs/*/libfunc.toml \| sort \| uniq -c` | 30 certified, 19 reproduced, 238 unimplemented |
| `for d in conformance/corpus/*/; do hc-oracle cert $d/program.sierra.json -o c.json && hc-check sierra-casm $d/program.sierra.json $d/program.casm.json c.json; done` (summed) | 49 / 49 accepted; 8 215 certified, 1 405 glue, 2 471 uncertified, 100 hints |
| per-recipe `hc-check sierra-casm` over `build/conform/forgeries/sierra-casm/*/*` grouped by operator | §5 operator table |

Logs of these runs were kept outside the repository (session scratch directory) and are not
part of the record; re-run the commands to reproduce.

Claims about upstream behaviour and any security reading of these results need human review
before they are relied on.
