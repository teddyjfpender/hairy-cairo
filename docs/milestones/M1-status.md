# M1 status: certified Sierra→CASM on a libfunc subset

Measured on `main` at commit `36a0aed` (the M1 review fixes on top of the review merge
`228e670`), clean tree, macOS aarch64 (Apple M5 Max), 2026-12-18. The first measurement was at
`7c26350`; where a number changed, both are given. Every number below comes from a command
listed in [Commands](#commands); nothing is estimated.

**Verdict: M1 is not exited.** The pipeline runs end to end and `hc-check` now rejects every
claimed forgery (674 / 674, §5) and all five review counterexamples (§9), but `check_sound` is
not proved, so the checker's glue is still trusted code, and the other exit criteria of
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
| Statements in those 49 certificates | 12 091: 8 230 certified *conditionally* (every corpus certificate is `partial`, so these rest on the claimed outputs of the uncertified statements), 1 405 glue (`function_call`, `return`), 2 456 uncertified; 100 hints cited. At `7c26350`: 8 215 / 1 405 / 2 471; the 15 more come from upstream's full type-size table (`dict_entry`, `dict_felt`, `sha256_words`) |
| `complete` certificates | none on corpus programs; hand-made programs only: the fixture `checker/test/fixtures/u128_add_call` and the review cases `entry-unknown-size`, `call-ap-change-complete`, `code-prefix` |
| Checker type sizes = upstream's (`tools/check_type_sizes.py`) | 49 programs, 946 sized types, 0 mismatches |
| M0 `casm-encoding` envelopes (`hc-hs cert-casm`) accepted | 49 / 49 |
| Checker test-suite (`make test-lean`) | 26 ok, 0 BAD (16 accept, 10 reject); review regressions 5 cases, 0 failures |

The checker's type sizes are a restatement of upstream's `get_type_size_map`
(`spec/HairyCairoSpec/Sierra/TypeSize.lean`); the earlier "claimable size" subset, and the
checks it skipped outside the subset, are gone (finding M1-1).

## 5. Forgeries

738 Sierra→CASM recipes (`make forge`, one site per operator and case over 49 cases, 16
operators; 595 recipes and 13 operators at `7c26350`), replayed digest-exactly, all 49 genuine
triples accepted. *Claimed*: the genuine certificate claims the edited site, so the forgery must
be rejected. *Unclaimed*: the edit lies in a statement the `partial` certificate leaves
uncertified, so the certificate asserts nothing about it.

| Class | Claimed: rejected | Claimed: **ACCEPTED** | Unclaimed: rejected | Unclaimed: accepted |
|-------|------------------:|----------------------:|--------------------:|--------------------:|
| F-AP | 147 | 0 | 0 | 0 |
| F-BIND | 49 | 0 | 0 | 0 |
| F-BRANCH | 94 | 0 | 1 | 1 |
| F-ENTRY | 98 | 0 | 0 | 0 |
| F-GAS | 0 | 0 | 0 | 29 |
| F-HINT | 93 | 0 | 0 | 32 |
| F-INSTANCE | 97 | 0 | 0 | 1 |
| F-REFS | 49 | 0 | 0 | 0 |
| F-STACK | 47 | 0 | 0 | 0 |
| **Total** | **674** | **0** | **1** | **63** |

Claimed forgeries rejected: **674 / 674** (510 / 547 at `7c26350`). By operator (claimed / exit
status of `hc-check`; operators new since `7c26350` marked *):

| Operator | Class | Claimed rejected | Claimed accepted | Unclaimed (accepted) |
|----------|-------|-----------------:|-----------------:|---------------------:|
| `drop-hint-assert` | F-HINT | 31 | 0 | 16 (16) |
| `cite-wrong-lemma` | F-HINT | 31 | 0 | 0 |
| `swap-hint-kind`* | F-HINT | 31 | 0 | 16 (16) |
| `drop-ap-increment` | F-AP | 49 | 0 | 0 |
| `call-ap-change` | F-AP | 49 | 0 | 0 |
| `branch-ap-change` | F-AP | 49 | 0 | 0 |
| `retarget-jump` | F-BRANCH | 46 | 0 | 1 (1) |
| `shrink-pc-range` | F-BRANCH | 48 | 0 | 1 (0) |
| `perturb-refs-out` | F-REFS | 49 | 0 | 0 |
| `perturb-params` | F-ENTRY | 49 | 0 | 0 |
| `resplit-params`* | F-ENTRY | 49 | 0 | 0 |
| `resplit-call-results`* | F-STACK | 47 | 0 | 0 |
| `perturb-gas-constant` | F-GAS | 0 | 0 | 29 (29) |
| `swap-operands` | F-INSTANCE | 49 | 0 | 0 |
| `truncate-body` | F-INSTANCE | 48 | 0 | 1 (1) |
| `bind-other-programs` | F-BIND | 49 | 0 | 0 |

How much the new operators discriminate, measured by replaying the claimed recipes of four
operators through the checker built at `228e670` (the pre-fix checker): `call-ap-change` 34
accepted / 15 rejected, `swap-hint-kind` 29 / 2, `resplit-params` 0 / 49, `resplit-call-results`
0 / 47. The `resplit-*` recipes edit only the certificate, so the old checker also rejected them
downstream; the CASM-matched cases of §9 are what exercised the missing size checks. Generated
recipes that pair a re-split or a code prefix with the matching CASM edit are open (finding M1-7).

M0 precursor forgeries: 251 rejected (hand-written `encoding/` and `envelope/` plus F-ENCODE
mutants of the 49 genuine envelopes), 0 failures.

### The 37 accepted `call-ap-change` forgeries of `7c26350`

At `7c26350` the checker took the ap change after a `function_call` from the certificate
(`outs := [(b.apChange, b.refsOut)]`), so 37 claimed `call-ap-change` recipes were accepted, and
the review showed the same class as a real miscompile under a `complete` certificate
(§9, `call-ap-change-complete`). The checker now derives every function's ap change from its
statements and requires each call to claim `2 +` the callee's or "unknown" (finding M1-3);
all 49 claimed recipes are rejected.

Unclaimed acceptances are not soundness failures of the checker, but they mark what `partial`
certificates leave open. The 16 accepted dropped hint assertions (and the 16 swapped hints) lie in uncertified
`withdraw_gas` (5), `withdraw_gas_all` (2) and one each of `i64_overflowing_sub_impl`,
`u128_safe_divmod`, `u16_safe_divmod`, `u32_safe_divmod`, `u128_mul_guarantee_verify`,
`bounded_int_div_rem`, `downcast`, `ec_state_init` and `circuit_failure_guarantee_verify`; the
29 perturbed gas constants all lie in `withdraw_gas` bodies. Each becomes claimed, and must be
rejected, when its libfunc is certified. Several of these libfuncs are `reproduced` by the
Haskell compiler but not proved, which is exactly the unconstrained-hint risk the checker exists
to close.

## 6. Benchmark baseline (upstream only)

`bench/results/baseline-upstream-2.19.6.json` (`make bench`, commit `36a0aed`, `git_dirty`
false). Deterministic counts from the upstream runner; nothing of ours is benchmarked yet, so
every comparison is UNMEASURED. `estimated_cells` is UNCALIBRATED and not quoted. Every
deterministic count and CASM digest is identical to the `7c26350` run; only wall times moved.

| Group | Programs | Steps | Memory holes | range_check | range_check96 | Bytecode words | Sierra→CASM (sum of medians) | Cairo→Sierra (sum of medians) |
|-------|---------:|------:|-------------:|------------:|--------------:|---------------:|-----------------------------:|------------------------------:|
| `bench/programs` | 10 | 554 375 | 2 833 | 66 722 | 0 | 4 471 | 6 828 µs | 4 705 551 µs |
| `conformance/corpus` | 49 | 85 549 | 1 974 | 8 854 | 29 | 17 166 | 28 833 µs | 22 969 805 µs |
| **All** | **59** | **639 924** | **4 807** | **75 576** | **29** | **21 637** | **35 661 µs** | **27 675 356 µs** |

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

1. **`check_sound` is not proved (REQ-SND-1):** per-statement proofs (`Impl.build_sound`)
   exist, but the composition over a whole run is not, so the glue in
   `checker/HairyCairoChecker/SierraCasm/Glue.lean` is trusted code; the review found five
   holes in exactly that code (§9). Also unchecked: gas (OBL-LF-COST, OBL-GLUE-GAS; v1 has no
   gas fields), `FrameState`, the sizes of values a `return` hands back, an entry table binding
   functions to pcs (the CASM artifact has none), relocations beyond relative jumps and calls,
   and canonical JSON.
3. **Subset not certified:** 9 of the 28 roadmap subset libfuncs are unimplemented and 3 only
   reproduced (§2). Gas and locals are the main gap: they decline 27 of 41 corpus programs.
4. **Rust compiler absent:** `hc compile` and `sierra-text` do not exist, so D-HS-RS (Rust =
   Haskell, CASM and certificates) is unmeasured; only the Rust Sierra reader is compared.
5. **No complete certificates** on corpus programs: all 49 are `partial` (only the fixture
   `u128_add_call` is complete). Enums with more than two variants, `felt252_div` and multi-cell
   constants are uncertified.
6. **Forgery coverage:** F-RELOC and F-COST are not generated, F-STACK only for call results;
   no generated recipe pairs a certificate edit with the matching CASM edit (§5); CASM mutants
   are not confirmed by execution (D-EXEC, TODO(M3)); recipes are not yet one per subset
   libfunc.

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

## 9. M1 adversarial review: findings and status

The review of `272443a` (branch `review/m1`, commit `228e670`, merged into `main`) built five
forged CASM/certificate pairs that `hc-check` accepted; they are in
`conformance/forgeries/review/` and run in `make test-lean`. Replayed through the checker built
at `228e670`: 5 forged pairs accepted. Through the checker at `36a0aed`: 5 rejected, each by
the expected obligation, and 5 genuine pairs accepted (`forge.py --check`).

| Id | Severity | Finding | Status |
|----|----------|---------|--------|
| M1-1 | critical | parameter cells re-split when a type had no claimable size (OBL-GLUE-ENTRY) | **fixed**: upstream's full size map in `spec/` (`Sierra/TypeSize.lean`, compared with upstream on the corpus); every parameter split by it; no size is a rejection. Regression `entry-unknown-size` → OBL-GLUE-ENTRY |
| M1-2 | critical | `function_call` results re-split the same way (OBL-GLUE-STACK) | **fixed**: results and arguments split by the callee's signature sizes; no size is a rejection. Regression `call-results-split` → OBL-GLUE-STACK |
| M1-3 | critical | call ap change taken from the certificate: miscompile under a `complete` certificate | **fixed**: functions' ap changes derived (unknown on disagreement or recursion); a call claims `2 +` the callee's or "unknown". Regression `call-ap-change-complete` → OBL-GLUE-AP; generated `call-ap-change` 49 / 49 rejected |
| M1-4 | high | hint content and kind never checked, only positions (OBL-GLUE-HINT) | **fixed**: CASM hint text parsed; inside a certified statement it must equal the builder's (`Impl.hints`), so no hint with effects beyond memory can sit there. Regression `hint-kind` → OBL-GLUE-HINT; operator `swap-hint-kind`. The Starknet syscall reading of the original hole needs human security review |
| M1-5 | high | `complete` certificates left a code prefix uncovered; pc check tautological | **fixed**: statement 0 must start at pc 0 (with the existing chaining, every pc follows from code sizes); tautology removed. Regression `code-prefix` → OBL-GLUE-INSTANCE. **Open**: binding each function entry to an emitted entry table (the artifact has none) |
| M1-6 | medium | "certified" overstated in partial scope; 04 §4.2.1 and README overclaim | **fixed**: summary reads "N certified (conditional on U uncertified statements)"; 04 §4.2 rewritten (sizes, ap, hints, what `partial` means); README says the trust base is a target until `check_sound` is proved, and `lint_structure` enforces that sentence (rule REQ-SND-1) |
| M1-7 | medium | forgery generator missed these classes | **partly fixed**: operators `swap-hint-kind`, `resplit-params`, `resplit-call-results`. **Open**: a code-prefix operator and recipes that pair a certificate edit with the matching CASM edit (needs a rebase-and-re-encode edit); D-EXEC confirmation |
| M1-8 | low | `exitsOutside` not discharged | **fixed**: a branch exiting into its own statement's words is rejected (OBL-GLUE-BRANCH). No counterexample was built (the reviewer built none either), so no regression test |
| M1-9 | low | trust-lint and axiom-audit gaps | **fixed**: banned list adds `opaque`, `partial def`, `csimp`, `skipKernelTC`, `ofReduceBool`; the audit covers definitions (1 475) as well as theorems (1 370) and rejects `opaque` constants other than `deriving Repr` printers; a lint fails if `check_sound` is absent and the README does not say so (instead of failing the gate outright, which would block all work until the proof exists) |
| M1-10 | low | `SierraCasm.lean` mixes concerns; `implFor` matches ids by string | **fixed**: split into `SierraCasm/{Json,Sierra,Casm,Cert,Glue}.lean`, type sizes moved to `spec/`; libfunc families are a table |

Producers changed with the checker so genuine certificates stay accepted: `rs/hc-oracle` and
`hs/hc-cert` claim statements by upstream's sizes (the oracle calls
`cairo-lang-sierra-type-size` directly; Haskell uses its registry sizes), and the Haskell
certificate test now writes hints in upstream's rendering.

## Commands

Run from the repository root at `36a0aed`; `make check` ran with incremental build outputs
(Lean, Cargo, Cabal) from the same session, on the tree that became `36a0aed` minus two
documentation tables, `make conform` and `make bench` on the clean commit:

| Command | Result |
|---------|--------|
| `/usr/bin/time -p make check` | exit 0, real 119.55 s: `lint_structure: 0 problem(s)`; axiom audit 1 370 theorems and 1 475 definitions within `propext`, `Classical.choice`, `Quot.sound`; cargo fmt, clippy `-D warnings`, `cargo test` (all suites ok); 8 Haskell suites PASS (with `HC_CHECK`); checker tests 26 ok; review forgeries 5 cases, 0 failures; then all of `make conform` |
| `/usr/bin/time -p make conform` | exit 0, real 106.17 s; `49 programs, 0 failure(s)`; `type sizes: 49 programs, 946 sized types, 0 mismatching program(s)`; differential as §3–4; `casm-encoding forgeries: 251 forgeries, 49 genuine, 0 failure(s)`; `sierra-casm forgeries: 738 replayed`, table as §5, 49 of 49 genuine accepted |
| `/usr/bin/time -p make bench` | exit 0, real 139.75 s; writes `bench/results/baseline-upstream-2.19.6.json` |
| `grep -h '^status' libfuncs/*/libfunc.toml \| sort \| uniq -c` | 30 certified, 19 reproduced, 238 unimplemented |
| `for d in conformance/corpus/*/; do hc-oracle cert $d/program.sierra.json -o c.json && hc-check sierra-casm $d/program.sierra.json $d/program.casm.json c.json; done` (summed) | 49 / 49 accepted, 0 complete; 8 230 certified, 1 405 glue, 2 456 uncertified, 100 hints |
| per-recipe `hc-check sierra-casm` over `build/conform/forgeries/sierra-casm/*/*` grouped by operator | §5 operator table |
| the same for four operators with `hc-check` built at `228e670` (scratch worktree) | §5 discrimination line |
| `python3 -I conformance/forgeries/review/forge.py --check <hc-check>` at `228e670` / `36a0aed` | 5 failures (all forged pairs accepted) / 0 failures |

Logs of these runs were kept outside the repository (session scratch directory) and are not
part of the record; re-run the commands to reproduce.

Claims about upstream behaviour and any security reading of these results need human review
before they are relied on.
