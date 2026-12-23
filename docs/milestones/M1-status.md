# M1 status: certified Sierra→CASM on a libfunc subset

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

See the [Round 5 and breadth checkpoint](BREADTH-status.md) for the expanded 76-program corpus.

**Historical measurements after Round 4** (`r4/prod`, `r4/lean`, `r4/o2check`, `r4/o2perf` merged
onto `6c7e01a`, plus integration commits; see [Integration r4](#integration-r4-main)). macOS
aarch64 (Apple M5 Max), 2026-12-18. `make clean`, then `make check` (which runs `make conform`),
then the per-program registry run, then `make bench`. Sections 1-9 below are the earlier
measurement on `112019e` (49-program corpus) and are kept for history; where they disagree with
the table below, the table below is current.

**Verdict: M1 is not exited.** Item by item:

| Exit criterion ([13-roadmap §M1](../spec/13-roadmap.md)) | Met? |
|---|---|
| Haskell and Rust byte-identical to the oracle on every corpus case restricted to the subset | **met** in that reading: Haskell 60 / 61, Rust 60 / 61; `circuit_modmul` is declined by both (`try_into_circuit_modulus`) |
| D-HS-RS = 0 diffs, certificates included | **met**: CASM and certificates 60 pass, 0 fail, 1 unsupported by both |
| `hc-check` accepts every corpus output | **met, mostly `partial`**: 60 / 60 Haskell, 60 / 60 Rust, 61 / 61 oracle genuine triples; with registry claims and upstream gas metadata (now hash-bound), 61 / 61 |
| `check_sound` proved, no forbidden axioms | **proved under hypotheses; applies to 13 of 61** corpus programs (registry certificates that are `complete`): `closures`, `conversions`, `felt_arith`, `felt_div`, `loop_break`, `loop_sum`, `match_enum`, `mutual_recursion`, `panic_path`, `recursion_fib`, `u16_math`, `u32_math`, `u64_math`. Axioms clean (2791 theorems). Hypotheses still open: `RcHyp`, `IllTyped`, memory totality; gas amounts are upstream's (bound to the program, not recomputed). **Caveat (review 4, finding 7):** `Sierra.arrayAppend` relates only the array pointers, so on the 11 of these 13 that contain `array_append` (panic data) the theorem says nothing about array contents: `panic_path`'s panic message is outside it. The CASM is still pinned byte for byte (17393 word and hint mutants rejected) |
| Every subset libfunc `certified` | not re-measured at integration (was 26 / 28 at `112019e`) |
| F-INSTANCE / F-HINT / F-BRANCH / F-AP: ≥ 1 forgery per subset libfunc, all rejected | **not measured per libfunc**: all 955 claimed forgeries rejected (1036 recipes), but recipes are per operator and case |

Blocking exit, largest first: 48 of 61 programs not `complete` (`unbox` keeps 25 programs from
it, `array_snapshot_pop_front` 18, `const_as_immediate` other forms 13,
`u128_mul_guarantee_verify` 12, `u128_guarantee_mul` 10, cost-table `redeposit_gas` 9 and
`withdraw_gas` 8); gas amounts not recomputed by a checked solver; `RcHyp` and `IllTyped`;
per-libfunc forgeries.

## Integration r4 (`main`)

Merged in this order, branches kept: `r4/prod` (`2a8ead3`), `r4/lean` (`5d3b384`),
`r4/o2check` (`47d623d`), `r4/o2perf` (`19d4c03`).

**Conflict resolved: claim tables.** `r4/prod` replaced the producers' hand-copied claim tables
with one shared table (`rs/hc-core/src/claim_table.rs`; Haskell module generated from it), while
`r4/lean` added its new registry entries to the old hand-copied tables. The integration moved
`r4/lean`'s entries into the shared table (rows for `array_append`, `felt252_div`,
`u8/u16/u32/u64_wide_mul`, `downcast`, `bounded_int_add/sub/mul`, `bounded_int_trim_min/max`;
lemmas for those and `enum_match_long`), added the family kinds `trim` and `downcast`, and taught
all three producers (`hc-oracle`, `hc-hs`, `hc compile`) the registry-only forms of
`constAsImmediate` (`NonZero` constants), `enumInit` and `enumMatch` (3 to 127 variants). The
three producers' registry certificates are byte-equal: `hc-cert` test (Haskell = oracle, 60
programs) and `registry_claims_equal_the_oracles` (Rust = oracle) both pass.

**Producers re-run on the final registry** (`python3 -I int_rank.py`: for each of the 61 corpus
programs `hc-oracle cert --claims registry`, `hc-oracle gas-meta`,
`hc-check sierra-casm <sierra> <casm> <cert> --meta <meta>`):

| What | `112019e` (49 programs) | `r4/lean` alone (49) | **integrated `main` (61)** |
|---|---|---|---|
| Oracle registry certificates accepted with `--meta` | 49 / 49 | 49 / 49 | **61 / 61** |
| `complete`, "check_sound applies" | 0 | 13 | **13** (none of the 12 new Starknet-pattern programs) |
| `hc-cert` drift test | 46 accepted, 0 complete | 46 accepted, 13 complete | **"60 programs with registry claims, 60 accepted, 13 complete"** |
| Statements | 9 876 certified, 1 405 glue, 810 uncertified, 250 hints | 10 349 / 1 405 / 337 / 295 | **16 753 certified, 1 898 glue, 666 uncertified, 408 hints** |

`make pin-corpus` and `make forge` after the merges changed no file (the pins and the 1036
recipes from `r4/prod`/`r4/lean` are current). Closest to `complete`: `div_rem` (1 uncertified:
`u128_safe_divmod`), `wide_mul` (2: `u128_guarantee_mul`, `u128_mul_guarantee_verify`),
`pedersen_hash` (3: cost-table `withdraw_gas`, `redeposit_gas`, `pedersen`), then `bitwise_ops`,
`felt_compare`, `integer_sqrt`, `option_result`, `u128_math`, `u256_divmod`, `u8_math` with 4
each.

**Gas metadata** is bound to its Sierra program by SHA-256 computed in Lean (OBL-META-BIND, from
`r4/lean`); every registry verdict above names the digest it checked. The amounts are still
upstream's solver output.

**`make check` (after `make clean`)**: exit 0, real 443.00 s, "make check: all green".
- lint_structure 0 problems; axiom audit 2791 theorems, 2723 definitions, axioms within
  propext, Classical.choice, Quot.sound.
- `make conform`: CASM haskell = oracle, rust = oracle, rust = haskell 60 pass / 0 fail / 1
  unsupported; certificates the same; `hc-check` accepts 60 Haskell, 60 Rust; run = oracle 60
  each; sierra-sections 61; coverage floor 60 / 60 for each producer; `hc-conform verify` 61
  programs, 0 failures; type sizes 61 programs, 1358 sized types, 0 mismatching.
- Forgeries: casm-encoding 311 forgeries, 61 genuine, 0 failures; sierra-casm 61 / 61 genuine
  triples accepted; claimed **955 rejected, 0 accepted**; unclaimed 1 rejected, 80 accepted
  (F-GAS 40, F-HINT 38, F-BRANCH 1, F-INSTANCE 1; by execution 60 changed, 20 same).
- review2: "21 of 27 still accepted, as documented: True" (section B replays on registry
  certificates; the 21 sit in forms the registry does not certify: cost-table gas,
  `u128s_from_felt252`, `felt252_dict_squash`, hint kinds of unregistered libfuncs),
  0 counterexamples standing. review3: 0 standing.

Section 5 below still says 13 of 18 stay accepted; that was the 49-program corpus. The current
figure is 21 of 27.

**Checker gap found by `r4/prod`, still open:** a `/ 4` length reference (`calls.len()` on an
`Array<Call>`) makes `hc-check` reject the certificate (`OBL-GLUE-INSTANCE: store_temp does not
apply to its references`), the oracle's baseline certificate included. `multicall_calldata`
counts its calls in the loop instead.

**`make bench`** (exit 0, real 180.48 s): 71 programs (60 corpus + 11 bench), totals 652 537
steps, 5 470 holes, 77 167 range checks, 31 436 bytecode words
(`bench/results/baseline-upstream-2.19.6.json` rewritten: the 12 new corpus programs and
timings). Parity against `bench/parity` Cairo 0 is unchanged: upstream no gas 0 / 11, geomean
1.31; upstream gas 0 / 11, 1.842; hairy-cairo (Rust compiler, certificate accepted) 0 / 4, 1.349.
The only change in `parity-cairo0.json` is `dict_transfers`' first unsupported libfunc for the
Rust compiler (`int_range_try_new` now, since `r4/prod` added `felt252_dict_new`). Optimiser
scoreboards: [O1-status](O1-status.md), [O2-status](O2-status.md).

**NEEDS-VERIFICATION:** that the 12 new corpus programs reflect deployed Starknet contract
patterns (ERC20 layout, multicall calldata shape, event key layout); and any on-chain consequence
of a gas-metadata mismatch.

## Update: `r4/lean` (complete certificates, metadata binding; branch measurement, superseded by [Integration r4](#integration-r4-main))

Measured on branch `r4/lean` (macOS aarch64, 2026-12-18). Commands: for each corpus program,
`hc-oracle cert --claims registry`, `hc-oracle gas-meta`, then
`hc-check sierra-casm <sierra> <casm> <cert> --meta <meta>`; Haskell side
`cabal test hc-cert` (drift test). Numbers below are from those runs.

| What | Before (`main` 6c7e01a) | `r4/lean` |
|------|-------------------------|-----------|
| Oracle registry certificates accepted with `--meta` | 49 / 49 | **49 / 49** |
| `complete`, verdict "check_sound applies" | 0 / 49 | **13 / 49** |
| `hc-cert` drift test | "46 accepted, 0 complete" | "46 programs with registry claims, 46 accepted, 13 complete" |
| Statements (49 oracle registry certificates) | 9 876 certified, 1 405 glue, 810 uncertified, 250 hints | 10 349 certified, 1 405 glue, 337 uncertified, 295 hints |

Complete: `closures`, `conversions`, `felt_arith`, `felt_div`, `loop_break`, `loop_sum`,
`match_enum`, `mutual_recursion`, `panic_path`, `recursion_fib`, `u16_math`, `u32_math`,
`u64_math`. `check_sound` applies to each, under the hypotheses still open (`RcHyp`, `IllTyped`,
memory totality, register bounds); the gas amounts remain upstream's (see below).

New registry entries, each with a Lean refinement proof: `array_append` (no value model of the
contents), `felt252_div`, `u8/u16/u32/u64_wide_mul`, `downcast` (one-sided: both ranges start at
0, `F <= 2^128`, `T < 2^128`), `const_as_immediate` on `NonZero` constants,
`bounded_int_add/sub/mul` (as the felt252 operation), `bounded_int_trim_min/max`, `enum_match`
and `enum_init` on enums with 3 to 127 variants (jump table).

Next closest: `div_rem` (`u128_safe_divmod`), `bitwise_ops` (`bitwise`), `wide_mul`
(`u128_guarantee_mul`, `u128_mul_guarantee_verify`), `option_result`
(`array_snapshot_pop_front`, `unbox`). Uncertified libfuncs by programs blocked: `unbox` 15,
`array_snapshot_pop_front` 12, `u128_mul_guarantee_verify` 9, `const_as_immediate` (other
forms) 7, `u128_guarantee_mul` 7, `u128_safe_divmod` 6. `unbox` and the array pops read memory
the value model does not have (box and array contents), so they need a heap in the semantics
first.

**Gas metadata bound to the program.** `hc-meta/gas/v1` now carries `sierra_sha256`. `hc-check`
computes SHA-256 of the Sierra bytes it reads (pure Lean, `checker/HairyCairoChecker/Sha256.lean`,
FIPS 180-2 vectors checked by `#guard` at build time; it agrees with `shasum -a 256` on the
corpus) and rejects metadata for any other file (OBL-META-BIND; reject case
`v1-meta-other-program.json`). The amounts themselves are still upstream's solver output: no
checked solver recomputes them from the cost tables. Cost-table `withdraw_gas`/`redeposit_gas`
and `withdraw_gas_all` are not certified.

**`RcHyp`** is not discharged. It is a per-statement hypothesis (the range-check cells a body
reads were checked by the builtin). Discharging it needs a global builtin-segment hypothesis
plus a whole-program invariant that the range-check pointer only advances and stays within the
segment, which the kernel does not yet track.

## 1. The pipeline as wired

```
corpus/<case>/program.cairo
  └─ oracle (cairo-lang 2.19.6)        → pinned program.sierra.json, program.casm.json, run.json
       ├─ hc-hs compile --cert-v1      → casm.json + hc-cert/sierra-casm/v1 certificate (Haskell, reference)
       │     [--claims registry]         every registry-certifiable statement + entry table (gas metadata: verifier's --meta)
       └─ hc compile --cert-v1         → the same from rs/hc-compile (Rust port; baseline claims only)
            ├─ = pinned CASM            every field but `producer`
            ├─ = oracle certificate     byte for byte (baseline; registry: hc-oracle cert --claims registry)
            ├─ Rust = Haskell           CASM and certificate (D-HS-RS)
            ├─ = oracle run             values and status
            └─ hc-check sierra-casm     accept (registry claims need --meta = hc-oracle gas-meta)
forgeries/sierra-casm/*.json (recipes over the oracle's genuine triples)
  ├─ hc-check sierra-casm               every claimed forgery must be rejected
  └─ upstream VM (D-EXEC)               each forgery's CASM is run; the verdict is recorded and replayed
```

`hc-conform differential` still compares *baseline* certificates without `--meta`; registry
claims are exercised by the `hc-cert` test-suite, `checker/test/claim_registry.py`, review2
`run.py` B, and the producer re-run in §4.

## 2. Libfuncs covered

`grep -h '^status' libfuncs/*/libfunc.toml | sort | uniq -c` (287 generic libfuncs of upstream
2.19.6):

| Status | `b0a4f0d` | after `m1c/lean` | now | Meaning |
|--------|------:|------:|----:|---------|
| `certified` | 77 | 82 | **82** | Lean refinement proof of upstream's implementation |
| `reproduced` | 55 | 50 | **63** | byte-identical to upstream through `hs/hc-compile` on ≥ 1 corpus program; not proved |
| `unimplemented` | 155 | 155 | **142** | |
| **covered** | 132 | 132 | **145 / 287** | |

- `m1c/lean` certified `array_new` and `u8/u16/u32/u64_safe_divmod` (reproduced → certified).
  The divmod proof follows upstream's `KnownSmallRhs` lowering (r, b−r−1, q range-checked,
  `a = b·q + r`; `b·q + r < 2^193 < P`).
- This commit sets 13 libfuncs `unimplemented` → `reproduced`: those the 46 byte-identical
  Haskell programs invoke after `m1c/prod` (`ec_*` family (5), `u64/u128/u256_sqrt`,
  `keccak_syscall`, `sha256_process_block_syscall`, `array_snapshot_multi_pop_front`,
  `u128_byte_reverse`, `u32_bitwise`). Each `notes` lists the programs.
- The 46 byte-identical programs invoke 120 generic libfuncs: 57 `certified`, 63 `reproduced`.

**M1 subset** (28 ids): 26 `certified`, 2 `reproduced` (`u128_guarantee_mul`,
`u128s_from_felt252`), 0 unimplemented.

Caveats on `certified` (unchanged): gas libfuncs are certified in the constant-cost form only,
with `k` from upstream's gas metadata (trusted, OBL-LF-COST / OBL-GLUE-GAS unchecked); the
status runs ahead of [11 §DEP](../spec/11-layout-and-dependency-rules.md), which includes
OBL-LF-COST in `certified`.

## 3. Corpus: byte-identical / total

From `make conform` (`hc-conform differential … --expect conformance/expected-support.json`):

| Compiler | CASM = oracle | Certificate = oracle | Run = oracle | hc-check accepts | Unsupported | Total |
|----------|----:|----:|----:|----:|----:|----:|
| Haskell (`hc-hs compile`) | **46** | 46 | 46 | 46 | 3 | 49 |
| Rust (`hc compile`, `rs/hc-compile`) | **42** | 42 | 42 | 42 | 7 | 49 |

- D-HS-RS (CASM and certificate): 42 pass, 0 fail, 3 unsupported by both, **4 pending** (Rust lags).
- Coverage floor: Haskell 46 / 46 listed, Rust 42 / 42 listed (`expected-support.json`: Haskell
  raised 42 → 46 in `112019e`, Rust 8 → 42 by `m1c/rs`).
- `sierra-sections` (Rust = Haskell): 49 pass. `sierra-text`: pending 49.
- `hc-conform verify`: 49 programs, 0 failures. Type sizes: 49 programs, 946 sized types, 0
  mismatching.

Declined programs and the first unsupported libfunc:

| Program | Haskell | Rust |
|---------|---------|------|
| `dict_entry`, `dict_felt` | `felt252_dict_new` | `felt252_dict_new` |
| `circuit_modmul` | `try_into_circuit_modulus` | `try_into_circuit_modulus` |
| `ec_ops` | compiles | `ec_point_try_new_nz` |
| `integer_sqrt` | compiles | `u64_sqrt` |
| `keccak_u256` | compiles | `keccak_syscall` |
| `sha256_words` | compiles | `sha256_state_handle_init` |

## 4. Certificates

Baseline claims (`make conform`, `hc-conform differential`):

| What | Result |
|------|--------|
| Haskell v1 certificates = oracle's / accepted | 46 / 46, 46 / 46 |
| Rust v1 certificates = oracle's / accepted | 42 / 42, 42 / 42 |
| Oracle genuine triples accepted (forgery replay) | 49 / 49, all `partial` |
| M0 `casm-encoding` envelopes | 49 genuine, 251 forgeries, 0 failures |
| Review fixtures (`make test-lean`) | 5 cases, 0 failures |

**Producers re-run on the final registry.** Both producers' claim tables were updated in
`112019e` for `array_new` and `uint_safe_divmod`. For each corpus program:
`hc-oracle gas-meta`, `hc-oracle cert --claims registry`, `hc-check sierra-casm … --meta`; and
`hc-hs compile --cert-v1 --claims registry`, compared with the oracle's bytes:

| What | Result |
|------|--------|
| Oracle registry certificates accepted with `--meta` | **49 / 49** |
| `complete` | **0 / 49** |
| Haskell registry certificates: produced / byte-equal to oracle / accepted | 46 / 46 / 46 |
| Statements (49 oracle registry certificates) | 9 876 certified (conditional), 1 405 glue, 810 uncertified, 250 hints constrained |
| Certifiable but unclaimed | 10, all cost-table gas the registry does not certify (`bitwise_u256` 4, `keccak_u256` 2, `pedersen_hash` 2, `shifts_pow2` 2) |
| Baseline, for comparison (`b0a4f0d`) | 8 230 certified, 1 405 glue, 2 456 uncertified, 100 hints |
| `hc-cert` drift test | "46 programs with registry claims, 46 accepted, 0 complete" |
| `claim_registry.py` | 49 programs, 1 646 newly claimed statements, 0 failures (`array_new` 75; `u8/u16/u32/u64_safe_divmod` 2/2/9/4) |

Closest to complete: `panic_path` and `recursion_fib` have 1 uncertified statement each,
`felt_arith` and `felt_div` 2.

Libfuncs left uncertified, by number of corpus programs they keep from `complete` (top of the
list): `array_append` 45, `downcast` 25, `const_as_immediate` (non-size-1 forms) 21,
`bounded_int_add` 19, `bounded_int_trim_max` 18, `unbox` 15, `array_snapshot_pop_front` 12,
`u32_wide_mul` 10, `u128_mul_guarantee_verify` 9, `u64_wide_mul` 8, `u128_guarantee_mul` 7,
`bounded_int_trim_min` 6, `u128_safe_divmod` 6, `u128s_from_felt252` 5, `bounded_int_div_rem` 5,
`bounded_int_mul` 5, `enum_match` (> 2 variants) 5, cost-table `redeposit_gas` 4 and
`withdraw_gas` 3.

**Entry table (M1-5).** Registry-claimed certificates now carry `functions[i].entry_pc` from
both producers; the checker binds it to the function's entry statement (OBL-GLUE-ENTRY). It is
still bound to nothing external: no deployed class's entry-point table is an input.

## 5. Forgeries

`make conform` replayed 791 Sierra→CASM recipes over 49 cases; 49 / 49 genuine triples accepted.

| Class | Claimed: rejected | Claimed: **ACCEPTED** | Unclaimed: rejected | Unclaimed: accepted |
|-------|------------------:|----------------------:|--------------------:|--------------------:|
| F-AP | 151 | 0 | 0 | 0 |
| F-BIND | 49 | 0 | 0 | 0 |
| F-BRANCH | 94 | 0 | 1 | 1 |
| F-ENTRY | 98 | 0 | 0 | 0 |
| F-GAS | 0 | 0 | 0 | 29 |
| F-HINT | 93 | 0 | 0 | 32 |
| F-INSTANCE | 146 | 0 | 0 | 1 |
| F-REFS | 49 | 0 | 0 | 0 |
| F-STACK | 47 | 0 | 0 | 0 |
| **Total** | **727** | **0** | **1** | **63** |

D-EXEC: claimed-rejected 184 changed / 494 same / 49 not run; unclaimed-accepted **45 changed**
(27 F-GAS gas, 2 F-GAS vm-error, 15 F-HINT vm-error, 1 F-INSTANCE vm-error) / 18 same. These
counts are against *baseline* certificates (the recipes are built over them).

**Registry claims (review2 `run.py` B).** Of the 18 execution-confirmed vm-error forgeries,
replayed on registry-claimed certificates with upstream's metadata: **13 stay accepted** (16
before `m1c/lean`); `panic_path.swap-hint-kind`, `u16_math.drop-hint-assert` and
`u16_math.swap-hint-kind` are now rejected (with `recursion_fib.swap-hint-kind` already);
`bitwise_ops.truncate-body` is not replayed (edit kind). The 13 sit in unregistered libfuncs
(`withdraw_gas` cost-table forms, `withdraw_gas_all`, `downcast`, `bounded_int_constrain`,
`u128_safe_divmod`, `ec_state_init`, `u128_mul_guarantee_verify`, `i64_overflowing_sub_impl`,
...).

**Stale recipes.** The pinned recipe set predates the Rust compiler reaching 42 programs.
`m1c/rs` regenerated into scratch only: 818 recipes (31 `paired-call-ap-change`, was 4); replay
exited 0 there. Not re-pinned here: `make forge` and a diff review are still to do.

## 6. `check_sound`

| Statement | Status |
|-----------|--------|
| `CheckSound`: every `complete` certificate, calls and recursion included (`checker/HairyCairoChecker/SierraCasm/Kernel.lean`; `Annot.soundC` in `spec/HairyCairoSpec/Refine/Calls.lean`) | **proved** |
| `check_sound_callFree` | **proved** |
| `Sierra.implFor_sem`, `meaning_of_instAt`: the semantics depends on `p` and upstream's metadata only | **proved** |
| `check_entries`, `entries_given` | **proved** |

- **Restatement.** `CheckSound` is stated over `RunS`: the run stays in the code, never sits at
  a return pc with `fp = F` (the caller's frame), ends at one with `fp = F`, and starts with
  `ap = fp`. The body-only form is false with calls (a callee's `ret` executes).
- **Calls.** `meaning p md` gives `function_call` the semantics `PStmt.call`: run the callee's
  Sierra body, bind its results.
- **`kernelC`** runs on every accepted complete certificate (OBL-SOUND on disagreement): frame
  facts `Frm` per statement (return sizes, function ap change, `ap − fp`) and reference survival
  across calls (`Env.keepAcross`: ap-based references shift by `d + 2` when the callee's ap change
  `d` is known, else dropped — conservative).
- **Proof.** Strong induction on run length; a callee frame `fp' = ap + 2` lies strictly above
  every caller frame; the run is split at the callee's own `ret`.
- **Axiom audit** (`make check`): 2 044 theorems and 1 871 definitions, within `propext`,
  `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

**Hypotheses still open:** `RcHyp` (needs a range-check linearity invariant), the `IllTyped`
disjunct (needs per-variable Sierra typing), memory totality, code < 2^64 and ap < 2^64, and
upstream's gas metadata `md` (trusted, no checked solver). **Scope:** `complete` certificates
only; 0 corpus programs have one (§4).

## 7. M1 exit criteria

| Criterion | Met? | Evidence |
|-----------|------|----------|
| Haskell and Rust byte-identical to the oracle on every corpus case restricted to the subset | **met (restricted reading)** | Haskell 46 / 49, Rust 42 / 49 (§3). Each declined program uses a libfunc outside the subset. Not met on the whole corpus |
| D-HS-RS = 0 diffs, certificates included | **met where both compile** | 42 pass, 0 fail; 4 pending, all outside the subset (§3) |
| `hc-check` accepts every corpus output | **met, all `partial`** | 49 / 49 oracle, 46 / 46 Haskell, 42 / 42 Rust; registry-claimed 49 / 49 with `--meta` (§4) |
| `check_sound` proved, no forbidden axioms | **proved under hypotheses; covers 0 corpus programs** | §6; 0 / 49 complete |
| Every subset libfunc `certified` | **not met** | 26 / 28 |
| F-INSTANCE, F-HINT, F-BRANCH, F-AP: ≥ 1 forgery per subset libfunc, all rejected | **not measured per libfunc** | 727 / 727 claimed rejected (§5) |

**M1 is not exited.** Remaining work, largest first:
1. Make corpus certificates `complete`: registry entries for `array_append` (45 programs),
   `downcast`, `const_as_immediate` (wider forms), `bounded_int_*`, `unbox`,
   `array_snapshot_pop_front`, wide multiplies, cost-table gas (§4). Producers must adopt each
   entry (the `hc-cert` drift test fails until they do).
2. Certify `u128_guarantee_mul` and `u128s_from_felt252` (subset).
3. Discharge `RcHyp` and the `IllTyped` disjunct.
4. Check gas (OBL-LF-COST / OBL-GLUE-GAS) instead of trusting upstream's metadata.
5. Per-subset-libfunc forgeries; re-pin the recipe set (`make forge`, §5).
6. Rust: port `m1c/prod`'s sqrt / EC / keccak / sha256 libfuncs (4 programs); both compilers:
   `felt252_dict_*` and circuits (3 programs).
7. Bind `entry_pc` to an external entry-point table.

## 8. Benchmarks

`make bench`: 59 programs, totals unchanged — 639 924 steps, 4 807 holes, 75 576 range checks,
21 637 bytecode words (only timings and the git sha changed in
`bench/results/baseline-upstream-2.19.6.json`, so it was not re-committed).
`bench/results/parity-cairo0.json` was reproduced byte for byte (committed by `m1c/rs`):

| Arm | At parity (every metric) | Geomean steps / Cairo 0 |
|-----|----------:|------------------------:|
| upstream, no gas | 0 / 11 | 1.31 |
| upstream, gas | 0 / 11 | 1.842 |
| hairy-cairo (Rust compiler, certificate accepted) | 0 / 4 | 1.349 (`felt_loop`, `fib_rec`, `pedersen_chain`, `poseidon_chain`) |

`fib_rec` ties on steps (177 712 against 177 718) but has one more hole (10 947 against
10 946), so it is not at parity on every metric. The other 7 workloads are unsupported
(`int_range_try_new`, `felt252_dict_new`). Optimiser results: [O1-status](O1-status.md),
[O2-status](O2-status.md).

## 9. Review 2 findings (`8851be5`, against `8e1dd38`)

The coverage floor in row 6 has since been raised: Haskell 46, Rust 42 (§3).

The review's counterexamples are in `conformance/forgeries/review2/`. `run.py` is now a
regression gate that `make conform` runs, sections A to E. Section F needs `O1_RUN`. It
exited 1 with 34 counterexamples standing at `8851be5`, and exits 0 after the fixes.

| # | Severity | Finding | Status | Fix | Regression test |
|---|----------|---------|--------|-----|-----------------|
| 1 | HIGH | `hc-check` accepts claimed gas forgeries (`withdraw_gas` charging 1 or 2^100 instead of 1840; `redeposit_gas` minting 10^9) | **fixed** | Gas amounts come only from upstream's metadata: `hc-oracle gas-meta` writes it and `hc-check --meta` reads it. Without it, gas statements are not certifiable | run.py A: 3 `f-gas` recipes rejected without and with `--meta`. Positive control: the registry-claimed genuine `loop_sum` is accepted with `--meta` |
| 2 | HIGH | `CheckSound` is stated against a semantics the artifact chooses | **fixed** (statement). `check_sound` with calls is still unproved | `meaning p md` (the program plus upstream's metadata). `Sierra.implFor_sem` and `meaning_of_instAt` are proved, and the docstring and §6 updated | The Lean build: `check_sound_callFree` is now proved against `meaning p md` |
| 3 | MEDIUM | A local outside its frame is accepted (vm-error) | **fixed** | OBL-GLUE-FRAME: each slot must lie inside its function's `finalize_locals` size, slots must not overlap, and every local statement of the function must be certified | run.py A: `f-frame/generics_traits.local-slot-1` rejected with OBL-GLUE-FRAME |
| 4 | MEDIUM | M1 claim about the 18 accepted miscompiles is false | **fixed** (docs) | §5 and §7 item 3 corrected | run.py B: exactly the documented 16 stay accepted, and the false sentence is gone |
| 5 | MEDIUM | `CheckSound` is vacuous for complete certificates with calls and no `entry_pc` | **fixed**. External entry table still open | `entry_pc` is required for every complete certificate, and the fixtures updated. `check_entries` and `entries_given` are proved | run.py C: the review fixture without `entry_pc` is rejected (OBL-GLUE-ENTRY), and accepted with it |
| 6 | MEDIUM | `b0a4f0d` removed the only check on Rust coverage | **fixed** | `conformance/expected-support.json` (Haskell 42, Rust 8) and `hc-conform differential --expect`. `make conform` passes it | run.py D: a Rust stub that declines everything fails the gate (8 coverage failures, exit 1) |
| 7 | MEDIUM | `hc-opt` emits Sierra that upstream rejects (5 corpus programs) | **fixed** | `hc-opt --lower-with <hc-oracle>` refuses any output upstream does not lower: nothing is written, exit 3. The O1 bench's metered arm passes it | run.py E: over the corpus, 17 rewritten and lowered, 5 refused, 0 reported-but-rejected |
| 8 | MEDIUM | The o1 certificates' `gas-bounded-excess` claim is false on 4 of 7 workloads | **fixed** (claim withdrawn) | Relation renamed `gas-excess`, with no bound and the entry-store count kept for information. hc-opt does not lower, so it cannot bound the excess | run.py F: no certificate claims a bound that measurement violates |
| 9 | MEDIUM | On small budgets, o1 panics where upstream succeeds | **documented** (inherent to `stores`) | [O1-status §3](O1-status.md) states it and gives the sweep | run.py F: at n ∈ {0..3}, upstream's smallest sufficient budget is found by bisection. `o1_peel` (`gas-monotone`) must fit, and fits in 28 / 28. `o1` runs out in 14 / 28, allowed only because it claims no bound |
| 10 | LOW | D-EXEC does not look at gas | **fixed** | `CasmRun::Returned` records the gas counter, and a difference is `changed` / `gas`. 30 recipe verdicts changed (§5) | `hc-conform forgeries` replays every recorded verdict and reports STALE on any change |
| 11 | LOW | `#[inline(never)]` in `div12289` hides parity | **documented** | [O1-status §2](O1-status.md) | Measured: without it, upstream takes 8976 steps (0.945 of Cairo 0) and o1 8726 (0.919) |

Not fixed and still open:
- binding `entry_pc` to a deployed class's entry-point table (finding 5, second half);
- a checked gas solver (findings 1 and 2 now rest on upstream's metadata as a stated
  hypothesis);
- the 16 accepted vm-error forgeries in unregistered libfuncs (finding 4); 13 on `m1c/lean`;
- `hc-opt` refusing a whole program rather than only the loop rewrite upstream rejects
  (finding 7);
- `--lower-with` needs metered programs, because `hc-oracle casm` computes gas metadata.

Residual risk of the OBL-GLUE-FRAME check: it assumes `finalize_locals` runs with `ap = fp` (it
reserves `[ap, ap + k)`). It does not check that `ap` has not moved since the function's entry.

NEEDS-VERIFICATION: the on-chain impact of under-charging or minting gas, and how the
sequencer treats out-of-gas behaviour.

## Review 3 (adversarial review of `66dd4c1`)

The counterexamples are in `conformance/forgeries/review3/` (branch `review/m1c`, `1549694`,
merged and its worktree removed). `run.py` is now a regression gate in `make conform`: A always
runs, B when `O2_RUN` is set and C when `C0_PYTHON` is set. The reviewer measured exit 1 with 5
counterexamples standing; after the fixes it exits 0 with 0 standing, inside `make check` with
all three sections run.

| # | Severity | Finding | Status | Fix | Regression test |
|---|----------|---------|--------|-----|-----------------|
| 1 | HIGH | `hc-o2`'s affine rewrite (OBL-O2-AFFINE) miscompiles loops that read the updated accumulator | **fixed** | See [O2-status §5](O2-status.md) | `hc-opt-test` `two_acc`, `acc_mul2` (21 / 23 before, 23 / 23 after); run.py B |
| 2 | HIGH | A certificate chooses its own gas semantics through `inputs.meta` | **fixed** (binding by digest open) | `hc-check` rejects any certificate that names `inputs.meta`. Metadata comes only from the verifier: `hc-check --meta <m> <cert>...` or `hc-check sierra-casm … --meta <m>`. Every v1 verdict names the metadata file used and its row count. Both producers (`hs/hc-cert`, `rs/hc-oracle`) stop writing `inputs.meta` and still agree byte for byte. The checker tests get their metadata from `checker/test/meta.json` | `checker/test/reject/v1-inputs-meta.json` (the former accept fixture, which names `inputs.meta`); run.py A: the forged-metadata certificate is rejected, and the bare forgery with upstream's `--meta` is rejected with OBL-GLUE-INSTANCE |
| 3 | MEDIUM | O2 headline (0.9532, 6 / 7 at parity) rests on weak Cairo 0 baselines | **fixed** | `jmp`-loop variants for recurrence, u128_checked and div12289. O2 is now 1.1165 with 3 / 7 at parity, and O1 is 1.55 | run.py C |
| 4 | MEDIUM | `CheckSound` is vacuous on the corpus; D-EXEC undercounts gas miscompiles; partial correctness only | **partly fixed** (docs) | Partial correctness is a stated non-goal in the `check_sound` docstring (`Kernel.lean`). Still open: a D-EXEC gas-budget sweep, and a complete corpus certificate | none (no code change) |
| 5 | LOW | `hc-opt` without `--lower-with` can emit Sierra that upstream rejects; `bench/o2` does not pass it | **open** | `--lower-with` needs metered programs, and O2's O1 arm is unmetered. The failure stays loud (`o2-run casm` exits non-zero) | none |
| 6 | NIT | Stale gas text in `spec/HairyCairoSpec/Sierra/Libfuncs/Gas.lean` | **fixed** | The text now says `k` comes from the verifier-supplied `Meta` | Lean build |

Still open from review 3:
- ~~binding the metadata to the Sierra program~~: done on `r4/lean` (`sierra_sha256`, checked
  by a Lean SHA-256; the verdict prints the digest);
- a checked gas solver (OBL-LF-COST / OBL-GLUE-GAS);
- a D-EXEC gas-budget sweep, so that gas miscompiles show up as `changed`;
- a differential fuzzer over generated loop shapes for `hc-o2`.

NEEDS-VERIFICATION: any on-chain consequence of a gas-metadata mismatch.

Commands for review 3 (on the fix commit's tree, before committing; macOS aarch64, 2026-12-18):

| Command | Result |
|---|---|
| `cabal test hc-opt` before the `affineAt` fix, with the two new fixtures | 21 / 23 passed (`two_acc`, `acc_mul2` failed) |
| `make check O1_RUN=… O2_RUN=… C0_PYTHON=…` | exit 0, "make check: all green", real 2:48.67. Includes `hc-opt-test` 23 / 23; `hc-cert` "46 programs with registry claims, 46 accepted, 0 complete"; `ok reject/v1-inputs-meta.json`; differential casm haskell = oracle 46 pass, rust = oracle 42 pass; review2 0 standing; review3 0 standing |
| `python3 -I bench/o1/run.py` | exit 0, real 18.0 s; o1 geomean against Cairo 0 1.55 |
| `python3 -I bench/o2/run.py` | exit 0, real 16.1 s; o2 geomean against Cairo 0 1.1165, 3 / 7 at parity |
| `make bench` | exit 0, real 2:41.7. `parity-cairo0.json` unchanged. Only timings changed in `baseline-upstream-2.19.6.json`, so that file is not committed |

## Commands

**Integration r4 (`main`).** Logs in the session scratch directory
(`/private/tmp/claude-501/s/832703196465/scratchpad/int_*`).

| Command | Result |
|---------|--------|
| `make clean && /usr/bin/time -p make check` (includes `make conform`) | exit 0, real 443.00 s, "make check: all green"; numbers in [Integration r4](#integration-r4-main) |
| `/usr/bin/time -p make check` on the final integration commit (tree as committed) | exit 0, real 289.62 s, "make check: all green"; `hc-opt-test` 154 / 154 |
| `make pin-corpus`, `make forge` after the merges | exit 0; no file changed (1036 recipes) |
| `HC_CHECK=… cabal test --offline hc-cert` | "60 programs with registry claims, 60 accepted, 13 complete"; Haskell registry certificates and gas metadata byte-equal to the oracle's |
| per program: `hc-oracle cert --claims registry`, `hc-oracle gas-meta`, `hc-check sierra-casm … --meta` (scratch `int_rank.py`) | 61 / 61 accepted, 13 complete; 16 753 certified, 1 898 glue, 666 uncertified, 408 hints |
| `/usr/bin/time -p make bench` | exit 0, real 180.48 s; 71 programs |

**Earlier, `112019e`:**

Run from the repository root on `main` at `112019e` (the libfunc status edit and docs in this
commit change no code). Logs are in the session scratch directory, not in the repository.

| Command | Result |
|---------|--------|
| `make clean && /usr/bin/time -p make check` | exit 0, real 297.06 s, "make check: all green". `lint_structure: 0 problem(s)`; axiom audit 2 044 / 1 871; 8 Haskell test suites PASS, including `hc-opt-test` (O2 tests) (`hc-cert-test`: "46 programs with registry claims, 46 accepted, 0 complete"); review forgeries 5 cases, 0 failures; then all of `make conform` |
| `/usr/bin/time -p make conform` | exit 0, real 126.40 s; §3 to §5. review2 `run.py --only ABCDE`: "13 of 18 still accepted, as documented: True", "review2: 0 counterexample(s) standing" (its D section deliberately runs a declining Rust stub and expects 42 coverage-floor failures) |
| `/usr/bin/time -p make bench` | exit 0, real 150.13 s; §8 |
| Producer re-run (scratch script): per corpus program `hc-oracle gas-meta`, `hc-oracle cert --claims registry`, `hc-check sierra-casm … --meta`; `hc-hs compile --cert-v1 --claims registry` and `cmp` with the oracle's | real 9.22 s; 49 / 49 accepted, 0 complete; 9 876 / 1 405 / 810 / 10 certifiable-unclaimed / 250 hints; Haskell 46 produced, 46 byte-equal, 46 accepted |
| `python3 -I checker/test/claim_registry.py checker/.lake/build/bin/hc-check rs/target/release/hc-oracle conformance/corpus <scratch>` | 49 programs, 1 646 newly claimed statements, 0 failures |
| `grep -h '^status' libfuncs/*/libfunc.toml \| sort \| uniq -c` (after the status update) | 82 certified, 63 reproduced, 142 unimplemented |
| Python scan of the `Invocation` statements of the 46 Haskell-floor programs, joined with `libfunc.toml` | 120 generic libfuncs: 57 certified, 63 reproduced |

Builder-branch measurements that were not re-run here (from the `m1c/*` reports): `m1c/rs`'s
scratch `make forge` (818 recipes) and its replay.

NEEDS-VERIFICATION: Starknet readings in this report must be checked before anyone relies on
them: the gas counter as a resource bound and whether these costs match Starknet's charging;
the meaning of a range check (`< 2^128`) and the `KnownSmallRhs` bound
(`rhs.upper · 2^128 ≤ prime`), read from upstream source and checked only against corpus bytes;
syscall costs and hint semantics of the libfuncs `m1c/prod` ported (checked only by byte
equality with the oracle); any security reading of the accepted miscompiles.
