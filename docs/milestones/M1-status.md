# M1 status: certified Sierra→CASM on a libfunc subset

Measured on `main` after merging `m1x/lean`, `m1x/hs`, `m1x/rs` and `o1/pilot` into `5a3b0ce`,
plus one integration fix (`b0a4f0d`) and the libfunc status update in this commit. macOS aarch64
(Apple M5 Max), 2026-12-18. `make check`, `make conform` and `make bench` ran in that order
after `make clean`, on the clean tree `b0a4f0d`. Every number below comes from a command listed
in [Commands](#commands); nothing is estimated.

**Verdict: M1 is not exited.** Since `5a3b0ce`:
- the Haskell compiler is byte-identical to the oracle on 42 / 49 corpus programs (was 8);
- a Rust compiler exists (8 / 49);
- 26 of the 28 subset libfuncs are `certified`;
- a soundness theorem is proved for call-free programs.

What still blocks exit (§7): `check_sound` is unproved for programs with calls, the Rust
compiler lags Haskell on 34 programs, two subset libfuncs are only reproduced, and no corpus
certificate is `complete`.

## 1. The pipeline as wired

```
corpus/<case>/program.cairo
  └─ oracle (cairo-lang 2.19.6)        → pinned program.sierra.json, program.casm.json, run.json
       ├─ hc-hs compile --cert-v1      → casm.json + hc-cert/sierra-casm/v1 certificate (Haskell, reference)
       └─ hc compile --cert-v1         → the same from rs/hc-compile (Rust port)
            ├─ = pinned CASM            every field but `producer`
            ├─ = oracle certificate     byte for byte
            ├─ Rust = Haskell           CASM and certificate (D-HS-RS)
            ├─ = oracle run             values and status
            └─ hc-check sierra-casm     accept
forgeries/sierra-casm/*.json (recipes over the oracle's genuine triples)
  ├─ hc-check sierra-casm               every claimed forgery must be rejected
  └─ upstream VM (D-EXEC)               each forgery's CASM is run; the verdict is recorded and replayed
```

## 2. Libfuncs covered

`grep -h '^status' libfuncs/*/libfunc.toml | sort | uniq -c` (287 generic libfuncs of upstream
2.19.6):

| Status | 5a3b0ce | after `m1x/lean` | now | Meaning |
|--------|-------:|----------------:|----:|---------|
| `certified` | 30 | 77 | **77** | Lean refinement proof of upstream's implementation (`lean_module`) |
| `reproduced` | 19 | 11 | **55** | byte-identical to upstream through `hs/hc-compile` on at least one corpus program; not proved |
| `unimplemented` | 238 | 199 | **155** | |
| **covered** | 49 | 88 | **132 / 287** | certified or reproduced |

Where the changes come from:
- **The 47 new `certified` entries** come from `m1x/lean`:
  - locals: `store_local`, `alloc_local`, `finalize_locals`;
  - gas: `withdraw_gas`, `redeposit_gas`;
  - ap tracking: `revoke_ap_tracking`, `disable_ap_tracking`, `enable_ap_tracking`;
  - structs: `struct_construct`, `struct_deconstruct`;
  - passthrough and family entries, for example `snapshot_take` and `get_available_gas` as `dup`,
    and `u*_is_zero` as `felt252_is_zero`.
- **The 44 new `reproduced` entries** were set in this integration. They are the `unimplemented`
  libfuncs that the 42 byte-identical Haskell programs invoke, counted from the corpus Sierra
  statements. Each entry's `notes` lists those programs.
- Of the 105 generic libfuncs that the 42 byte-identical programs invoke, 50 are `certified`
  and 55 `reproduced`.

**M1 subset** (28 ids, [13-roadmap](../spec/13-roadmap.md)): 26 `certified`, 2 `reproduced`
(`u128_guarantee_mul`, `u128s_from_felt252`), 0 unimplemented.

Caveats on what `certified` means here:
- **Gas: constant-cost form only.** `withdraw_gas` and `redeposit_gas` are certified only in
  that form. The proof is a cost relation, assuming `g < 2^128`:
  - branch 0 is taken iff `k ≤ g`, and leaves `g − k`;
  - branch 1 is taken iff `g < k`, and leaves `g` unchanged.
- **Gas: where `k` comes from.** For `withdraw_gas` it is the code word. For `redeposit_gas` it
  is the certificate, which is unchecked. Nothing ties `k` to upstream's gas metadata
  (OBL-LF-COST / OBL-GLUE-GAS).
- **Gas: corpus cost-table forms are not claimed.** That is 6 `redeposit_gas` and 4
  `withdraw_gas` statements (counts from `m1x/lean`'s `claim_registry.py` run).
- **The status runs ahead of the spec.**
  [11 §DEP](../spec/11-layout-and-dependency-rules.md) defines `certified` as including
  OBL-LF-COST, and no libfunc proves that yet. The status follows existing practice, not that
  definition.
- **Producers do not claim the new entries yet** (`hc-oracle cert`, `hs/hc-cert`). `hc-check`
  reports 1 564 statements in the 49 oracle certificates as "certifiable, left unclaimed by
  the producer" (§4).

## 3. Corpus: byte-identical / total

From `make conform` (`hc-conform differential`):

| Compiler | Identical to the oracle (CASM) | Certificate = oracle | Run = oracle | Unsupported (exit 3) | Total |
|----------|----:|----:|----:|----:|----:|
| Haskell (`hc-hs compile`) | **42** | 42 | 42 | 7 | 49 |
| Rust (`hc compile`, `rs/hc-compile`) | **8** | 8 | 8 | 41 | 49 |

D-HS-RS (Rust = Haskell, on both CASM and certificate): 8 pass and 0 fail; on 7 programs both
decline; **34 are pending because Rust lags**; total 49.

Haskell declines 7 programs. The first unsupported libfunc of each:

| Program | First unsupported libfunc |
|---------|---------------------------|
| `dict_entry`, `dict_felt` | `felt252_dict_new` |
| `ec_ops` | `ec_point_try_new_nz` |
| `keccak_u256` | `keccak_syscall` |
| `sha256_words` | `sha256_state_handle_init` |
| `circuit_modmul` | `try_into_circuit_modulus` |
| `integer_sqrt` | `u64_sqrt` |

Rust declines 41 programs, with the same first libfuncs as Haskell had at `5a3b0ce`
(`redeposit_gas` 19, `alloc_local` 5, and so on). `rs/hc-compile` was ported from that Haskell.

**Integration change.** The pairwise stage used to fail whenever one compiler compiled a program
the other declined. After the merge that gave 68 failures: 34 programs, each failing on CASM
and on certificate. `b0a4f0d` (`rs/hc-conform/src/differential.rs`) changes this:
- Rust declining what Haskell compiles now counts as *pending*, reported as
  "rust lags haskell: \<libfunc\>".
- Rust compiling what Haskell declines is still a failure.

So D-HS-RS = 0 diffs holds only on the 8 programs both compile.

Other results from the same run:

| Check | Result |
|-------|--------|
| `hc-conform verify` (oracle re-pins) | 49 programs, 0 failures |
| Type sizes | 49 programs, 946 sized types, 0 mismatches |
| `sierra-sections` (Rust = Haskell) | 49 pass |
| `sierra-text` | PENDING 49 in both |

## 4. Certificates

| What | Result |
|------|--------|
| Haskell v1 certificates byte-identical to the oracle's | 42 / 42 compiled programs |
| Haskell v1 certificates accepted by `hc-check sierra-casm` | 42 / 42 |
| Rust v1 certificates equal to the oracle's | 8 / 8 |
| Rust v1 certificates accepted | 8 / 8 |
| Oracle v1 certificates accepted (genuine triples, all corpus programs) | 49 / 49, all `partial` |
| `complete` certificates on corpus programs | none |
| M0 `casm-encoding` envelopes accepted | 49 / 49 |
| Checker test suite (`make test-lean`) | 35 ok, 0 BAD (21 accept, 14 reject); review forgeries: 5 cases, 0 failures |

The 49 oracle certificates contain 12 091 statements:

| Statement kind | Count |
|----------------|------:|
| Certified *conditionally* (every certificate is `partial`) | 8 230 |
| Glue | 1 405 |
| Uncertified | 2 456 |
| of which certifiable by the merged checker but not claimed by the producer | 1 564 |

They also constrain 100 hints.

**Entry table (M1-5): partly closed.** `m1x/lean` added `functions[i].entry_pc` to the
certificate.
- Any given entry must be the pc of the function's entry statement; otherwise the checker
  rejects with OBL-GLUE-ENTRY.
- The table is *required* only for `complete` call-free certificates. It stays optional for
  `complete` certificates with calls, because the review fixtures in
  `conformance/forgeries/review/` lack it.
- No producer emits it yet.
- The format is documented in `checker/README.md`.

## 5. Forgeries

`make conform` replayed 791 Sierra→CASM recipes over 49 cases (738 at `5a3b0ce`). The new ones
are 49 `code-prefix` recipes and 4 `paired-call-ap-change` recipes; the latter pair a
certificate edit with the matching CASM edit. All 49 genuine triples were accepted.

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

**Claimed forgeries rejected: 727 / 727.** The M0 `casm-encoding` set has 251 forgeries and 49
genuine envelopes, with 0 failures.

### Execution-confirmed (D-EXEC)

Each forgery's CASM is spliced into upstream's program and run on the upstream VM with the
corpus input, then compared with the genuine run:
- *changed*: the values, the status, a vm-error, the step limit or a runner panic differ;
- *same*: the result is identical, or the CASM is identical for a certificate-only edit.

| Group | changed | same | not run |
|-------|--------:|-----:|--------:|
| Claimed, rejected (727) | **181** | 497 | 49 (F-BIND, programs swapped) |
| Unclaimed, rejected (1) | 0 | 1 | 0 |
| Unclaimed, **accepted** (63) | **18** | 45 | 0 |

Execution confirms 181 rejected forgeries as real miscompiles.

**18 accepted forgeries are confirmed miscompiles.** All 18 are vm-errors: 15 F-HINT, 2 F-GAS and
1 F-INSTANCE. Each lies inside a statement that a `partial` certificate leaves uncertified.
- The v1 scope rule allows this, so it is not a checker soundness failure.
- It is concrete evidence that `partial` certificates do not protect the statements they leave
  uncertified.
- Each of the 18 becomes claimed, and must then be rejected, once the producers claim the newly
  certified libfuncs (§2).

## 6. `check_sound`

| Statement | Status |
|-----------|--------|
| `CheckSound : Prop`: all `complete` certificates (`checker/HairyCairoChecker/SierraCasm/Kernel.lean`) | **stated, not proved** |
| `check_sound_callFree`: call-free programs, loops included | **proved** |

**How `check_sound_callFree` is proved.** By induction on run length, on top of `Annot.sound`
(`spec/HairyCairoSpec/Refine/Soundness.lean`). The conclusion is a disjunction:
- the CASM run is matched by a Sierra `Returns`, with the results at `[ap−m, ap−1]` and fp
  unchanged; or
- the Sierra execution reaches an `IllTyped` invocation.

Its hypotheses:
- memory is total;
- code lies below 2^64;
- ap < 2^64 at every visited state;
- `RcHyp` holds at each statement;
- arguments sit at `[fp−n−2, fp−3]`.

For `complete` call-free certificates, `check` runs this kernel after the glue and fails with
OBL-SOUND if the two disagree.

**Axiom audit:** 1 714 theorems and 1 714 definitions, all within `propext`,
`Classical.choice` and `Quot.sound`. The previous M1 measurement was 1 370 / 1 475.

**Open:**
- `function_call` needs frame and stack composition. Until then the glue is trusted for every
  program with calls.
- `RcHyp` must be discharged from the range-check segment.
- The `IllTyped` disjunct must be removed using Sierra typing.
- Memory totality is still a hypothesis.
- Gas (OBL-LF-COST, OBL-GLUE-GAS) is not covered.

The README sentence "the trust base is a target" stays; lint rule REQ-SND-1 enforces it.

## 7. M1 exit criteria

Against [13-roadmap §M1](../spec/13-roadmap.md):

| Criterion | Met? | Evidence |
|-----------|------|----------|
| Haskell and Rust byte-identical to the oracle on every corpus case restricted to the subset | **Haskell yes, Rust no** | Haskell 42 / 49; the 7 declined use libfuncs outside the subset (§3). Rust 8 / 49 |
| D-HS-RS = 0 diffs, certificates included | **no** | 0 diffs on the 8 programs both compile; 34 pending (Rust lags) |
| `hc-check` accepts every corpus output | yes, for what is produced | 49 / 49 oracle, 42 / 42 Haskell, 8 / 8 Rust; all `partial` |
| `check_sound` proved, no forbidden axioms | **no** | proved for call-free programs only (§6); axioms clean |
| Every subset libfunc `certified` | **no** | 26 / 28; `u128_guarantee_mul` and `u128s_from_felt252` are only reproduced |
| F-INSTANCE, F-HINT, F-BRANCH, F-AP: at least one forgery per subset libfunc, all rejected | **not measured per libfunc** | every claimed forgery is rejected (727 / 727), but recipes are one site per operator and case, not per libfunc |

**M1 is not exited.** The remaining work, roughly largest first:
1. `check_sound` with calls.
2. Port the Haskell additions to `rs/hc-compile` (34 programs).
3. Make the producers claim the new registry entries and emit `entry_pc`. This turns the 18
   unclaimed miscompiles into rejections.
4. Certify `u128s_from_felt252` and `u128_guarantee_mul`. For `u128s_from_felt252` this means
   about 14 instructions and a uniqueness argument for 2^128·x + y mod PRIME.
5. Tie gas to upstream metadata (OBL-LF-COST / OBL-GLUE-GAS).
6. Generate forgeries per subset libfunc.

## 8. Benchmarks

`make bench` (upstream only, 59 programs) changed only in timings and provenance. Totals:
639 924 steps, 4 807 holes, 75 576 range checks, 21 637 bytecode words.

The Cairo 0 parity scoreboard (`bench/results/parity-cairo0.json`, from `m1x/rs`) covers 11
workloads:

| Arm | At parity | Geomean steps / Cairo 0 |
|-----|----------:|------------------------:|
| upstream, no gas | 0 / 11 | 1.31 |
| upstream, gas | 0 / 11 | 1.842 |
| hairy-cairo | 0 / 1 | 1.598 (`felt_loop` only) |

The hairy-cairo arm runs the *Rust* compiler and scores a workload only when the CASM equals the
oracle's and `hc-check` accepts the certificate. Rust does not support the other 10 workloads.
Optimisation results are in [O1-status](O1-status.md).

## Commands

Run from the repository root. `make clean` (build outputs only) ran first.

| Command | Result |
|---------|--------|
| `make clean && /usr/bin/time -p make check`, at `b0a4f0d` | exit 0, real 274.55 s, "make check: all green" (contents below) |
| `/usr/bin/time -p make conform` | exit 0, real 113.21 s; results in §3 to §5 |
| `/usr/bin/time -p make bench` | exit 0, real 151.80 s; writes both scoreboards |
| `make clean && make check` on the plain merge, before `b0a4f0d` | exit 2: `68 failure(s)`, all "one implementation compiles what the other declines" (§3) |
| `grep -h '^status' libfuncs/*/libfunc.toml \| sort \| uniq -c` | 77 certified, 55 reproduced, 155 unimplemented |
| Python scan of the `Invocation` statements in `conformance/corpus/*/program.sierra.json`, excluding the 7 programs Haskell declines, joined with the `libfunc.toml` statuses | 105 libfuncs. Before the status update: 50 certified, 11 reproduced, 44 unimplemented |
| For each corpus program, `hc-oracle cert <sierra> -o c.json && hc-check sierra-casm <sierra> <casm> c.json`, summed | 49 / 49 accepted, all partial; 8 230 / 1 405 / 2 456 / 1 564 certifiable-unclaimed / 100 hints |

What the `make check` run covered:
- `lint_structure: 0 problem(s)`;
- the axiom audit (1 714 / 1 714);
- cargo fmt, clippy and test;
- 8 Haskell test suites PASS, including `hc-opt-test`;
- checker tests: 35 ok;
- review forgeries: 5 cases, 0 failures;
- then all of `make conform`.

Logs were kept in the session scratch directory, not in the repository; re-run the commands to
reproduce.

NEEDS-VERIFICATION: Starknet readings in this report must be checked before anyone relies on
them. These are: the gas counter as a resource bound, whether these costs match Starknet's
charging, the meaning of a range check upstream, and any security reading of the 18 accepted
miscompiles.
