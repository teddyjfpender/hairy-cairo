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

**Update on `m1c/lean` (local branch, not merged).**
- `check_sound : CheckSound` is **proved for every program, calls and recursion included**
  (`checker/HairyCairoChecker/SierraCasm/Kernel.lean`, kernel `Annot.soundC` in
  `spec/HairyCairoSpec/Refine/Calls.lean`). It applies to `complete` certificates only, and no
  corpus certificate is complete. The hypotheses are unchanged except as listed in §6.
- `array_new` and `u8/u16/u32/u64_safe_divmod` are certified and claimed. `claim_registry.py`
  now claims 1 646 statements (was 1 554), with 0 failures.
- Review 2 §B: 13 of the 18 vm-error forgeries stay accepted (was 16).
- Still open: `RcHyp` and the `IllTyped` disjunct, checked gas, the remaining unregistered
  libfuncs, and O1 checker rules. §6 and §7 give details.

**Update after review 2 (`8851be5`, merged into `main`).** An adversarial review of `8e1dd38`
found 11 issues, two of them HIGH: `hc-check` accepted claimed gas forgeries, and `CheckSound`
was stated against a Sierra semantics the artifact under check chose. Both are fixed: gas
amounts now come only from upstream's metadata, an explicit checker input. §9 lists every
finding with its status and regression test. Sections 2 to 7 below have been updated where a
fix changed a number or a claim. Everything else is as measured at `b0a4f0d`.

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
- **Gas: where `k` comes from.** Since review 2 (finding 1), `k` comes from upstream's gas
  metadata only. `hc-oracle gas-meta` writes it, and `hc-check --meta` reads it. The code word
  and the certificate no longer supply it.
  - Without the metadata, a claimed `withdraw_gas` or `redeposit_gas` is rejected (OBL-LF-COST).
  - With it, the builder emits the code for upstream's `k`, and byte equality rejects any
    other `k`.
  - The metadata is trusted input: no checked gas solver re-derives it (OBL-LF-COST /
    OBL-GLUE-GAS). So the gas statements are certified *conditionally on upstream's solver*.
  - Before the fix, the code or the certificate supplied `k`, so a consistent forgery was
    accepted. Example: `loop_sum` charging 1 instead of 1840.
- **Gas: corpus cost-table forms are not claimed.** That is 6 `redeposit_gas` and 4
  `withdraw_gas` statements (counts from `m1x/lean`'s `claim_registry.py` run).
- **The status runs ahead of the spec.**
  [11 §DEP](../spec/11-layout-and-dependency-rules.md) defines `certified` as including
  OBL-LF-COST, and no libfunc proves that yet. The status follows existing practice, not that
  definition.
- **Producers do not claim the new entries yet** (`hc-oracle cert`, `hs/hc-cert`). `hc-check`
  reports 1 217 statements in the 49 oracle certificates as "certifiable, left unclaimed by
  the producer" (§4). It reported 1 564 before review 2; without `--meta` the 347 gas
  statements are no longer certifiable.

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
| of which certifiable by the merged checker but not claimed by the producer | 1 217 (1 564 before review 2: the 347 gas statements need `--meta` now) |

They also constrain 100 hints.

**Entry table (M1-5): partly closed.** `m1x/lean` added `functions[i].entry_pc` to the
certificate.
- Any given entry must be the pc of the function's entry statement; otherwise the checker
  rejects with OBL-GLUE-ENTRY.
- The table is *required* for every `complete` certificate, with or without calls (review 2,
  finding 5). The three complete review fixtures in `conformance/forgeries/review/` now carry it.
  Before this fix, a complete certificate with calls and no table was accepted, which made
  `CheckSound` vacuous for it.
- The table is bound only to the certificate's own pcs. No deployed class's entry-point table
  is an input, so M1-5 binds nothing external yet.
- No producer emits it yet.
- The format is documented in `checker/README.md`.

With upstream's gas metadata, `checker/test/claim_registry.py` claims 1 554 more statements
over the 49 corpus programs and gets 0 failures. Among them are 279 `redeposit_gas`,
58 `withdraw_gas`, 18 `alloc_local` and 11 `finalize_locals`, all passing the new
OBL-GLUE-FRAME check.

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

Since review 2 (finding 10), D-EXEC also compares the gas counter left at return. A run with
the same status and values but different remaining gas is *changed* (`gas`). This moved 30
recipes from *same* to *changed*: 27 unclaimed F-GAS, 2 claimed F-BRANCH and 1 claimed
F-INSTANCE. `make forge` regenerated the recipes, and only those 30 `execution` fields
changed.

| Group | changed | same | not run |
|-------|--------:|-----:|--------:|
| Claimed, rejected (727) | **184** (181 before) | 494 | 49 (F-BIND, programs swapped) |
| Unclaimed, rejected (1) | 0 | 1 | 0 |
| Unclaimed, **accepted** (63) | **45** (18 before) | 18 | 0 |

Execution confirms 184 rejected forgeries as real miscompiles.

**45 accepted forgeries are confirmed miscompiles.** 18 are vm-errors: 15 F-HINT, 2 F-GAS and
1 F-INSTANCE. The other 27 are F-GAS that leave a different gas counter. Each lies inside a
statement that a `partial` certificate leaves uncertified.
- The v1 scope rule allows this, so it is not a checker soundness failure.
- It is concrete evidence that `partial` certificates do not protect the statements they leave
  uncertified.
- **Claiming the registry does not fix most of them.** This corrects the earlier text, which
  said each of the 18 would be rejected once producers claim the new libfuncs (review 2,
  finding 4). Replaying the 17 replayable vm-error forgeries on registry-claimed certificates,
  with upstream's gas metadata:
  - **16 stay accepted**, because their statements are not in the registry: `withdraw_gas`
    cost-table forms, `withdraw_gas_all`, `downcast`, `bounded_int_constrain`,
    `u*_safe_divmod`, `array_new` and others.
  - Only `recursion_fib.swap-hint-kind` becomes claimed and is rejected.
  - `bitwise_ops.truncate-body` is not replayed: its edit kind is not supported by the runner.

  Rejecting the 16 needs registry entries for those libfuncs.
  `conformance/forgeries/review2/run.py` section B pins this set.
  On `m1c/lean`, `array_new` and `u8..u64_safe_divmod` are certified and claimed. Three more are
  rejected (`panic_path.swap-hint-kind`, `u16_math.drop-hint-assert`,
  `u16_math.swap-hint-kind`), and 13 stay accepted.

## 6. `check_sound`

| Statement | Status |
|-----------|--------|
| `CheckSound : Prop`: all `complete` certificates (`checker/HairyCairoChecker/SierraCasm/Kernel.lean`) | **proved** on `m1c/lean` (`check_sound`), calls and recursion included |
| `check_sound_callFree`: call-free programs, loops included | **proved** |
| `Sierra.implFor_sem`, `meaning_of_instAt`: the semantics depends on `p` and upstream's metadata only | **proved** (review 2) |
| `check_entries`, `entries_given`: an accepted complete certificate gives every function's entry | **proved** (review 2) |

**What the semantics is (review 2, finding 2).** Both theorems conclude
`Returns (meaning p md) ...`. Before the fix, `meaning p c cert` built the semantics from
amounts read out of the CASM and the certificate being checked. "Refines the Sierra function"
therefore meant the Sierra program *as reinterpreted by the compiler under check*. Finding 1's
gas forgeries were accepted under exactly that semantics.

Now:
- `meaning p md` depends only on the Sierra program and on `md`, upstream's gas metadata.
- `md` is an explicit input of `check`, so it is a hypothesis of both theorems. They say
  nothing if `md` is not upstream's.
- The layout amounts the artifact still supplies (`align`, a local's slot, the locals frame
  size) change no statement's meaning. `Sierra.implFor_sem` proves this.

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

**Axiom audit:** 1 807 theorems and 1 745 definitions, all within `propext`,
`Classical.choice` and `Quot.sound` (after review 2; the line read 1 714 / 1 714 before it).

**`check_sound` with calls (`m1c/lean`).**
- **Restated.** `CheckSound` is now stated over `RunS`, a run constrained by the full register
  state. The run stays in the code, and it never sits at a return pc with `fp = F`, where `F` is
  the caller's frame. It ends at such a return pc with `fp = F`, and it starts with `ap = fp`.
  The old body-only form would be false for programs with calls, because a callee's `ret`
  executes.
- **Call statements.** `meaning` gives a `function_call` the semantics `PStmt.call`: run the
  callee's Sierra body on the arguments and bind its results.
- **`kernelC`.** The checker runs this kernel on every accepted complete certificate and fails
  with OBL-SOUND if it disagrees. It checks:
  - per-statement frame facts `Frm`: return sizes, the function's ap change, and `ap - fp`;
  - reference survival across calls (`Env.keepAcross`): ap-based references shift by `d + 2`
    when the callee's ap change `d` is known, and are dropped otherwise.
- **Proof.** Strong induction on run length. A callee frame is `fp' = ap + 2` and lies strictly
  above every caller frame. The run is split at the callee's own `ret`.
- **Axiom audit:** 2 044 theorems and 1 871 definitions, all within the permitted three
  (`cd checker && lake env lean ../tools/axiom_audit.lean`).

**Open:**
- No corpus certificate is `complete`, so `check_sound` covers no corpus program yet. The
  producers must emit complete certificates.
- `RcHyp` must be discharged from the range-check segment.
- The `IllTyped` disjunct must be removed using Sierra typing.
- Memory totality is still a hypothesis.
- Gas (OBL-LF-COST, OBL-GLUE-GAS) is not covered: the amounts are upstream's metadata, trusted.

The README sentence "the trust base is a target" was removed on `m1c/lean`, as lint rule
REQ-SND-1 requires once `check_sound` is proved. The README now states the hypotheses and the
`complete`-only scope.

## 7. M1 exit criteria

Against [13-roadmap §M1](../spec/13-roadmap.md):

| Criterion | Met? | Evidence |
|-----------|------|----------|
| Haskell and Rust byte-identical to the oracle on every corpus case restricted to the subset | **Haskell yes, Rust no** | Haskell 42 / 49; the 7 declined use libfuncs outside the subset (§3). Rust 8 / 49 |
| D-HS-RS = 0 diffs, certificates included | **no** | 0 diffs on the 8 programs both compile; 34 pending (Rust lags) |
| `hc-check` accepts every corpus output | yes, for what is produced | 49 / 49 oracle, 42 / 42 Haskell, 8 / 8 Rust; all `partial` |
| `check_sound` proved, no forbidden axioms | **yes on `m1c/lean`, under hypotheses** | proved for all programs with complete certificates (§6). Hypotheses: `RcHyp`, the `IllTyped` disjunct, memory totality, upstream gas metadata. Axioms clean |
| Every subset libfunc `certified` | **no** | 26 / 28; `u128_guarantee_mul` and `u128s_from_felt252` are only reproduced |
| F-INSTANCE, F-HINT, F-BRANCH, F-AP: at least one forgery per subset libfunc, all rejected | **not measured per libfunc** | every claimed forgery is rejected (727 / 727), but recipes are one site per operator and case, not per libfunc |

**M1 is not exited.** The remaining work, roughly largest first:
1. `check_sound` with calls.
2. Port the Haskell additions to `rs/hc-compile` (34 programs).
3. Make the producers claim the new registry entries, pass upstream's gas metadata, and emit
   `entry_pc`. This turns only 1 of the 18 vm-error miscompiles into a rejection
   (`recursion_fib.swap-hint-kind`). The other 16 replayable ones need registry entries for
   their libfuncs (§5).
4. Certify `u128s_from_felt252` and `u128_guarantee_mul`. For `u128s_from_felt252` this means
   about 14 instructions and a uniqueness argument for 2^128·x + y mod PRIME.
5. Check gas instead of trusting upstream's metadata (OBL-LF-COST / OBL-GLUE-GAS). Since
   review 2 the amounts come from that metadata, an explicit checker input, but a checked gas
   solver is still missing.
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

## 9. Review 2 findings (`8851be5`, against `8e1dd38`)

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

Review 2 fixes, on `main` after merging `review/m1x` (`8851be5`):

| Command | Result |
|---------|--------|
| `O1_RUN=<o1-run> python3 -I conformance/forgeries/review2/run.py`, at `8851be5` before the fixes | exit 1, real 14.89 s, "34 counterexample(s) standing" (A 4, B 16, C 1, D 1, E 5, F 7) |
| `make clean && /usr/bin/time -p make check O1_RUN=<o1-run>` after the fixes (runs run.py sections A to F inside `make conform`) | exit 0, real 296.92 s, "make check: all green". `lint_structure: 0 problem(s)`; axiom audit 1 807 theorems / 1 745 definitions; checker tests 35 ok; review forgeries 5 cases, 0 failures; coverage floor Haskell 42 / 42, Rust 8 / 8; forgeries 727 / 727 claimed rejected, 49 / 49 genuine accepted; "review2: 0 counterexample(s) standing" |
| `/usr/bin/time -p make bench` after the fixes | exit 0, real 148.16 s. Totals unchanged (639 924 steps, 4 807 holes, 75 576 range checks, 21 637 words); only timings differed, so the scoreboard was not re-committed |
| `python3 -I checker/test/claim_registry.py <hc-check> <hc-oracle> conformance/corpus <scratch>` | 49 programs, 1 554 newly claimed statements, 0 failures |
| For each corpus program, `hc-oracle cert` + `hc-check sierra-casm` (no `--meta`), summed | 49 / 49 accepted; 8 230 certified / 1 405 glue / 2 456 uncertified / 1 217 certifiable-unclaimed / 100 hints |
| `hc-conform forge --corpus conformance/corpus --out conformance/forgeries/sierra-casm` | 791 recipes. The diff is 30 `execution` verdicts `same/identical-result` → `changed/gas` |
| `div12289` without `#[inline(never)]`: `o1-run sierra` + `o1-run run --arg 256`, upstream and `hc-opt --range on --loop stores` | 8976 and 8726 steps, values `[44560970, 1632310]` |

Logs were kept in the session scratch directory, not in the repository; re-run the commands to
reproduce.

NEEDS-VERIFICATION: Starknet readings in this report must be checked before anyone relies on
them. These are: the gas counter as a resource bound, whether these costs match Starknet's
charging, the meaning of a range check upstream, and any security reading of the 18 accepted
miscompiles.
