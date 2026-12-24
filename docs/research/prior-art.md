# Prior art: the starknet-innovation Cairo optimisation campaign

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

Status: research note for branch `eff/cairo0`. Owner: hairy-cairo maintainers.
Purpose: catalogue every optimisation technique found by the starknet-innovation
Cairo fork and the cairo-compiler-challenge, record what was measured and proved,
and map each technique onto hairy-cairo's design (SPEC.md, docs/spec/07-optimiser.md).

North star this note serves: modern Cairo (cairo-lang 2.19.x syntax) compiled by
hairy-cairo should reach hand-written Cairo 0 cost or better in VM steps, memory holes,
range checks and builtin usage, while keeping Sierra's safety guarantees and checking
every output with a Lean certificate.

## 0. Provenance and honesty rules

Both sources are public, Apache-2.0. They are cloned read-only. Nothing from them is
copied into hairy-cairo code. Paths below are relative to the clone roots.

| Source | Clone | HEAD (command: `git rev-parse HEAD`) |
|---|---|---|
| starknet-innovation/cairo-compiler-challenge ("ccc") | `/private/tmp/claude-501/s/832703196465/scratchpad/snin/ccc` | `000f2eb17b21cd602fc3a3764f5de6a4c581b3af` |
| starknet-innovation/cairo (the fork) | `/private/tmp/claude-501/s/832703196465/scratchpad/snin/cairo` (depth-200 clone) | `953a81ec181d48684dd4ba1b85e6357a47274213` |
| Upstream base of the fork | starkware-libs/cairo | `5972a12ede7ef3e197da187f10c5ff20ca47278b` |

Figures we computed ourselves, with the commands:

| Figure | Value | Command (run in the clone root) |
|---|---|---|
| Round directories in ccc | 185 | `ls rounds \| wc -l` |
| Lean files in ccc | 297 | `find . -name '*.lean' \| wc -l` |
| Fork commits beyond upstream base | 183 | `git log --oneline 5972a12..HEAD \| wc -l` |
| of which `perf(...)` | 163 (137 `perf(lowering)`, 7 `perf(filesystem)`, 6 `perf(sierra)`, 4 `perf(corelib)`, 3 `perf(compiler)`, 2 `perf(casm)`) | `git log --format=%s 5972a12..HEAD \| sed -E 's/^([a-z]+)\(([a-z0-9-]+)\).*/\1(\2)/' \| sort \| uniq -c` |
| Fork code delta (excluding test data, JSON, Sierra fixtures) | 149 files, +24,079 / −569 lines | `git diff --shortstat 5972a12 HEAD -- crates ':!*test_data*' ':!*.json' ':!*.sierra'` |
| Modules under `cairo-lang-lowering/src/optimizations/const_folding/` | 30 entries, plus 31 under `arithmetic/` | `ls ... \| wc -l` |

**Every other number in this file is theirs**, quoted from the cited README, and
was **not reproduced by us**. Their host was Apple M4 Max, macOS 15.3.1, Rust 1.97.1,
one Rayon thread, A/B/B/A order (stated in nearly every round). Their gas figures are
the Cairo test runner's *estimate*, not network fees. They state that no number
measures proving time (`rounds/adoption/CHECKPOINT.md`). Their cost changes on
synthetic generated suites are not representative of deployed traffic, and they
say so in each round.

Claims about Starknet protocol behaviour (what is compiled on-chain, how gas is
charged, which libfuncs are allowed) are marked **NEEDS-VERIFICATION**.

## 1. What they achieved, in one table

Cumulative comparison, unmodified user sources, each compiler with its own corelib,
pinned upstream `5972a12ed` versus integrated release "Equinox" `c8dca1b63`.
Source: `rounds/stock/README.md`.

| Suite | VM steps | Range checks | Gas (estimate) | Holes |
|---|---:|---:|---:|---:|
| 87 upstream contract tests | 178,419 → 168,211 | 13,714 → 13,411 | 66,311,544 → 64,989,194 | 9,741 → 8,435 |
| 59 authored Cairo examples | 83,104 → 59,116 | 11,201 → 6,908 | 9,300,210 → 6,463,870 | 1,943 → 477 |
| One more ERC20 transfer | 350 → 308 | 27 → 21 | 256,360 → 243,620 | 71 → 69 |
| SHRiNCS SHA-256 account validation | 3,125,359 → 1,484,055 | 506,513 → 188,439 | 4,340,622,515 → 4,105,057,089 | 207,924 → 24,245 |
| SHRiNCS BLAKE2s account validation | 462,057 → 364,628 | 82,814 → 55,999 | 61,744,950 → 49,637,760 | 16,443 → 14,018 |
| Mixed 64-staker query | 93,869 → 84,905 | 9,374 → 6,942 | 41,993,190 → 40,848,260 | 17,657 → **19,193** |
| 256-position pool query | 194,109 → 184,836 | 23,989 → 21,673 | 86,320,620 → 85,468,680 | 11,752 → **13,032** |

Reading of this table:

- Arithmetic- and decoding-heavy code gains a lot (SHA-256 validation: 2.1x fewer
  steps, 8.6x fewer holes). Ordinary contract code gains a few percent (87 upstream
  tests: about 6% fewer steps, 2% less estimated gas).
- Gas falls much less than steps on syscall-dominated code. Their note: SHA-256
  still performs all 4,524 block syscalls, so "saving 23.62% of steps saves 2.53% of
  gas there" (`rounds/flow/RESULTS.md`).
- Holes **rise** on the two staking queries. Memory layout was never optimised as such.
- Two empty workloads got costlier (`batch_transfer_0` 54 → 60 steps, `records_0`
  39 → 40), and repeated literal tables improved "by over 20 times" in isolation
  (`rounds/stock/README.md`).
- **No comparison against Cairo 0 exists anywhere in either repository.**
  (`grep -ril 'cairo0\|cairo 0\|cairo zero' ccc` returns nothing.) Our north-star metric
  is therefore unmeasured by the prior art. See §6.1.

## 2. How they worked (method worth copying)

These are process findings, not optimisations, but they shape what we adopt.

1. **Pre-registered hypothesis per round**, written before measurement, with the
   expected failure modes (`TASK.md`, "Round record"; every `rounds/*/README.md`
   opens with "Before measurement").
2. **A/A control, then two A/B/B/A runs; deterministic counters must be bit-stable**
   within an arm (`REVIEW.md` §Compare). Wall time uses a max(3%, A/A spread) screen.
3. **Differential generators with an independent integer oracle.** For example
   `rounds/equations` 196,608 generated programs; `rounds/spectrum` 262,144 checks;
   `rounds/callgraphs` 131,072. Each evaluates source order with Python integers and
   requires the *exact first panic payload*. "First observable failure" is their
   central semantic observable (`rounds/crestcheck/README.md`).
4. **Translation validation of emitted words**, independent of the compiler: decode the
   actual CASM words and hints and check them against a model
   (`rounds/translation`, `rounds/division`, `rounds/releaseproof`,
   `rounds/assemblycheck`, `rounds/userreplay`).
5. **Capability gating**: every introduced libfunc is checked against a versioned
   allowed-libfunc snapshot, with rollback (`rounds/capabilities/README.md`; fork
   `crates/cairo-lang-lowering/src/optimizations/proof/cost.rs`, struct
   `OptimizationTarget`).
6. **Class size limits** as a selection constraint, with a size-conscious mode
   (`rounds/targets/README.md`, commit `e22a1bb74`).
7. **Keep negative results.** Rejections are documented (`rounds/bindings`,
   `rounds/lastedge`, the delayed-failure pilot in `rounds/reductions`, the
   unrestricted Serde reader in `rounds/serde`, unrestricted iterator batching in
   `rounds/batching`).

### 2.1 What their Lean work actually covers

Their Lean is real but narrow, and they say so ("The proofs cover specific rules and
emitted programs. The full compiler remains a research fork",
`rounds/adoption/CHECKPOINT.md`). Three shapes recur:

| Shape | Example | General or specific |
|---|---|---|
| Arithmetic lemma over `Nat`/`Int` models of a rewrite's side condition | `rounds/fusion/Fusion.lean` (`delay_add`, `delay_sub`: monotone prefixes); `rounds/flow/Divisor.lean`; `rounds/flow/Split.lean` (`unique`, `split128`); `rounds/regions/Region.lean`; `rounds/sumproof` (`n < 2^64` and `first + n·(2^b−1) < 2^acc` suffice) | **General** over the arithmetic, but not connected to the compiler pass, the Sierra semantics or the CASM semantics |
| Check of one emitted template or image | `assurance/Division.lean` + `gap.casm`/`shifted.casm`; `rounds/stakeproof`, `rounds/settleproof`, `rounds/fullquotient`, `rounds/vaultproof`, `rounds/ratiocheck` (110 division windows) | **Specific programs**; instruction-to-model mapping is "manually reviewed" (`REVIEW.md` §Assurance) |
| Executable Lean checker run over the planner's actual outputs | `rounds/correlationcheck` (7,527 proposals accepted, 30,111 mutants rejected); `rounds/schedulecheck` (35,284 schedules); `rounds/tailproof/Checker.lean` | **Per-output** checking: this is translation validation, the same idea as our certificates, but run offline on captured images and with a trusted adapter (`correlationcheck`: "The adapter and the identity and type mapping remain trusted") |

Nothing in their work proves a compiler pass correct for all inputs, and nothing
checks gas/AP-change/hint soundness of the whole emitted program. CPU semantics,
general lowering and gas accounting "remain separate proof obligations" (`REVIEW.md`).

## 3. Catalogue of techniques

Legend for the **Map** column (hairy-cairo design):

- **(a)** general certified rewrite rule in `hs/hc-opt/rules/` (07 §7.2), each with a
  Lean justification module;
- **(b)** analysis (range/relational/order facts, interprocedural facts) whose
  results are certificate obligations (07 §7.3, INV-LIR-5);
- **(c)** libfunc superoptimisation or variant target in `libfuncs/<id>/` (07 §7.4–7.5);
- **(d)** not applicable (compiler-host performance, editor, or corelib source work).

**Stage** uses upstream crate names: L = `cairo-lang-lowering`, SG =
`cairo-lang-sierra-generator`, S2C = `cairo-lang-sierra-to-casm`, CL = corelib,
FS = `cairo-lang-filesystem`. Our levels: O-LIR (affects declared Sierra) and
O-SIERRA-CASM (does not change Sierra; on-chain effect NEEDS-VERIFICATION, see 01-compat).

**Proof** column: G = general arithmetic lemma in Lean; I = check of specific emitted
images/templates (Lean or Python decoder); P = executable checker over planner
outputs; T = tests and differential only.

### 3.1 Integer ranges and value representation

The largest single family. Upstream emits a checked operation (overflow branch plus
range check) per source operator. These rounds prove the check redundant from type
or flow evidence and emit `bounded_int_*` / `upcast` instead.

| # | Technique | What it does | Stage | Their measured effect (cited) | Proof | Limitations / counterexamples | Map |
|---|---|---|---|---|---|---|---|
| R1 | Bounded success paths (`proof`) | Narrow SSA witnesses and literals let checked u-add/sub/mul become `bounded_int_*`; keep the success arm's type | L, `b8927d6d0`, `de542b264` | "Widen, add, subtract and narrow" 76 → 38 steps; pack six byte pairs 154 → 82 (`rounds/proof/README.md`) | G (`rounds/proof/*.lean`) | "A variable with a narrow test value and a wide legal type is not evidence" | (b)+(a) |
| R2 | Join representation (`global`) | Least unsigned interval over all incoming typed edges at a join | L, `3032f7e9b` | 40 branch additions 1,143 → 743 steps, RC 80 → 0 (`rounds/global/README.md`) | G | Back edges and unknown edges never justify; transport only on demand | (b) |
| R3 | Ranges across calls (`calls`) | Private callee variant accepting the narrow source type; reconstruct by total upcast | L, `0d0d25359` | Generated loop 256 iters 6,449 → 4,913 steps, RC 1,026 → 514 (`rounds/calls/README.md`) | G | Class size grew 716 → 794 CASM words on a mixed class, which led to `targets` | (b) interprocedural |
| R4 | Ranges through aggregates (`aggregate`) | Narrow typed SSA through structs, tuples, fixed arrays and felts across calls | L, `9956de4c0` | Nested struct of widened u64: 5,748 → 3,188 steps, RC 768 → 0 (`rounds/aggregate/README.md`) | G | Guard against exponential product-graph expansion | (b) |
| R5 | Demand-driven returns (`returns`, `signedreturn`) | Helper returns a bounded type on every exit when a caller uses the bound | L, `2ffdb73cc`, `0c9651fc5` | 256-row signed accrual 22,723 → 9,252 steps (`rounds/signedreturn/README.md`) | G + I (`rounds/returns/*.lean`, `signedreturncheck`) | Recursive cycles, panic wrappers, coupons excluded | (b) |
| R6 | Signed ranges through parameters (`signedparams`) | Same as R3 for signed | L, `5de351274` | 256-row exposure 177,307 → 18,465 steps, RC 37,888 → 1,792 (`rounds/signedparams/README.md`) | I | "Cannot be applied to already inlined code"; 66 cases +1 hole | (b) |
| R7 | Both sides of a comparison (`partition`) | Use `bounded_int_constrain` to expose both halves of a guard at one RC | L, `e6c426dc5` | 64 two-way shifts: gas 207,660 → 107,180, holes 652 → 1 (`rounds/partition/README.md`) | G | Requires exact, disjoint, exhaustive intervals | (b)+(a) |
| R8 | Loop test as witness (`induction`) | A constant unsigned loop test bounds the current iteration's counter | L, `bc16facae` | 1,000 guarded MACs 25,040 → 17,040 steps (`rounds/induction/README.md`) | G | Back edge/other arm never inherit the witness | (b) |
| R9 | Bounded expressions inside felt arithmetic (`lift`) | Keep typed evidence through felt252 expressions; total upcast or cheaper directional check at conversion | L, `4243fdf4e` | BLAKE2s-specific gains; see `rounds/lift/README.md` | G | Exact core function identities required | (b)+(a) |
| R10 | Join casts (`flow`) | Eliminate a checked cast at a join if every edge carries a lossless widening | L, `66dba08a`, `b791699` | See `rounds/flow/RESULTS.md` | G (`rounds/flow/Flow.lean` `join_cast`) | Mixed or unproved edges rejected | (b) |
| R11 | Reuse a typed witness at conversion (`castpaths`) | A prior successful cast of the same felt is a witness for later casts | L, `3dd0ecd12` | See `rounds/castpaths/README.md` | G+I | "Never treat a negative field representative as a small unsigned input" | (b) |
| R12 | Cast chains (`castchain`) | A strictly nested chain of casts with one shared payload-free failure becomes one check | L, `887a6b9a7`, `659f6c5` | 513 invoice lines 22,118 → 20,579 steps (`rounds/castchain/README.md`) | G + Z3 | Signed field conversions unchanged | (a) |
| R13 | Interleaved casts in records (`castregion`) | Move the strongest predicate across independent pure fields with identical failure | L, `e7cdd95e7` | 513 invoice lines 28,272 → 25,194 steps (`rounds/castregion/README.md`) | G + Z3 | At most 16 edges; produced the meterpolicy counterexample (§4.1) | (a)+(b) |
| R14 | Signed widened add/sub (`signed`) | Widened small signed ops whose interval fits emit plain field arithmetic | L, `50cf47d0d` | 96 sets 4,643 → 3,202 steps, RC 863 → 287 (`rounds/signed/README.md`); 38 functions lose the RangeCheck implicit entirely (`rounds/signedcheck/README.md`) | I | Escaping bounded values keep their encoding | (b)+(a) |
| R15 | Signed joins (`signedjoins`) | Least signed interval across predecessors | L, `96339fde8` | 96 rows 3,881 → 3,496 steps (`rounds/signedjoins/README.md`) | I | Incomplete edges, back edges rejected | (b) |
| R16 | Signed products (`signedmul`, `wideproduct`, `signedtail`) | Exact product interval from typed operands; skip narrowing check; i128 magnitude machinery removed when operands fit | L, `1acfaf9f2`, `2c20b00c8`, `9312ac6` | 256 weighted rows 18,986 → 9,506 steps, RC 4,353 → 767 (`rounds/signedmul/README.md`); series_256 20,273 → 7,205 steps, holes 3,032 → 1 (`rounds/signedtail/README.md`) | I (`wideproductcheck`) | Signed tail: holes up to 11 → 45 in a narrow wrapper | (b)+(c) |
| R17 | Endpoint exclusion (`endpoint`) | If the exact result can exceed the destination by one point, use `bounded_int_trim_*` instead of a full check | L, `263a769`, `44d78803a` | 256 two-product results: RC 770 → 514, holes 745 → 49 (`rounds/endpoint/README.md`); hand Sierra 41 → 14 words (`rounds/endpointcheck/README.md`) | I | At least two exceptional values keep the check | (a)+(c) |
| R18 | Affine selection (`affine`) | Synthesize one typed op from a chain of bounded literal ops; compile both closed functions and keep the cheaper | L + compiler host, `1af0652ce` | translate: 3,352 → 2,584 steps, 13 → 7 CASM words (`rounds/affine/README.md`) | G | Only pure canonical bounded ops | (a) with measured extraction |
| R19 | Capability-aware planning (`capabilities`) | Plan against the target's allowed-libfunc snapshot; fall back to checked path | L, `72046497` | Accepted 11 previously rejected cases (`rounds/capabilities/README.md`) | T | Never substitute a hash algorithm | (b) infrastructure |
| R20 | Size-limited representation (`targets`) | Choose with/without call-range specialization under Sierra and CASM size limits | starknet, `e22a1bb74` | Recovered the 716 → 794-word growth (`rounds/targets/README.md`) | T | Two-candidate choice only | (b) extraction constraint |

### 3.2 Checked-arithmetic regions (collective overflow checks)

Many checked operations collapse to one check on the region root because every
prefix provably lies between the opening value and the final value.

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| A1 | Monotone fusion (`fusion`) | Consecutive unsigned sums or left-associated differences with identical failure continuations: one directional downcast of the bounded total | L, `2019de769` | 32 sixteen-input sums 2,822 → 1,478 steps, RC 480 → 32 (`rounds/fusion/README.md`) | G (`Fusion.lean` `delay_add`/`delay_sub`, `Guards.lean`) + I (`Emit.lean`) | Interval ≤ 2^128; identical continuations; no mixed/reversed | (a) |
| A2 | Closed addition DAGs (`regions`) | A nonnegative addition DAG's root dominates every node numerically; one check at the root | L, `19b5e46f3` | 24 balanced 8-leaf u32 sums: RC 96 → 24 (`rounds/regions/README.md`) | G (`rounds/regions/Region.lean`) | Empty unpacking example 39 → 40 steps; early overflow 34 → 37 steps | (a) |
| A3 | u128 regions with typed subtotals and exact field sums | Sum in felt252, split once | L, `c7a4fe6`, `31eece5` | `rounds/regions/wide`, `rounds/regions/u256` | G | — | (a) |
| A4 | Full-width debit spines (`balanceplan`) | Left spine of checked subtractions with nonnegative costs: one split at the end | L, `3b74209`, `97b23ccf0` | `rounds/balanceplan/README.md` | G + I (`balanceproof`: 70 functions, 3,075 words, 153 hints, `rounds/releaseproof`) | Not for right-associated subtraction or mixed-sign DAGs | (a) |
| A5 | Multiplicity recovery (`balanceform`) | Group repeated immutable operands into coefficients (8 doublings of a+b → 256a+256b) | L, `92597a0` | `rounds/balanceform/README.md` | G + I | Variable identity, not value equality | (a) |
| A6 | Mixed credits and debits (`crest`) | Partition ≤32 checked updates; keep only checks that can be the first failure | L, `f9ec89c`, `e1f000cd8` | i16 repeated debit: 52 → 19 steps, words 315 → 60 (`rounds/crestcheck/README.md`) | P (`schedulecheck`: Lean acceptance over 35,284 schedules) | First-update rejection got slower: 22 → 27 steps | (a)+(b) |
| A7 | Signed envelopes (`envelope`) | Every prefix lies between opening and final value even if not monotone | L, `1427c28`, `b12253478` | 1,066 cases, 584 fewer steps, no increase (`rounds/envelope/README.md`) | I | "Reaching a safe final value does not imply every prefix was safe" | (a) |
| A8 | Signed drift (`drift`) | One unrestricted opening balance plus nonnegative typed terms | L, `a61fd84`, `88ba4bae3` | 32-term i128 row 179 → 86 steps, 32 → 1 checks; 52 images 16,097 → 3,695 words (`rounds/drift`, `rounds/driftcheck`) | I | Distinct inlined panic blocks with equal payloads initially blocked it | (a) |
| A9 | Correlated movements (`correlated`) | Exact lower bounds of linear forms with one coefficient per SSA operand (reservation then reversal) | L, `b821b65`, `f23f9cc70` | 256 ledger entries 17,450 → 15,914 steps (`rounds/correlated/README.md`) | P (`correlationcheck`, `correlatedcasm/Cuts.lean`) | Unrelated value of the same type must not count | (a)+(b) |
| A10 | Repriced subtotals (`rebalance`) | Fold literal contributions and cancel repeated operands inside a certified segment | L, `a34e53e08` | `rounds/rebalance/README.md` | I | 91 early failures had grown before this round | (a) |
| A11 | Loop-carried charge chains (`charges`) | Bound ordered updates of one loop total by an independent counter | L, `eeba858` | Net and volume 256 records 11,172 → 6,591 steps; **one record 66 → 75** (`rounds/charges/README.md`) | I | Short-trip regression | (a)+(b) |
| A12 | Recurrence normalization (`weights`) | Replace repeated identical SSA updates by a weighted update after the prefix proof | L, `61979a5` | 256 rows 9,270 → 6,720 steps (`rounds/weights/README.md`) | I | Coefficient never used to establish no-overflow | (a) |
| A13 | Short debits (`shorter`, `converted`, `differencecheck`) | One-limb subtotal: scalar borrow instead of a u256 proof | L, `aac41d3`, `b1b9f62` | 408 of 420 gas values fell; **early failure 62 → 97 steps** (`rounds/shorter/README.md`) | I | Failure paths regress | (a) with cost-aware extraction |
| A14 | Transfers by conservation (`regions/transfers`) | Remove a redundant per-item credit check using conservation | L, `6232fe5`, `6af3951` | `rounds/regions/transfers` | G | — | (a)+(b) |

### 3.3 Linear relations, order facts and branch cleanup

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| E1 | Exact linear identities (`relations`) | Each successful checked add/sub is a sparse linear equation; reuse an available equal SSA value | L, `14110cb39` | 16 u128 cancellations 434 → 386 steps; **holes 145 → 161** (`rounds/relations/README.md`) | G | ≤32 terms, i64 coefficients | (b) relational domain |
| E2 | Cancellation (`relation`, `linearmul`) | Cancel opposite occurrences; a lone positive same-type term is a certificate; products as opaque atoms | L, `3bbc7bd24`, `a060ec9` | i32 return a−b and (a−b)+b: 118 → 65 words (`rounds/relationcheck/README.md`) | I | No distributivity through checked ops | (b)+(a) |
| E3 | Two-term residuals (`residual`) | Synthesize the result from two narrower existing values whose sum/difference equals it | L, `4a88e4c` | 44 callers 7,805 → 5,530 words (`rounds/residualcheck/README.md`) | I | Original first failures stay | (a) |
| E4 | Branch sums (`branchsum`, `reconcile`) | Translate demanded expressions across parallel block arguments; admit witnesses all edges agree on | L, `1c764ed` | 65,536 generated cases (`rounds/reconcile`) | T | Acyclic SSA only | (b) |
| E5 | Transitive order (`order`, `uporder`) | Prior comparisons and successful ops decide later guards | L, `8de6505`, `16cd0d6e5` | 1,112 cases: 258 fewer steps (`rounds/order/README.md`) | I (`ordercheck`) | Weak order never excludes equality | (b) |
| E6 | Order across joins (`orderjoins`, `ordermeet`) | Weakest justified fact over every incoming edge; combine dominating and edge evidence | L, `58a18fe`, `fb5515c` | 256 invoices 12,586 → 10,282 steps (`rounds/orderjoins/README.md`) | I (`joinordercheck`, `ordermeetcheck`) | Budgeted search | (b) |
| E7 | Translated comparisons (`translated`) | Adding a common base preserves order when both sums exist | L, `561d029` | 2,867 cases, 703 fewer steps; 75 reverse-add cases +1 step (`rounds/translated/README.md`) | I (Lean symbolic paths in `translatedcheck`) | Holes up to +3 on 170 cases | (b)+(a) |
| E8 | Coincident continuations (`coincident`) | Remove a pure decision whose arms are identical | L, `bbb7425` | 970 → 940 symbolic paths (`rounds/coincident/README.md`) | I | Same live variables on every entering edge | (a) |
| E9 | Constant-branch closure (`guardtails`, `deadunit`, `coincidentbool`) | Close single-use enum constructor/match pairs exposed by late passes; drop unused unit payload | L, `9856a12`, `23f02b7` | Reverse subtraction group 55,627 → 53,434 steps (`rounds/guardtails/README.md`) | I | Phase-ordering artefact: an earlier pass left dead structure | (a) |
| E10 | Indexed read as bounds test (`indexing`) | `i < s.len()` then `s.at(i)` → just the checked read | L, `674e76b40` | "One less range check per in-bounds access" (`rounds/indexing/README.md`) | T | Same snapshot and SSA index, no intervening work | (a) |

### 3.4 Products, division, bitwise

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| D1 | Constant-divisor bounded division | Divide by an eligible positive constant with `bounded_int_div_rem`; exact quotient/remainder types witness later ops | L, `80fb71b`, `7b326b5`, `9b9d9d6` | SHA-256 validation 3,125,359 → 2,387,060 steps, holes 207,924 → 22,300 (`rounds/flow/RESULTS.md`); division chain 9,240 → 8,728 steps (`receipts/README.md`) | G + I (`assurance/Division.lean`, `rounds/division`: 341 sites checked) | Template mapping manually reviewed | (c)+(a) |
| D2 | Single-word products (`radix`) | Drop the wide-mul hint and 9-RC verifier when the product fits one word | L, `c0aa387ee` | SHA-256 cumulative from campaign base f8bc09b8f: 3,125,359 → 1,550,091 steps (`rounds/radix/README.md`) | G + I | Exclusive verifier use required | (c)+(a) |
| D3 | Division-verification elision (`elision`) | u256 with zero high limb and one-word divisor → single-word divmod | L, `4126d9119` | 96 prices 8,280 → 3,009 steps; splits by 2^128 583 → 83 (`rounds/elision/README.md`) | G | — | (a)+(c) |
| D4 | Share multi-result ops (`outputs`, `translation`) | Reuse one divmod for `/` and `%`, one bitwise for `&`,`^`,`|` | L (CSE), `fbf9cda82` | 53 → 24 invocations, 489 → 317 words; Bitwise 15 → 5 cells (`rounds/translation/README.md`) | I | No sharing of linear guarantee tokens | (a) |
| D5 | Nonzero reuse (`nonzero`) | After a zero guard merges, `(x/d, x%d)` uses one division | L, `676c2ab` | 96-price split 4,257 → 3,307 steps; **+96 holes** in a 32-call batch (`rounds/nonzero/README.md`) | G | CSE ran before NonZero equality was known (phase ordering) | (a) |
| D6 | Division chains (`chains`) | Share range constraints between chained constant divisions (bound product ≤ 2^122) | **S2C**, `be2120f8b`, opt-in | SHA-256 RC 193,483 → 179,902 (−7.02%), steps −0.88% (`rounds/chains/README.md`) | G + I (`Backend.lean`; 646 corrupted templates rejected) | "Each removed instruction and range check remains charged in Sierra"; gas unchanged; class hashes change | (c) O-SIERRA-CASM |
| D7 | Division forests (`forest`) | Backward demand across interleaved division trees | **S2C**, `8a3d3542e`, opt-in | SHA-256 RC 179,695 → 170,646 (`rounds/forest/README.md`) | G | Opt-in backend only | (c) |
| D8 | Long division by constants (`longdivision`) | u256 / small d as two bounded divisions | L, incomplete (`perf/longdivision`, 5c22f4848) | Not measured; 3 test failures (`rounds/adoption/CHECKPOINT.md`) | G (model only) | Incomplete | (c)+(a) |
| D9 | Ratios and full quotients (`regions/linerates`, `ratiocheck`, `fullquotient`, `regions/weighted`, `runtime128`) | floor((x·y+bias)/D) planned as bounded digits; full-width product quotients | L, `9298461`, `81e018f`, `3f17f85` | runtime128 guard 65 → 48 words, RC 8 → 4 (`rounds/runtime128/README.md`) | I (110 division windows, 6,053 mutants rejected, `rounds/ratiocheck`) | Per-image proofs | (c)+(a) |
| D10 | Mixed-radix full multiplication (`regions/mixedmul`, `vaultproof`) | Column arithmetic for u256 products | L, `dd20f46`, `87ce10b` | `rounds/regions/mixedmul` | G (vault proof WIP) | Separate baseline; savings not additive | (c) |
| D11 | Packed byte lanes (`lanes`) | Pack two <2^64 byte reversals into one u128 reversal plus one bounded division | L, `036fcc751` | SHA-256 cumulative 3,125,359 → 2,073,521 steps (`rounds/lanes/README.md`) | G + I | Same-block independent inputs | (c)+(a) |
| D12 | Fixed Pedersen folding and storage key reuse (`flow`) | Evaluate core Pedersen on constant operands at compile time; reuse derived storage keys on dominating paths; defer fixed storage hashes | L, `1d85b33`, `f980c45`, `6267947` | Payment test Pedersen 260 → 132; renamed storage paths 257 → 125 steps (`rounds/flow/RESULTS.md`) | G (`rounds/flow/Keys.lean`) | Specific to resolved core Pedersen | (a) constant folding of builtins |

### 3.5 Spans, arrays, decoding, dictionaries

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| S1 | Contiguous reads (`windows`) | `span.at(0..k)` → one `array_snapshot_multi_pop_front` | L, `5249aa0`, `f714c1666` | 256 records 37,989 → 25,957 steps; **`.at()` form holes 259 → 2,051** (`rounds/windows/README.md`) | I (`rounds/windows/*.lean`) | 3–16 reads; same miss continuation | (a)+(c) |
| S2 | Sparse projections (`projections`) | Multi-pop to the max index, bind only requested cells | L, `731127b` | Quote totals 34,149 → 26,213 steps (`rounds/projections/README.md`) | I | Selected routes holes 1,283 → 2,051 | (a) |
| S3 | Unit clip (`unitclip`) | `s.slice(1, len−1)` → one checked pop | L, `efb0877` | `rounds/unitclip/README.md` | I | u32 length not assumed | (a) |
| S4 | Read plus tail (`readtail`) | Multi-pop also yields the residual view | L, `1cddf3f` | `rounds/readtail/README.md` | I | — | (a) |
| S5 | Repeated nonempty check (`checkpop`) | Make the useful pop perform the emptiness test | L, `1c7677d` | Scan 1,024 events 41,051 → 39,003 steps; CASM 1,342 → 1,237 words (`rounds/checkpop/README.md`) | T | — | (a) |
| S6 | Dynamic split elision (`dynamic`) | A successful prefix slice proves the remainder slice | L, `8b9d0c7`, `acbb863` | `rounds/dynamic/README.md` | I | Both failures preserved | (a)+(b) |
| S7 | Subspans and serializer cursors (`spanproof`) | Typed facts survive local subspans and nested deserialization | L, `a5d1317` | 256 records 41,848 → 24,440 steps, holes 1,282 → 2 (`rounds/spanproof/README.md`) | I | — | (b) array-fact arena |
| S8 | Scalar forwarding through temporary arrays (`arrayproof`) | Local fixed data assembled into a collection yields typed values directly | L, `0696a5f`, `9c2251d53` | 256 six-word positions 47,477 → 26,997 steps, holes 1,282 → 2 (`rounds/arrayproof/README.md`) | I | Escaping collections excluded | (a)+(b) |
| S9 | Immutable decode guards (`decoding`) | Share immutable cursor reads across decode continuations | L, `dd1a93f` | 96 three-field records 5,976 → 3,819 steps (`rounds/decoding/README.md`) | T | Empty records 39 → 40 | (a) |
| S10 | Consumer-side decoder results (`serde`, `schemaread`) | Forward typed continuations instead of building/matching Option | L, `a5004b4` | 96-record decode 7,805 → 7,109 steps, holes 1,198 → 142 (`rounds/serde/README.md`) | T | **Unrestricted generalization broke `test_validate_gas_cost`** (gas equality) | (a) |
| S11 | Enum continuations (`diamonds`) | Carry state across a reconstructed Option/Result join | L, `d83ac0f5c` | Jezero SHA-256 1,520,685 → 1,495,582 steps (`rounds/diamonds/README.md`) | T | 2–16 variants, no cloning | (a) |
| S12 | Known-variant loop tails (`bytestream`) | On the edge where the variant is known, enter a duplicate tail | L, `560b62724`, `c708f37` | Two queues of 96 items 8,044 → 6,984 steps (`rounds/bytestream/README.md`) | T | Adds static words; can change gas | (a) with size budget |
| S13 | Identity copies (`identity`) | Remove a span→array copy observed only immutably | L, `3f1153add`, default-off metered opt-in | 128 queries on 1,024 u256 2,342,516 → 93,530 steps (`rounds/identity/README.md`) | I | Changes loop metering → opt-in | (a) |
| S14 | Range cursors (`rangecursor`, `rangefor`, `strides`) | Zero-based range index equals back-edge count; advance a span cursor instead of indexed reads | L, `cda1ec4`, `954aa41` | 256 paired reads 11,593 → 9,537 steps; one record 83 → 92 (`rounds/rangecursor`, `rounds/rangefor`) | T | Short-trip regressions; strides incomplete | (b)+(a) |
| S15 | Materialize repeated constants once (`lengths`) | One stack cell for identical deferred constants in a straight-line region | **SG**, `ff49ec253` | Classes 35,884 → 35,858 CASM words (`rounds/lengths/README.md`) | T | 64-statement lookahead | (c) store placement |
| S16 | Keep nonempty array arguments (`rematerialize`) | Do not rebuild an identical constant array at each recursive call | L, `56f4b46` | 256-item array spent 97,792 steps in appends before (`rounds/rematerialize/README.md`) | T | — | (a) |
| S17 | Dictionary entry forwarding (`entries`) | Write then get of the same key → reuse entry; save a squash constraint | L, **off by default** | 1,024 checked credits 71,323 → 60,059 steps (`rounds/entries/README.md`) | T | Changes gas and refund observations | (a) gated |
| S18 | Batch span equality (`equal`) | Compare scalar spans 8 at a time | CL config `scalar_span_eq: "batch8"`, opt-in | `rounds/equal/README.md` | T | Short regressions; changes metering | (d) corelib; (c) if libfunc-level |
| S19 | Byte chunk streaming (`bytechunks`) | Corelib-only aligned packed-word iteration | CL, `bd1ebd0`, `af2058f` | 59 examples largely driven by four byte cases (`rounds/breadth/README.md`) | T | Corelib change | (d) for us; note for corpus |

### 3.6 Loops and metering

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| M1 | Stack loops (`tail`) | Peel first iteration; later back edges jump to the metered header reusing the stack frame instead of a recursive call | **SG**, `5c58057`, opt-in (`set_stack_loop_budget`, default 0) | 2,048-item traversal 40,982 → 38,933 steps (`rounds/tail/README.md`) | P (`rounds/tailproof/Checker.lean`, 5 images) | CASM 160 → 228 words per loop (`rounds/tailproof/README.md`); excludes programs that read remaining gas | (c)+(a) loop as first-class CASM |
| M2 | Grouped metering (`batching`) | Clone 2 or 4 iterations before gas insertion; one withdrawal per group | L, `bfc6fd5`, opt-in | 2,048 entries 40,982 → 27,164 steps (Quad) (`rounds/batching/README.md`) | P (`groupcheck`) | "A partial group still requires the full initial debit"; single Quad step needs 4,750 gas vs 1,840; eligibility bug with unrelated Span argument | (b)+(a) **with a gas proof** (§6.4) |
| M3 | Whole chunks in reductions (`blocks`) | 8 or 16 words per multi-pop with one check | SG, `07fe781`, opt-in | 96 entries 1,405 → 681 steps; **length 8: 173 → 186** (`rounds/blocks/README.md`) | I + P (`chunkcheck`) | "One more element can make the same gas budget sufficient" (`rounds/chunkcheck/README.md`) | (c)+(a) |
| M4 | Delayed overflow in span sums (`reductions`, `sumproof`) | Accumulate in one felt, check width once, with a headroom precheck | SG, `e351397` | First withdrawal 1,640 → 3,890 gas; CASM 181 → 329 words (`rounds/sumproof/README.md`) | G (headroom theorem) + I (106 words matched) | Delayed-failure pilot rejected: overflow on item 2 of 32 cost 516 steps instead of 132 (`rounds/reductions/README.md`) | (a)+(b) |
| M5 | Loop-invariant hoisting | Hoist total scalar work out of generated loops; carry invariants from caller | L, `9afa3c1` | `rounds/flow/README.md` | G | — | (a) |
| M6 | Sibling loops (`loopfamily`) | Independent entry analysis per loop in one function | L, `ae3d2d1` | `rounds/loopfamily/README.md`, `rounds/familycheck` | T | — | (b) |
| M7 | Conditional reductions (`conditional`) | Shared entry guard and field subtotal across two back edges | L | `rounds/conditional/README.md` | I | Headroom required | (a)+(b) |
| M8 | Late inlining (`lateinline`, `latecheck`) | Reconsider small helpers after argument specialization | L, `c3f906e` | 256 settlements 17,194 → 14,378 steps (`rounds/lateinline/README.md`) | T | Phase-ordering artefact | (b) cost-driven inlining |

### 3.7 CSE and dead arithmetic

| # | Technique | What it does | Stage | Effect (cited) | Proof | Limitations | Map |
|---|---|---|---|---|---|---|---|
| C1 | Deterministic scalar CSE | Reuse total deterministic scalar calls | L, `f8bc09b8f` | Baseline of the campaign (`rounds/flow`) | G (`Flow.lean` `join_reuse`) | — | (a) |
| C2 | Dead exact arithmetic (`deadmath`, `exactcheck`) | Erase exact bounded ops with no live output; reuse equal concrete calls on identical ordered SSA | L, `a3f2655` | 11,086,199 → 10,944,144 decoded instructions over the sample (`rounds/exactcheck/README.md`) | I | Initially regressed: four repeated products 6 → 7 instructions | (a) |
| C3 | Cost-aware reuse (`reusecost`) | Share only once an earlier occurrence is demanded by a real consumer | L, `292b8e5`, `19619d04c` | Restores 7 → 6 and 8 → 6 (`rounds/reusecost/README.md`) | I | "Conservative and can leave opportunities" | (a) via extraction cost, not a heuristic |

### 3.8 Compiler-host and editor work (not code quality)

`incremental`, `bindings` (rejected), `bulkrefresh`, `editable`, `snapshots`,
`snapshotorder`, `recompile`, `dependencies`, `dominance` (dominator tree: 1,080,528
→ 16,326 ns construction, no end-to-end CLI gain), `forwarding` (256 fields peak RSS
1,883 → 1,289 MB), `persistent`, `lastedge` (rejected: mixed timings), `regions/resident`
(runner CASM reuse), `regions/siblings`, `regions/ownedblocks`. All **(d)** for code
quality. Two engineering lessons do carry over: use an immediate-dominator tree, not
per-block dominance sets (`rounds/dominance`), and use persistent structures for array
facts (`rounds/persistent`).

### 3.9 Totals by mapping

Counting the 86 rows in §3.1 to §3.7 by their **primary** (first-listed) mapping:
(a) 46, (b) 27, (c) 11, (d) 2. Command: the awk/grep pipeline over this file that
selects rows `^\| [RAEDSMC][0-9]+ ` between `### 3.1` and `### 3.8` and takes the
first `([abcd])` in the Map column. Most (a) rows also depend on a (b) fact, and 5
rows list (c) as a secondary mapping. Every
row in §3.8 is (d). The ratio says the prior art is mostly **range and relational
reasoning feeding pattern rewrites**. Very little touches the CASM backend, store
placement or memory layout. That is where Cairo 0's advantage lives (§6.1).

## 4. Known limitations and counterexamples (must become tests)

### 4.1 Gas observability breaks "cheaper is equivalent" (`rounds/meterpolicy`)

A dispatcher parses `[7, 8, 9]` and then tries `gas_reserve` of an amount under a
fixed 1,000,000 allowance. At a discriminating request (914,000 or 913,000), the old
compiler returns 0 and the new one returns 9. Both runs succeed and neither panics
(`rounds/meterpolicy/README.md`, arms M `887a6b9a7`, N `e7cdd95e7`, O `453215741`).
Their conclusion: any program that reads remaining gas, relies on a reserve
succeeding, or runs under a tight limit can change its result after an optimisation
that only lowers cost. `rounds/serde` hit the same effect in a real upstream test:
`test_validate_gas_cost` asserts gas equality.

Consequence for hairy-cairo: the semantic relation our certificates prove must say
explicitly what it covers about gas. Candidates for the ADR:

- *Gas-oblivious refinement*: equal values, effects and first failure, given enough gas.
  Only programs whose observable behaviour does not depend on gas qualify. This is
  what the prior art assumed.
- *Gas-monotone refinement*: the above, plus "the optimised program needs no more gas
  on any path". It still changes results under `get_available_gas`/`gas_reserve_*`, so
  observing libfuncs must be detected and handled by policy.
- *Gas-exact*: identical gas charging, so only O-SIERRA-CASM optimisations that keep the
  Sierra cost table unchanged are allowed (`chains`, `forest` work this way).

The certificate should record which relation was proved. The libfuncs
`get_available_gas`, `get_unspent_gas`, `gas_reserve_create`, `gas_reserve_utilize` and
`withdraw_gas_all` (all under `libfuncs/`) act as observability markers. How Starknet
charges and refunds gas for a declared class is **NEEDS-VERIFICATION**.

### 4.2 Gas cliffs from grouping (`rounds/batching`, `rounds/blocks`, `rounds/chunkcheck`, `rounds/sumproof`)

Grouped withdrawals charge up front. A partial group pays the full debit, and the
first withdrawal grew from 1,640 to 3,890 in `sumproof`. One more element can turn an
insufficient budget into a sufficient one (`chunkcheck`). This is a special case of §4.1.

### 4.3 Short and failure paths regress

Their typical trade is a cheaper steady state for a costlier entry or first failure:
`charges` one record 66 → 75 steps; `rangefor` one record 83 → 92; `shorter` early
failure 62 → 97; `crest` first-update rejection 22 → 27; `blocks` length 8 173 → 186;
two empty workloads in `stock`. hairy-cairo's extraction must price the whole path
distribution, or at least report the worst-path delta next to the steady-state delta
(10-benchmarks scoreboard).

### 4.4 Holes were never a target

Holes rise in `relations` (145 → 161), `nonzero` (+96), `windows` `.at()` (259 → 2,051),
`projections`, `signedtail` (11 → 45), `zenith` (up to +510), and on both staking
queries in `stock`. Holes cost memory in the prover. Our cost model (06) must price them.

### 4.5 Phase ordering keeps reappearing

`nonzero` (CSE ran before NonZero equality was known), `guardtails`/`deadunit` (late
passes leave dead structure), `lateinline` (inlining decided before facts were known),
`reusecost` (reuse made things worse until consumers were known). Their answer was
another pass each time. Ours is the e-graph with cost extraction (07 §7.2). These four
rounds are ready-made regression tests for it.

### 4.6 Size growth and class hashes

Specialization grows classes (`targets`, 716 → 794 words). Stack loops add 40% CASM per
loop (`tailproof`). Many rounds change class hashes (`chains`, `forest`, `fullquotient`).
The meaning of a class-hash change for deployed contracts is **NEEDS-VERIFICATION**.

### 4.7 Trusted recognisers

Each pass recognises corelib functions by identity (`windows`, `rangefor`, `radix`:
"exact core operations"). A corelib refactor silently disables a pass. Our rules should
match on libfunc semantics (Sierra generic ids and their Lean specs), not on corelib
function names.

## 5. Mapping onto hairy-cairo

### 5.1 One analysis instead of thirty recognisers

§3.1 to §3.3 hold about 40 rows that are instances of one abstract domain. Each SSA
value gets:

1. an integer interval, with signedness kept separate from felt residues (R1–R17);
2. sparse linear equalities over SSA atoms, with products as atoms (E1–E3, A5, A9);
3. a strict/weak order graph (E5–E7);
4. per-edge facts joined by the weakest justified fact over all incoming edges
   (R2, R15, E4, E6).

Facts have **witnesses**: the checked operation whose success edge proves them, or a
dominating guard. The LIR→Sierra certificate (M4) carries the witness per fact, and
`hc-check` re-derives each fact locally. Their Lean lemmas `join_cast`, `delay_add`,
`delay_sub`, `Region`, `Correlated.sharedCheck`, `Split.unique` and the sumproof headroom
lemma become **library lemmas** in `HairyCairoSpec`. We restate and reprove them in our
own Lean; we do not copy the source. The ones to reuse first: monotone prefixes, DAG
root domination, envelope, and correlated cuts.

Proposed home: `hs/hc-opt/src/HairyCairo/Opt/Facts/` for intervals, linear equalities,
order and joins, with matching Lean modules under `spec/HairyCairoSpec/Facts/`. This
is a proposal for the M3/M4 layout ADR, not a fixed decision.

### 5.2 Rewrite rules (a)

Each (a) row becomes a parametric rule plus a Lean justification proved **for all
instances** of its side condition, not per emitted image. Rule families:

- *check-to-bounded*: a checked op with a fact-proved fit becomes `bounded_int_*`
  (R1, R7, R14, R16, D3);
- *collective check*: a region with a monotone, envelope or correlated certificate gets
  one check (A1–A14). The side condition is checked by an executable Lean decision
  procedure over the region, generalising their `schedulecheck`/`correlationcheck`;
- *cast chain*: R12, R13;
- *multi-pop fusion*: S1–S5, S8;
- *continuation forwarding*: S9–S12, E8, E9;
- *multi-result sharing*: D4, D5, C1–C3;
- *loop*: M1, M4, M5, M7.

Only rules whose side conditions are decidable from local facts and witnesses go in.
Rules gated on gas (S13, S17, M2, M3) run only under a gas-relation policy declared in
the certificate (§4.1).

### 5.3 Libfunc and backend targets (c)

| Target | From | What to search |
|---|---|---|
| `bounded_int_div_rem`, `u128_safe_divmod`, `u256_safe_divmod` | D1, D3, D6–D9 | Shared range constraints across chains/forests as a *fused variant* (07 §7.5) with a general product-cap lemma |
| `u128_guarantee_mul` + `u128_mul_guarantee_verify` | D2, D10 | Fit-one-word variant; mixed-radix u256 bodies |
| `u128_byte_reverse` | D11 | Lane packing as a fused variant |
| `array_snapshot_multi_pop_front/back` | S1–S4, M3 | Lower-bound and superoptimise; k-wide groups |
| `bounded_int_trim_min/max`, `bounded_int_constrain` | R7, R17 | Bodies for each interval shape |
| `store_temp` / `const_as_immediate` placement | S15 | Global store placement (§6.2) |
| Function call/return glue, `withdraw_gas` | M1, M2 | Loop-native CASM (§6.3) |

## 6. What they did not attempt, which a certifying cost-driven compiler can

### 6.1 Measure against Cairo 0 at all

They have no Cairo 0 corpus and no Cairo 0 numbers. Our north star needs, per
workload, a hand-written Cairo 0 reference (same algorithm, same I/O) with VM steps,
holes, range checks and builtins measured by `cairo-run`. Cairo 0 is not installed
yet. This is a separate task (isolated venv under the scratchpad). Until it is done,
every "vs Cairo 0" figure is **UNMEASURED**. Workload candidates from their corpus:
SHA-256 and BLAKE2s account validation (`rounds/radix`), the division chain
(`workloads/division.cairo`), transfer batch, span sums, record decoding (`rounds/decoding`)
and Falcon-512 (`rounds/falcon`, OpenZeppelin cairo-pq-verifiers `bece5c07e`).

The structural sources of Cairo 0's advantage are hypotheses for us to measure, not
established facts. In Cairo 0 there is no Sierra layer, so no `branch_align`/`store_temp`
glue and no per-call gas withdrawal. Felt arithmetic is native and range checks are
written explicitly by the programmer. `tempvar`/`local` and ap/fp give manual layout.
Loops are `jmp` back edges. Every one of these maps to a hairy-cairo axis:
representation choice (§5.1), global layout (§6.2), loops (§6.3), gas (§6.4) and the
off-chain CASM path (§6.5).

### 6.2 Global ap/fp layout and store placement

Their only backend layout work is S15 (materialise a repeated constant once) and M1
(reuse a stack frame). Holes rose in many rounds (§4.4). A certifying backend can
choose, for the whole function, where each value lives (`[ap+k]` temp, `[fp+k]` local,
or deferred expression), where `store_temp` happens, and which branch alignment
padding is needed. It minimises steps plus holes by the measured cost table. The
certificate already has the glue obligations it needs (OBL-GLUE-REFS, 04). This is
register allocation over a stack machine with branch-merge constraints. Before writing
a solver, run the match-algorithmic-problems check: candidate formulations are ILP or
PBQP register allocation and SSA-based allocation with chordal interference.

### 6.3 Loops as first-class CASM

Sierra expresses loops as recursion. Upstream and the fork pay a call frame, a return
and a gas withdrawal per iteration unless `tail` is enabled (opt-in, +40% words).
A backend that compiles an LIR loop region to a CASM back edge, with a certified loop
invariant on the stack layout, gets Cairo 0's loop shape by default. The certificate
obligation is an inductive invariant at the header, the generalised form of their
`tailproof/Checker.lean` per-image check.

### 6.4 Gas batching with a proof

Their batching is opt-in, unproved for gas, and has cliffs (§4.2). A certifying compiler
can prove, per loop, a bound on trip count or on per-iteration cost and emit one
withdrawal for k iterations. The certificate states the gas relation (§4.1) and proves
the charged total is at least the actual cost on every path. For programs that observe
gas, the policy refuses or keeps exact charging. Whether Starknet's on-chain
Sierra→CASM compilation would accept or reproduce such CASM is **NEEDS-VERIFICATION**,
so this is likely O-LIR (changing declared Sierra) or off-chain only.

### 6.5 Proof-carrying CASM that bypasses Sierra (off-chain)

For Cairo executables, bootloader programs and stwo-cairo proving, nothing requires
Sierra. Compile LIR → CASM directly with a certificate that the CASM refines the LIR
semantics. This drops Sierra's per-libfunc glue and lets the backend use Cairo 0-style
code (no gas builtin, unless the program needs metering). It is the most direct route
to "better than Cairo 0" for non-contract code, because it combines the typed facts
Cairo 0 lacks with a layout Sierra cannot express. Starknet contracts must still go
through declared Sierra (**NEEDS-VERIFICATION**, 01-compat).

### 6.6 Whole-program representation choice by measured cost

Their representation choices are local (per op, per join, per call), with a local
cost model (`proof/cost.rs`: steps and range checks for the successful path) plus one
global switch (`targets`). A global choice can set `Repr` per value across functions
jointly, specialise ABIs, and trade code size against steps under class-size limits.
The formulation is ILP over value representations and call-site specialisations, with
`affine`'s "compile both and measure" as the oracle for small regions.

### 6.7 Phase-order-free optimisation

About a dozen of their rounds exist only to repair pass interactions (§4.5;
`integration`, `confluence`, `frontier`, `meridian`, `solstice`, `zenith`, `equinox`
are interaction gates). E-graph saturation with extraction by measured cost (07 §7.2)
removes this class of problem. Their generated differential suites are the right
regression corpus for it.

### 6.8 Superoptimised libfunc bodies and lower bounds

They changed two CASM bodies, both opt-in (division chains and forests). No
libfunc has a lower bound. 07 §7.4 and §7.6 (G5) cover this. Start with division,
multi-pop, u128 add/sub/mul and the bounded_int family.

### 6.9 Prover-cost model

They never measured proving time ("No performance number here measures end-to-end
proving time", `rounds/adoption/CHECKPOINT.md`). Steps, range checks and holes have
different stwo-cairo costs. Cost tables calibrated against the prover (06) would let us
choose a step-heavy, hole-free layout over a step-light, hole-heavy one when that is
cheaper. Whether it is cheaper is UNMEASURED.

### 6.10 Builtin selection

Apart from lane packing (D11), they never chose between builtins: range_check vs
range_check96, bitwise vs arithmetic splitting, the `add_mod`/`mul_mod` circuit
builtins vs field arithmetic, and Poseidon vs Pedersen ("Poseidon is out of scope",
`rounds/falcon/README.md`). These choices are open for a cost-driven backend wherever
semantics allow. Hash choice changes semantics and is never automatic.

### 6.11 Corelib as a compilation target

Some of their largest wins came from corelib source (`bytechunks`, ByteSpan
comparison: span equality 2,498 → 1,229 steps, `rounds/assembly/README.md`). A compiler
whose rules match libfunc semantics, not corelib names (§4.7), can reach these shapes
without corelib edits. This is UNMEASURED.

## 7. Recommended next steps on `eff/cairo0`

1. Install Cairo 0 (isolated venv) and build the Cairo 0 reference corpus for the
   §6.1 workloads, with measured steps, holes, RC and builtins. Prerequisite for
   any north-star claim.
2. Write the gas-relation ADR (§4.1), with `meterpolicy` and `serde`'s
   `test_validate_gas_cost` as mandatory tests.
3. Specify the fact domain (§5.1) in Lean. Port the four core lemmas (monotone
   prefix, DAG root, envelope, correlated cut) as our own proofs.
4. Add their adverse cases (§4.3–4.5) to `conformance/` as cost-regression tests.
5. Prototype global layout (§6.2) and loop-native CASM (§6.3) in `hs/hc-casm` against
   the Cairo 0 corpus, because these are the axes the prior art left untouched.

## 8. Citation index

- Cumulative results: `ccc/rounds/stock/README.md`
- Checkpoint and branch map: `ccc/rounds/adoption/CHECKPOINT.md`
- Method: `ccc/README.md`, `ccc/TASK.md`, `ccc/REVIEW.md`, `ccc/receipts/README.md`
- Application results: `ccc/rounds/flow/RESULTS.md`
- Gas counterexample: `ccc/rounds/meterpolicy/README.md`
- Lean (examples): `ccc/assurance/Division.lean`, `ccc/rounds/fusion/Fusion.lean`,
  `ccc/rounds/regions/Region.lean`, `ccc/rounds/flow/*.lean`,
  `ccc/rounds/tailproof/Checker.lean`, `ccc/rounds/correlatedcasm/Cuts.lean`,
  `ccc/rounds/chains/Backend.lean`
- Fork passes: `cairo/crates/cairo-lang-lowering/src/optimizations/const_folding/`
  (`arithmetic/`, `arrays/`, `windows.rs`, `cursor.rs`, `relations.rs`, `order.rs`,
  `cast_chains.rs`), `.../optimizations/proof/` (`cost.rs`, `schedule.rs`, `correlated.rs`,
  `signed.rs`), `.../optimizations/enum_continuation.rs`, `.../optimizations/unroll/`,
  `cairo/crates/cairo-lang-sierra-generator/src/stack_loop.rs`,
  `cairo/crates/cairo-lang-sierra-to-casm/src/division_chains.rs`
- Commit hashes are abbreviated as they appear in `git log --oneline` of the fork clone
  or as cited in the round README.

Review reminder: a human must review this note before anyone relies on it. The figures
in §1 and §3 come from the prior art's own READMEs and were not reproduced here.
