# hairy-cairo requirements: addendum for efficiency (Cairo 0 parity)

> **History.** This is a proposal of 17 December 2026. Its rows were never moved into [REQUIREMENTS.md](REQUIREMENTS.md), and the
> column Where is of that date.

Status: proposed, branch `eff/cairo0`, 2026-12-17. Adds area **EFF** (efficiency against the
Cairo 0 north star) to [REQUIREMENTS.md](REQUIREMENTS.md), with the same conventions: ids are never
reused, each requirement has a verification method from REQUIREMENTS.md and a milestone, and
once a requirement holds it holds at every later milestone. `—` in Where means nothing verifies
it yet; its check is part of that milestone's exit criteria. When REQUIREMENTS.md is next
revised on `main`, these rows move into it.

Sources: ADR [0009](docs/adr/0009-cairo0-parity-north-star.md) (north star and scoreboard), ADR
[0010](docs/adr/0010-proof-carrying-casm-off-chain.md) (proof-carrying CASM),
[07 addendum](docs/spec/07-optimiser.addendum.md), [cairo0-gap](docs/research/cairo0-gap.md).
Milestone M4-C is defined in ADR 0010 and 07 addendum §A.11.

## Efficiency

| Id | Requirement | Verification | Milestone | Where |
|----|-------------|--------------|-----------|-------|
| REQ-EFF-1 | Every scoreboard workload has a Cairo 0 reference that follows the rules of `bench/cairo0/README.md`, measured with python cairo-lang 0.14.0.1 in an isolated environment; the reference outputs equal the modern outputs, and the run aborts otherwise. | Bench, Review | M3 | partial: `bench/cairo0/run.py` (aborts on output mismatch); not yet in `rs/hc-bench` |
| REQ-EFF-2 | The scoreboard reports, per workload, arm and metric (steps, memory holes, range checks, each other builtin, bytecode length), the parity ratio against the Cairo 0 reference, the count of workloads at parity (ratio ≤ 1.00 on steps, holes, range checks and every builtin) and the geomean per metric. | Bench | M3 | — |
| REQ-EFF-3 | Scoreboard kernels take their inputs at run time through an opaque boundary; a test compiles each kernel with two different input sets and fails if the CASM differs in anything but the input cells. | Bench, Review | M3 | — (today's `bench/cairo0/modern/*.cairo` use constant inputs) |
| REQ-EFF-4 | Range facts used to remove or weaken a check (interval, linear, order, loop invariant) are carried in the certificate with a witness, and `hc-check` re-derives each one; a certificate with one fact strengthened is rejected. | Proof, Forgery | M4 | — |
| REQ-EFF-5 | Path C compiles loop regions to native back edges with a certified header invariant (OBL-PC-FRAME); on the baseline, `frame.loop_recursion` steps are 0 for every loop workload. | Check, Bench | M4-C | — |
| REQ-EFF-6 | Path C allocates ap/fp locations globally; memory holes are ≤ the Cairo 0 reference on every baseline workload. | Bench, Check | M4-C | — |
| REQ-EFF-7 | Every rewrite rule used in a certified build has a Lean justification proved for all instances of its side condition (not per emitted image) and matches on libfunc semantics or LIR structure, never on corelib function names. | Proof, Lint | M4 | — |
| REQ-EFF-8 | Gas batching (trip-count withdrawal, chunked withdrawal) is emitted only with a proof that charged gas ≥ actual cost on every path, under the gas relation recorded in the certificate; programs that call a gas-observing libfunc (`get_available_gas`, `get_unspent_gas`, `gas_reserve_create`, `gas_reserve_utilize`, `withdraw_gas_all`) are compiled gas-exact only; programs that forward gas through `call_contract_syscall`/`library_call_syscall` are gas-exact unless the user opts in, and every non-gas-exact certificate records the "no gas observer, sufficient gas" assumption (ADR 0009 §8, `ccc/rounds/meterpolicy`). | Proof, Forgery, Diff | M4 | — |
| REQ-EFF-9 | Every predicted saving in `docs/research/cairo0-gap.md` marked ESTIMATE is replaced by a measured figure from the scoreboard, or retracted, by the end of the milestone that implements its mechanism. | Bench, Review | M3 (M-LIMB), M4 (M-FACTS, M-PANIC), M4-C (M-LOOP, M-LAYOUT) | — |
| REQ-EFF-10 | Unrolling factors, clone specialisation and inlining are chosen by extraction against the cost table including bytecode length; the output records the chosen factor and the bytecode delta, and stays within `max_bytecode_size` (INV-CASM-5). | Check, Review | M5 | — |
| REQ-EFF-11 | The scoreboard reports worst-path and failure-path cost next to steady-state cost; the prior art's adverse cases (`prior-art.md` §4.1–4.5: `meterpolicy`, `chunkcheck`, `shorter`, `charges`, `nonzero`, `guardtails`, `lateinline`, `reusecost`) are rewritten as our own corpus programs (no copied code) and any regression on them is flagged. | Bench, Diff | M4 | — |
| REQ-EFF-12 | `hc-check lir-casm` rejects at least one forgery per OBL-PC obligation (REFINE, HINT, HONEST, MEM, FRAME, GAS, TERM), with the obligation id. | Forgery | M4-C | — |
| REQ-EFF-13 | Path C is refused for a Starknet contract class target, and every path C output records its path and target; a contract build never emits `hc-cert/lir-casm`. | Lint, Check | M4-C | — |
| REQ-EFF-14 | Off-chain parity: on the baseline workloads (opaque inputs), path C reaches ratio ≤ 1.00 on steps, holes, range checks and every builtin for every workload, certified. | Bench | M4-C | — |
| REQ-EFF-15 | Contract-arm range checks, excluding cells charged to `withdraw_gas` (reported separately), ≤ the Cairo 0 reference on u128_checked, div12289 and recurrence, certified, using only allowed libfuncs (`bounded_int_add/sub/mul/div_rem/constrain/trim_*` are in `cairo-lang-starknet-classes` 2.22.0 `allowed_libfuncs_lists/audited.json`; which list the network enforces is **NEEDS-VERIFICATION**). | Bench, Diff | M4 | — |
| REQ-EFF-16 | Below Cairo 0: off-chain geomean step ratio ≤ 0.75 on the baseline, with fib ≤ 0.35 and felt_loop ≤ 0.55 (ratios against the 7cbaa43 expert variants; to be re-based on the stronger references of `cairo0-gap.md` §3.2 before adoption), certified, including the remainder-loop case for trip counts not divisible by the unroll factor. | Bench | M5 | — |
| REQ-EFF-17 | Every target shape quoted as headroom (`docs/research/cairo0-gap/shapes/`) is reproduced by `docs/research/cairo0-gap/run.sh` and returns the workload's reference outputs; shapes are labelled as shapes and never reported as compiler results. | Bench, Review | M3 | `docs/research/cairo0-gap/run.sh` (`gap.py` asserts outputs) |
| REQ-EFF-18 | Every statement about Starknet protocol behaviour in the efficiency documents (who compiles on-chain CASM, gas rules for cycles, class-hash effects, executable and bootloader ABIs) stays marked NEEDS-VERIFICATION until checked against a primary source, and the check is recorded with its source. | Review | M3 | review (extends REQ-PROC-2) |

Review reminder: these requirements are proposals; a human reviews them before they are merged
into REQUIREMENTS.md.
