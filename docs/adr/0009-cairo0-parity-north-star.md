# 0009 North star: modern Cairo at or below Cairo 0 cost

- Status: Proposed
- Date: 2026-12-17

## Context

The project's purpose is a compiler under which idiomatic modern Cairo (latest syntax, typed
integers, `Option`/`Result`, arrays, dictionaries) costs no more than hand-written Cairo 0, while
keeping Sierra's safety contract and full Lean certification. Until now no one had measured the
distance. On branch `eff/cairo0` it is measured:

- Eleven workloads, each in modern Cairo and in Cairo 0, same algorithm, same outputs
  (`bench/cairo0/`, commit `7cbaa43`). Without gas metering, the geomean step ratio against the
  best Cairo 0 variant is 1.268 on upstream 2.19.6 and 1.139 on the starknet-innovation fork
  (`953a81ec1`). Tight loops are 2.2x to 3.2x with gas on.
- Per-class decomposition of the same programs (`docs/research/cairo0-gap.md`): loop frames,
  copies and alignment, and range checks on provably bounded values make up the gap; gas makes it
  worse when metering is on.
- Hand-scheduled target shapes run on the Cairo 0 VM reach 0.315x (fib) and 0.501x (felt_loop) of
  the baseline expert variants' steps (`docs/research/cairo0-gap/shapes/`), and 0.419x and 0.626x
  of the stronger non-unrolled Cairo 0 variants found in review (`cairo0-gap.md` §3.2). The
  shapes are themselves Cairo 0 programs, so they show headroom below the baseline variants, not
  something Cairo 0 cannot express.
- The prior art (starknet-innovation, `docs/research/prior-art.md`) compared against upstream,
  not against Cairo 0 (prior-art.md §6.1). It measured memory holes but did not optimise for them
  (holes rose in several rounds, prior-art.md §4.4).
- Every baseline workload has constant inputs. A compiler that constant-folds `main` would win
  every row without being better.

ADR 0004 already fixes that the optimiser minimises measured cost from versioned tables. This ADR
fixes what "better" means at the project level and how it is scored.

## Decision

1. **The north-star metric is the parity ratio**, per workload and per metric:
   `ratio(m) = cost_hc(m) / cost_cairo0(m)` for `m` in {`steps`, `memory_holes`,
   `range_check` instances, every other builtin's instances, `bytecode_len`}. Lower is better.
   **Parity on a workload means `ratio <= 1.00` for steps, holes, range checks and every builtin**,
   on the same inputs and outputs. `bytecode_len` is reported and never part of parity.
   When a calibrated cost table exists (06 §6.4), `est_stwo_cells` is added as a reported metric
   and, from M3 on, as a parity metric; until then it is printed `(uncalibrated)` and excluded.
2. **The Cairo 0 reference** for a workload is the cheapest, by steps, of its Cairo 0 variants
   that follow the rules in `bench/cairo0/README.md` ("Rules for the Cairo 0 side"): same
   algorithm, same success/failure behaviour on valid inputs, every check its types require
   unless provable from the program text (each elision stated in the file), no precomputed
   results, every hint output constrained. Measured with python cairo-lang pinned at 0.14.0.1 in
   an isolated environment, layout `starknet_with_keccak`, non-proof mode. A new variant may be
   added at any time; the reference only gets cheaper, and the scoreboard version changes.
3. **Opaque inputs.** Every scoreboard kernel takes its inputs at run time (arguments supplied by
   the runner, or read through an opaque `#[inline(never)]` boundary that the optimiser is not
   allowed to see through for this purpose). A result that depends on the compiler seeing input
   values is invalid. The runner records the inputs; Cairo 0 and modern runs use the same inputs.
4. **Two arms, scored separately.**
   - *Contract arm*: Sierra that the upstream 2.19.6 Sierra->CASM compiler (the oracle) lowers,
     with automatic gas withdrawal on, using only allowed libfuncs. This approximates on-chain
     cost (**NEEDS-VERIFICATION**: that on-chain CASM comes from the sequencer's own compiler,
     01-compat §1.2).
   - *Off-chain arm*: whatever hairy-cairo emits for an off-chain target (ADR 0010), gas
     metering as the target requires (none for `#[executable]`).
   Cairo 0 has no metering, so the contract arm's parity is a stretch target and is reported
   with the gas share broken out.
5. **Frontier column.** The scoreboard also shows, where one exists, the best known target shape
   for the workload (hand-scheduled CASM run on a VM, like `shapes/fib_unroll8.cairo`), labelled
   as a shape, not a compiler result. It shows the remaining headroom below Cairo 0.
6. **Headline numbers** are the geomean of per-workload parity ratios per metric and arm, plus
   the count of workloads at parity. Totals of steps across workloads are reported but are not
   a headline (one large workload dominates them).
7. **Honesty rules carry over.** Only certified outputs count; an output from
   `--unsafe-research` is never scored (REQ-SND-10). Worst-path and failure-path cost are
   reported next to the steady-state cost (prior-art.md §4.3). Every figure has its command.
8. **Gas relation.** A certificate states which gas relation it proves: *gas-exact*,
   *gas-monotone* or *gas-oblivious* (prior-art.md §4.1). Contract-arm results are only scored
   under gas-exact or gas-monotone, and gas-monotone is refused for programs that call a
   gas-observing libfunc (`get_available_gas`, `get_unspent_gas`, `gas_reserve_create`,
   `gas_reserve_utilize`, `withdraw_gas_all`). Scope of that refusal (review correction,
   `ccc/rounds/meterpolicy/README.md`: "Include callers and callees in that decision. Matching
   the class alone cannot freeze a changed caller's gas budget"): a contract need not call a
   gas-observing libfunc itself for a gas change to be observable. Code it calls through
   `call_contract_syscall` or `library_call_syscall` runs on its remaining gas, and any caller may
   observe the gas it leaves or run it under a tight limit. Gas-monotone and gas-oblivious results
   are therefore equivalences only *under the assumption* "no gas observer anywhere in the
   transaction, and sufficient gas", which a per-class check cannot discharge. The certificate
   records that assumption; gas-monotone is also refused for programs that make those syscalls
   unless the user opts in; only gas-exact is claimed as observation-equivalent
   (**NEEDS-VERIFICATION** against Starknet syscall gas semantics). Grouped or chunked withdrawal
   can charge *more* up front on short paths (prior-art.md §4.2), so it is neither gas-exact nor
   gas-monotone and needs a relation of its own. This requires a certificate-format change and so
   its own ADR before M3 (REQ-PROC-3); this ADR only fixes that the scoreboard records the
   relation.

## Consequences

- The scoreboard (10 §10.2, `hc-scoreboard/v1`) gains a reference compiler `cairo0-0.14.0.1`, a
  `parity` block per row and the two arms. `rs/hc-bench` must run the Cairo 0 VM or read a pinned
  Cairo 0 results file with its commands; which one is an implementation choice at M3.
- The baseline workloads in `bench/cairo0/` must be converted to opaque inputs before they are
  scored (today they are constant; REQ-EFF-3).
- Progress is visible per mechanism: `docs/research/cairo0-gap.md` predicts which mechanism moves
  which row, so a scoreboard that does not move as predicted is a finding, not noise.
- Harder: the Cairo 0 toolchain becomes a benchmark dependency (Python 3.10 venv, never global).
  Cairo 0 references must be reviewed for fairness, since a weak Cairo 0 variant flatters us
  (array_sort and dict_transfers today are upper bounds on Cairo 0).
- We will know this was right if the ratios fall monotonically by milestone as predicted, and the
  frontier column keeps showing headroom we then capture.

Review reminder: protocol statements above are NEEDS-VERIFICATION; a human reviews this ADR
before it is accepted.
