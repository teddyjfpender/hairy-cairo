# 0010 Proof-carrying CASM for off-chain targets, Sierra path kept for contracts

- Status: Proposed
- Date: 2026-12-17

## Context

- Sierra exists so that a Starknet sequencer can accept code from anyone and still prove every
  transaction, including failed ones. It guarantees this **by construction**: a fixed libfunc
  library with proved-once CASM bodies, linear typing, failure as a value (`PanicResult`), and a
  gas withdrawal on every call-graph cycle. hairy-cairo's Sierra->CASM certificate (04 §4.2)
  re-checks that construction per program.
- The construction has a price. On the Cairo 0 baseline suite the gap to Cairo 0 is loop frames
  (loops are recursion in Sierra), copies and alignment (every argument a fresh push;
  `branch_align` padding), range checks the types demand, panic wrapping, and gas
  (`docs/research/cairo0-gap.md` §2). Measured on the census programs, gas alone is the whole gap
  for felt-only code against *idiomatic recursive* Cairo 0 (`overhead-census.md` §1); against
  ap-based expert Cairo 0 the loop frame and copies remain (`cairo0-gap.md` §2, §3.2).
- Many programs never go through a sequencer: Cairo executables proved with stwo-cairo,
  bootloader-run programs, and OS-adjacent code. For these nothing requires Sierra, only that the
  CASM does what the source says and that the proof means something.
- As we understand it, Starknet contracts are declared as Sierra and the sequencer compiles them
  to CASM with its own compiler (01-compat §1.2, **NEEDS-VERIFICATION**). If so, no CASM we emit
  runs on-chain; only our Sierra does.
- Hand-scheduled CASM for two baseline loops runs at 0.315x and 0.501x of Cairo 0 expert steps
  (`docs/research/cairo0-gap/shapes/`); 0.419x and 0.626x against stronger non-unrolled Cairo 0
  (`cairo0-gap.md` §3.2). Upstream's Sierra->CASM does not produce either shape. Sierra itself can
  express a backward `jump` to a `withdraw_gas` header (the fork's opt-in stack loops, `5c58057`,
  prior art M1), and upstream 2.19.6's gas solver tolerates cycles broken by a `withdraw_gas`
  success branch (`cairo-lang-sierra-gas` `compute_costs.rs`); whether declared classes with such
  jumps are accepted on-chain is **NEEDS-VERIFICATION**. Even then every iteration withdraws gas
  and values are re-pushed as Sierra variables, so the unmetered shapes stay path-C-only.

## Decision

hairy-cairo has **two back ends from LIR**, chosen by target, never mixed inside one artefact.

### Path S: Sierra-compatible (Starknet contracts; default for every target)

LIR -> Sierra (certified, `hc-cert/lir-sierra/v1`, 04 §4.5) -> CASM by the upstream-compatible
Sierra->CASM compiler (certified, `hc-cert/sierra-casm/v1`). Unchanged from the existing spec.

### Path C: proof-carrying CASM (off-chain targets only)

LIR -> CASM directly, with a new certificate `hc-cert/lir-casm/v1` checked by a new checker
entry `hc-check lir-casm`. Enabled only by an explicit target (`--target stwo-executable`,
`--target bootloader-task`; names to be fixed with the CLI), never for Starknet contract classes,
and the output records the path it took.

The certificate proves a refinement of the LIR program by the CASM program, plus the safety
properties that Sierra gives by construction, now as explicit obligations:

| Id | Obligation | What Sierra did instead |
|----|------------|-------------------------|
| OBL-PC-REFINE | For every input satisfying the entry layout and every value the prover writes into hint cells, every CASM run that reaches the entry's return with all assertions satisfied returns what some LIR run returns on those inputs (including a panic value), with the same builtin effects. | per-libfunc OBL-LF-REFINE + glue |
| OBL-PC-HINT | Every hint-written cell is constrained (ADR 0006): fixed by assertions, up to declared nondeterminism that satisfies the stated relation. | OBL-LF-HINT per libfunc |
| OBL-PC-HONEST | For every input in the entry precondition, honest hint values exist under which the run reaches the return, either with a value or with the LIR panic value. No `assert` can fail on an honest run. This is what makes a failing run still provable. | every failure is a `PanicResult`; libfunc completeness |
| OBL-PC-MEM | Memory safety: every read is of a cell the program wrote or that an obligation constrains; writes stay inside segments the program allocated or was given; builtin pointers only advance and every used builtin cell lies between the entry and returned pointer, so the builtin's own check covers it; dictionaries are squashed before their access log is dropped. | linear types, `store_temp` discipline, segment arena, squash on drop |
| OBL-PC-FRAME | Control and frame discipline: every jump lands on an instruction boundary inside the program; every `call` returns to its caller with `fp` restored; ap changes agree at every join (inductive header invariant for loops, carried in the certificate and re-checked). | ap-change solver, `branch_align`, recursion for loops |
| OBL-PC-GAS | Only when the target is metered: the gas charged on every path is at least the cost model's charge for that path (*metering soundness*), plus the relation to the source program's charge recorded per ADR 0009 §8 (gas-exact, gas-monotone, or a batching relation). "Gas-monotone" in ADR 0009 means "no more gas than the reference build", not this lower bound; the two are separate obligations. For unmetered targets, absent. | `withdraw_gas` per cycle; OBL-GLUE-GAS |
| OBL-PC-TERM | Only when the target demands bounded execution (for example a step budget): a ranking function or trip-count bound per loop proving termination within the budget. Otherwise absent: a run that does not terminate produces no proof, which is not a soundness failure. | gas bounds every cycle |

Trust: the LIR semantics becomes part of `spec/` (it is already needed at M4), and the new
checker entry is part of `checker/`, both under ADR 0005 (core Lean only) and REQ-SND-4. As for
path S, the front end (Cairo -> LIR) is not certified until a Cairo semantics exists (ADR 0007);
both paths certify from LIR down.

### Which overheads each path can remove

Mechanisms as named in `docs/research/cairo0-gap.md` §3.

| overhead (census class) | Path S, on-chain (declared Sierra) | Path S, our Sierra->CASM (off-chain use of Sierra) | Path C |
|---|---|---|---|
| redundant range checks (`range_check`, `bounded_int`, `bounds_check`) | yes: emit `bounded_int_*` and drop checked ops a fact proves safe | yes, plus fused check bodies | yes |
| panic wrapping (`panic`) | partly: a proved no-panic function returns plain values; the `PanicResult` encoding itself is fixed | partly, plus cheaper `enum_match` bodies | yes: failure path outlined, any encoding |
| u256/u512 limbs (`u256_limbs`) | partly: narrower libfuncs where ranges allow | yes: fused and superoptimised variants (07 §7.4, §7.5) | yes |
| copies and alignment (`copies_align`) | only indirectly, by shaping Sierra so upstream places stores well | yes: store elimination and branch layouts within the certificate's glue rules | yes: global ap/fp allocation |
| loop frames (`frame`, loop part) | partly: a recursive function that handles k items per call amortises `call`/`ret`; Sierra back jumps to a `withdraw_gas` header (prior art M1) if the sequencer accepts them (**NEEDS-VERIFICATION**) | yes if our LIR->Sierra emits back jumps (M1 shape); no for recursive Sierra | yes: back edges with a certified header invariant |
| gas (`gas`) | partly: one withdrawal per k items by Sierra-level unrolling; at least one withdrawal per cycle remains (**NEEDS-VERIFICATION** as protocol policy) | no change to what Sierra charges; cheaper bodies only (OBL-LF-COST ceiling) | all of it for unmetered targets; batched with a proof for metered ones |
| unrolling, felt252 algebraic rewrites | the rewrite yes; the CASM shape is upstream's | as Sierra allows | yes, as measured in the target shapes |

### What would need a protocol change (all NEEDS-VERIFICATION)

Moving path C's gains on-chain would need at least one of the following, none of which this
project assumes or proposes to Starknet here:

1. Accepting CASM plus a certificate in place of Sierra at declaration: the sequencer would run a
   certificate checker such as `hc-check lir-casm`, and the checker and its Lean spec would join
   the protocol's trusted base. This changes how classes are declared and how
   `compiled_class_hash` is obtained.
2. A loop construct in Sierra (a back edge with a declared invariant), so the sequencer's
   compiler can emit jump-based loops. Backward `jump` to a metered header may already be valid
   Sierra (see Context); if so, this item reduces to loops without a per-iteration withdrawal.
3. New libfuncs (fused or batched-gas forms) on the allowed list, compiled by the sequencer.
4. A gas rule that charges a certified per-loop bound once instead of per iteration.

Until one exists, the contract arm of the scoreboard (ADR 0009) measures path S only.

## Consequences

- Off-chain programs can reach and go below Cairo 0 by mechanisms Sierra cannot express; the
  measured target shapes are the first evidence of how far.
- On-chain gains are bounded by what declared Sierra plus the sequencer's compiler can do. The
  scoreboard keeps the two arms separate so an off-chain win is never reported as on-chain.
- A second certificate format and checker entry enlarge the trusted base. Its size is measured
  with the rest (REQ-SND-6), and the forgery suite gains classes for each OBL-PC obligation
  (REQ-EFF-12).
- OBL-PC-HONEST is the new hard obligation: Sierra gets it from libfunc completeness, which 04
  treats as tested rather than proved (OBL-LF-COMPLETE). For path C it is a soundness-relevant
  property for the use case (a failed run must still be provable), so it is proved per program
  from per-construct lemmas, or the program is rejected for path C.
- Milestone: path C needs the LIR semantics of M4. It is scheduled as M4-C, after the LIR
  semantics lands and in parallel with LIR->Sierra (07 addendum §A.8). It requires the
  certificate-format ADR of REQ-PROC-3 before code.
- Exact entry ABI and program format for stwo-cairo and the bootloader (cairo-lang-executable
  `Executable`, builtins list, output segment) are **NEEDS-VERIFICATION** against the pinned
  stwo-cairo and cairo-lang-executable sources before M4-C starts.

Review reminder: every protocol statement here is NEEDS-VERIFICATION; a human reviews this ADR
before it is accepted.
