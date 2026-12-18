# 0022 Typed refinement and complete-only verification

Proposed on 18 December 2026.

## Decision

Consumers requiring the whole-program theorem can run

```sh
hc-check sierra-casm-complete program.sierra.json program.casm.json cert.json --costs costs.json
```

Use --no-gas explicitly for unmetered code. The existing sierra-casm command
continues to check partial evidence. checkComplete rejects partial input before
running the kernel. It retains the ordinary verifier's assumptions about runtime
contracts, costs and execution. It does not infer a typing invariant from a
certificate's scope.

The conformance target checks both policies against the entire pinned corpus.
conformance/registry-floor.json binds each set of allowed unproved statement
indices to the SHA-256 of the Sierra bytes. To raise coverage remove indices
after both producers and the checker agree. Review a repin statement by
statement. An improvement in another case cannot offset a lost proof.

## Proof boundaries

* Typing.safe proves preservation excludes every finite IllTyped witness,
  including recursive callee and continuation failures. check_sound_typed
  composes this with check_sound. Clients must exhibit a Typing invariant
  and establish it for the initial values. The CLI does not synthesize it.
* Core.Lowered validates straight-line field bindings against PStmt semantics.
  The witness checks actual variable reads and consumes the operands at each
  invocation. check_sound_core yields a concrete single-cell return for the
  witnessed Core path. The witness is indexed by an input environment.
  Parsing, source elaboration, witness production, general control flow and
  the full LIR pipeline remain outside the proof.
* evalRes_assert connects successful direct evaluations in Opt.Exec to
  concrete VM steps via Instr.sem_of_step. It requires agreement on the
  recorded cells and the loaded instruction. It covers literals, cells,
  addition and multiplication. Indirect reads, hints, frame transitions,
  calls and the induction over full loop paths remain open.

Build with make lean and make audit-axioms. Run tools/check_gas.py with the
four binaries documented in its module header to exercise the scope gate.
