# Closed bundle publication v1

A published directory is evidence for a closed, unmetered comparison under
the requested profile. A production claim must remain withheld. The
[publication driver](../../tools/check_publication.py) runs the Rust
`hc compile-closed` and `hc verify-closed` commands with the actual Lean
checker, then compares the observed history against two models.

## Replay

Build the normal `hs`, `rs` and `lean` targets first. From the repository root
run the pinned test without downloading dependencies or changing any build.

```sh
python3 -I tools/check_publication.py
```

The defaults use `rs/target/release/hc`, `checker/.lake/build/bin/hc-check`,
`rs/target/release/hc-oracle` and the path from
`cd hs && cabal list-bin --offline hc-hs`. Override those paths with
`--hc`, `--checker`, `--oracle` and `--hs`. The driver also respects
`HC_CHECK`, `HC_ORACLE` and `HC_HS`.

To regenerate the pinned ITF traces and exercise an additional batch, use
[the pinned Quint installation](host-assurance.md#reproduce). This command
runs independently of the host replay.

```sh
python3 -I tools/check_publication.py \
  --quint build/host-assurance/node_modules/.bin/quint --extra-seed 4219
```

## State and observations

The [Quint model](../../conformance/publication/publication.qnt) chooses the
source, target profile, producer, refusal order and subsequent probe order.
The [recorded seed 2 traces](../../conformance/publication/traces.json)
exercise the native and the upstream pipeline. The probe for a wrong target asks for
2.21.0, which no tool supports. The command line refuses it with exit code 2.
The driver binds the model and trace hashes, checks coverage and rejects
unexpected exit codes or mismatched diagnostics.

| State | Operation | Required observation |
| --- | --- | --- |
| Candidate | Start with a legal independent comparison | Destination absent |
| Withheld | Try an out-of-range literal, or withhold a successful final checker verdict | No published directory or leaked staging files |
| Published | Retry the selected valid request | Complete bound evidence, exact result, `production=false` |
| Published | Replay with a changed source, profile or pipeline | Rejection, existing evidence unchanged |
| Published | Attempt overwrite or reuse a partial directory | Rejection, both directories unchanged |
| Published | Replay with the correct independent inputs after the probes | Success with the original receipt and files |

Each pinned batch has three histories and 36 CLI calls. Each history contains
five compilation attempts and seven replay attempts. The two early refusals
can occur in either order. The partial candidate is a sibling copy without
the execution witness or receipt. The driver checks that verification cannot
borrow evidence from a complete sibling and that compilation cannot fill in
an existing directory. An independent file with the same mathematical result
but different source bytes must still fail the binding check.

The late refusal uses a temporary test wrapper only for that invocation.
It forwards all stages to the selected checker. Immediately before and after
the genuine final `source-check`, it checks that the destination is absent.
It records the successful verdict for the test, then reports a controlled
failure instead of delivering the verdict to the producer. The test checks
that the withheld receipt binds the requested source and that the producer
leaves the destination absent. Normal publication invokes the checker directly.

Verification uses independently created source files and explicit target
and pipeline arguments. Both producer paths are unavailable during replay.
The driver checks receipt scope and hashes, current and earlier directory
contents, file identities, modes and modification times after every step.
The [Lean adapter](../../tools/check_publication.lean) calls the
[closed source reader](../../spec/HairyCairoSpec/Source/Reader.lean)
on the observed inputs, checks the mathematical outputs, and independently
reconstructs the allowed publication and verification outcomes.

These tests cover sequential, process-level behavior in isolated temporary
directories. The checker recognizes a narrow source fragment. The model
does not prove durability across crashes, atomicity under concurrent writers,
producer availability, general compiler correctness or release authorization.
