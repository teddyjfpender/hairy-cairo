# Forgeries

A forgery is an input a cheating or buggy compiler could hand the checker in the hope of having
it accepted. Every file under this directory must be **rejected** by `hc-check` (exit status 1);
`make conform` enforces this, together with mutants that `hc-conform forgeries` derives from the
genuine certificates of the corpus.

An unconstrained hint is a soundness bug, not a performance detail: the checker exists so that a
compiler cannot get one past it (class F-HINT below). The task brief for this repository reports
that Hairy hit this exact class in its RV64→AIR compiler, where unread hint bits were malleable
(NEEDS-VERIFICATION: not checked against the Hairy repository here).

## Classes

Class names are those of [docs/spec/09 §9.3](../../docs/spec/09-conformance-and-forgeries.md);
this table is the M0 status of each.

| Class | What is forged | Example | Status |
|-------|----------------|---------|--------|
| F-ENCODE | an instruction word no well-formed instruction encodes to (two operand sources, `res` flags on `jnz`, explicit `ap` update on `call`, word ≥ 2^65), or a size that disagrees with the encoding (hides or invents an immediate) | `encoding/two-op1-sources.json`, `encoding/too-wide.json`, `encoding/size-lie.json` | caught; hand-written and mutated |
| F-CERT | wrong format version, stage, digest shape, or an empty claim | `envelope/*.json` | caught (canonical-JSON checks TODO(M1)) |
| F-HINT | CASM where a cell written by a hint is not pinned down by later constraints, so a prover may choose it | — | **not yet caught**: needs the Sierra→CASM refinement certificate (`spec/HairyCairoSpec/Refine/`) |
| F-INSTANCE | a well-formed but different instruction (e.g. `add` for `mul`) | — | **not yet caught**: the `casm-encoding` body claims encodability only |
| F-BIND | a certificate presented for artifacts it was not made for (digests that do not match) | — | **not yet caught**: `hc-check` does not read the programs yet |
| F-COST | a claimed cost below the measured one | — | **not yet caught**: cost certificates are future work |
| F-AP, F-STACK, F-GAS, F-BRANCH, F-RELOC, F-REFS, F-ENTRY | glue obligations of the v1 certificate | — | **not yet caught**: v1 certificate (M1) |

A class moves to "caught" only together with forgeries that exercise it. Mutations that turn a
genuine certificate into another *valid* one are deliberately not generated for classes the
checker does not claim yet: they would be accepted, correctly, and prove nothing.

## Layout

```
forgeries/
  encoding/   F-ENCODE
  envelope/   F-CERT
```

Add a forgery: write the JSON, run `make conform`, and confirm it is rejected for the reason you
intended (`hc-check` prints it).
