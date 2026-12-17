# Forgeries

A forgery is an input a cheating or buggy compiler could hand the checker in the hope of having
it accepted. Every file under this directory must be **rejected** by `hc-check` (exit status 1);
`make conform` enforces this, together with mutants that `hc-conform forgeries` derives from the
genuine certificates of the corpus.

An unconstrained hint is a soundness bug, not a performance detail: the checker exists so that a
compiler cannot get one past it (class F4 below). Hairy hit this exact class in its RV64→AIR
compiler, where unread hint bits were malleable.

## Classes

| Class | What is forged | Example | Status |
|-------|----------------|---------|--------|
| F1 encoding | an instruction word no well-formed instruction encodes to (two operand sources, `res` flags on `jnz`, explicit `ap` update on `call`, word ≥ 2^65) | `encoding/two-op1-sources.json`, `encoding/too-wide.json` | caught; hand-written and mutated |
| F2 size | an instruction size that disagrees with its encoding (hides or invents an immediate) | `encoding/size-lie.json` | caught; hand-written and mutated |
| F3 envelope | wrong format version, stage, digest shape, or an empty claim | `envelope/*.json` | caught |
| F4 unconstrained hint | CASM where a cell written by a hint is not pinned down by later constraints, so a prover may choose it | — | **not yet caught**: needs the Sierra→CASM refinement certificate (`spec/HairyCairoSpec/Refine/`) |
| F5 substitution | a well-formed but different instruction (e.g. `add` for `mul`) | — | **not yet caught**: the `casm-encoding` body claims encodability only |
| F6 binding | digests that do not match the artifacts they name | — | **not yet caught**: `hc-check` does not hash artifacts yet |
| F7 cost | a claimed cost below the measured one | — | **not yet caught**: cost certificates are future work |

A class moves to "caught" only together with forgeries that exercise it. Mutations that turn a
genuine certificate into another *valid* one are deliberately not generated for classes the
checker does not claim yet: they would be accepted, correctly, and prove nothing.

## Layout

```
forgeries/
  encoding/   F1, F2
  envelope/   F3
```

Add a forgery: write the JSON, run `make conform`, and confirm it is rejected for the reason you
intended (`hc-check` prints it).
