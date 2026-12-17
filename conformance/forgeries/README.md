# Forgeries

A forgery is an input a cheating or buggy compiler could hand the checker in the hope of having
it accepted. Everything under this directory must be **rejected** by `hc-check`: the precursor
certificates in `encoding/` and `envelope/` (exit status 1, together with mutants that
`hc-conform forgeries` derives from the corpus's genuine precursor certificates), and every
Sierra→CASM triple the recipes in `sierra-casm/` produce.

An unconstrained hint is a soundness bug, not a performance detail: the checker exists so that a
compiler cannot get one past it (class F-HINT below).

## Classes

Class names are those of [docs/spec/09 §9.3](../../docs/spec/09-conformance-and-forgeries.md).
"Recipes" counts the Sierra→CASM forgeries under `sierra-casm/` (from `make forge`; see below).

| Class | What is forged | Precursor forgeries (M0) | Recipes | Caught today |
|-------|----------------|--------------------------|---------|--------------|
| F-ENCODE | an instruction word no well-formed instruction encodes to, or a size that disagrees with the encoding | `encoding/*.json` and generated mutants | — | **yes** |
| F-CERT | wrong format version, stage, digest shape, or an empty claim | `envelope/*.json` | — | **yes** (canonical-JSON checks TODO(M1)) |
| F-HINT | an `assert_eq` that pins a hint's output cell (or the range check that justifies a branch on it) made a no-op, so the prover may choose the cell | — | `drop-hint-assert` | PENDING `hc-check sierra-casm` |
| F-AP | `ap++` dropped from a body; a function's or a branch's claimed ap change off by one | — | `drop-ap-increment`, `function-ap-change`, `branch-ap-change` | PENDING |
| F-BRANCH | a relative jump aimed at another statement; a branch's claimed target moved; a statement's range cut short so it no longer meets its successor | — | `retarget-jump`, `retarget-branch`, `shrink-pc-range` | PENDING |
| F-GAS | a branch or a function charged one unit less than upstream's gas metadata; the gas constant of a `withdraw_gas` body moved towards zero | — | `undercharge-branch`, `undercharge-function`, `perturb-gas-constant` | PENDING |
| F-INSTANCE | destination and first operand of an `assert_eq` swapped (`a = b + c` → `b = a + c`); the last instruction of a body removed, with jumps and certificate pcs shifted so everything else stays consistent | — | `swap-operands`, `truncate-body` | PENDING |
| F-BIND | a genuine certificate presented with another case's Sierra and CASM | — | `bind-other-programs` | PENDING |
| F-STACK, F-RELOC, F-REFS, F-ENTRY, F-COST | glue obligations whose certificate fields the oracle certificate does not carry yet (`pre`, `relocs`, `params`, `returns`, costs) | — | — | not generated |

Every CASM edit keeps every word decodable, so a CASM forgery is never merely an encoding error;
every certificate edit contradicts a fact that upstream's own lowering metadata states. Whether
each CASM mutant also *executes* differently from the original (docs/spec/09 §9.3 asks for
D-EXEC confirmation) is not checked yet; under OBL-GLUE-INSTANCE any byte difference from the
proved instance must be rejected regardless.

The task brief for this repository reports that Hairy hit the F-HINT class in its RV64→AIR
compiler, where unread hint bits were malleable (NEEDS-VERIFICATION: not checked against the
Hairy repository here).

## Layout

```
forgeries/
  encoding/      F-ENCODE precursor certificates (hc-check <file>, must exit 1)
  envelope/      F-CERT precursor certificates
  sierra-casm/   Sierra->CASM recipes, one directory per class (f-hint/, f-ap/, ...)
    <class>/<case>.<operator>.json
```

## Recipes (`sierra-casm/`)

A recipe is a forgery stored as the edits that make it, not as a copy of three programs:

```json
{
  "format": "hc-forgery/sierra-casm/v1",
  "class": "F-HINT", "reject": "OBL-GLUE-HINT", "operator": "drop-hint-assert",
  "case": "u128_math",
  "description": "statement 22 (u128_mul_guarantee_verify): the assertion at pc 59 ...",
  "edits": [ { "op": "set-word", "pc": 59, "from": "...", "to": "..." } ],
  "base_sha256":   { "sierra": "...", "casm": "...", "cert": "..." },
  "forged_sha256": { "sierra": "...", "casm": "...", "cert": "..." }
}
```

* The **base** triple is the case's pinned `program.sierra.json` and `program.casm.json` and the
  oracle's certificate for them (`hc-oracle cert`, format `hc-cert/sierra-casm/v1-draft`: the
  §4.2 fields upstream's lowering metadata provides — `functions`, and per statement
  `pc_range`, `impl`, `branches` with `target_pc`/`ap_change`/`gas_cost`, and `hints` with their
  output cells; not yet `pre`, `relocs`, `consts`, `params`, `returns`).
* **Edits**: `set-word` (one bytecode word), `remove-instruction` (re-aims relative jumps and
  calls across the gap and shifts every certificate pc), `set-cert` (one JSON pointer),
  `swap-programs` (another case's Sierra and CASM).
* Replaying must reproduce `forged_sha256` exactly, so a recipe pins exact bytes; `make conform`
  fails on a stale recipe. The materialised triples land in
  `build/conform/forgeries/sierra-casm/<class>/<name>/{sierra,casm,cert}.json`, with the genuine
  triples in `.../genuine/<case>/`, ready for `hc-check sierra-casm <sierra> <casm> <cert>`.
* `make forge` regenerates every recipe (one site per operator and case, picked from the middle
  of the operator's candidate list); review the diff. The lint (rule FORGERIES) requires at least
  200 recipes, known classes and obligation ids, and base digests that match the corpus manifest.

When `hc-check` gains `sierra-casm`, the runner first requires it to accept every genuine
triple, then to reject every recipe; an accepted forgery is a failure and a soundness incident
(docs/spec/09 §9.4). The checker must accept the draft certificate format above, or the
producer of the real v1 certificate must replace `hc-oracle cert` as the base and the recipes
must be regenerated.
