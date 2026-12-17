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

| Class | What is forged | Precursor forgeries (M0) | Recipes (operators) | Caught at M1 |
|-------|----------------|--------------------------|---------------------|--------------|
| F-ENCODE | an instruction word no well-formed instruction encodes to, or a size that disagrees with the encoding | `encoding/*.json` and generated mutants | — | **yes** |
| F-CERT | wrong format version, stage, digest shape, or an empty claim | `envelope/*.json` | — | **yes** (canonical-JSON checks still open) |
| F-HINT | an `assert_eq` that pins a hint's output cell (or the range check that justifies a branch on it) made a no-op, so the prover may choose the cell; a hint citing another implementation's lemma | — | `drop-hint-assert`, `cite-wrong-lemma`, `swap-hint-kind` (a hint turned into a system call) | **yes** where claimed |
| F-AP | `ap++` dropped from a body; the ap change claimed for a call or for a libfunc branch off by one | — | `drop-ap-increment`, `call-ap-change`, `branch-ap-change` | **yes** (calls since the M1 review fix) |
| F-BRANCH | a relative jump aimed at another statement; a statement started inside its predecessor's code | — | `retarget-jump`, `shrink-pc-range` | **yes** where claimed |
| F-REFS | one cell of a branch's output reference moved by one | — | `perturb-refs-out` | **yes** |
| F-ENTRY | a function's first parameter cell moved by one; the cells of two neighbouring parameters split differently | — | `perturb-params`, `resplit-params` | **yes** |
| F-GAS | the gas constant of a `withdraw_gas` body moved towards zero | — | `perturb-gas-constant` | no: v1 has no gas, and `withdraw_gas` is uncertified (unclaimed) |
| F-INSTANCE | destination and first operand of an `assert_eq` swapped (`a = b + c` → `b = a + c`); the last instruction of a body removed, with jumps and certificate pcs shifted so everything else stays consistent | — | `swap-operands`, `truncate-body` | **yes** where claimed |
| F-BIND | a genuine certificate presented with another case's Sierra and CASM | — | `bind-other-programs` | **yes** |
| F-STACK | the results of a `function_call` split differently between two neighbouring results | — | `resplit-call-results` | **yes** (frame state not generated) |
| F-RELOC, F-COST | glue obligations whose certificate fields v1 does not carry (`relocs`, costs) or that no operator targets yet | — | — | not generated |

"Where claimed": a recipe's `claimed` flag says whether the genuine certificate claims the edited
site. A `partial` certificate asserts nothing about statements it leaves `uncertified`, so a
forgery confined to one is reported (unclaimed accepted / rejected), not required to be
rejected. Measured verdicts per class: [docs/milestones/M1-status.md](../../docs/milestones/M1-status.md).

The generated `resplit-*` recipes edit only the certificate, so the old checker also rejected
them (downstream statements no longer match); the hand-built cases in `review/`, which edit the
CASM to match the forged split, are the ones that exercised the missing size checks
(M1 review findings 1–5; `review/README.md`). A recipe that pairs a certificate edit with the
matching CASM edit (re-split plus rebased operands, or a code prefix) is not generated yet.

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
  "case": "u128_math", "claimed": true,
  "description": "statement 22 (u128_mul_guarantee_verify): the assertion at pc 59 ...",
  "edits": [ { "op": "set-word", "pc": 59, "from": "...", "to": "..." } ],
  "base_sha256":   { "sierra": "...", "casm": "...", "cert": "..." },
  "forged_sha256": { "sierra": "...", "casm": "...", "cert": "..." }
}
```

* The **base** triple is the case's pinned `program.sierra.json` and `program.casm.json` and the
  oracle's v1 certificate for them (`hc-oracle cert`, docs/spec/04 §4.2), which `hc-check`
  accepts. Operators find their sites with upstream's own lowering record (`hc-oracle cert
  --draft`: statement ranges, hint output cells, gas), which is never part of a triple.
* **Edits**: `set-word` (one bytecode word), `remove-instruction` (re-aims relative jumps and
  calls across the gap and shifts every certificate pc), `set-cert` (one JSON pointer),
  `swap-programs` (another case's Sierra and CASM).
* Replaying must reproduce `forged_sha256` exactly, so a recipe pins exact bytes; `make conform`
  fails on a stale recipe. The materialised triples land in
  `build/conform/forgeries/sierra-casm/<class>/<name>/{sierra,casm,cert}.json`, with the genuine
  triples in `.../genuine/<case>/`, ready for `hc-check sierra-casm <sierra> <casm> <cert>`.
* `make forge` regenerates every recipe (one site per operator and case, picked from the middle
  of the operator's claimed candidates, or of all its candidates when none is claimed); review
  the diff. The lint (rule FORGERIES) requires at least
  200 recipes, known classes and obligation ids, and base digests that match the corpus manifest.

When `hc-check` gains `sierra-casm`, the runner first requires it to accept every genuine
triple, then to reject every recipe; an accepted forgery is a failure and a soundness incident
(docs/spec/09 §9.4). The checker must accept the draft certificate format above, or the
producer of the real v1 certificate must replace `hc-oracle cert` as the base and the recipes
must be regenerated.
