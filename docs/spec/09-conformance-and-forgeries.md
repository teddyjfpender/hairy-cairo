# 09 Conformance and forgeries

## 9.1 Corpus (`conformance/corpus/`)

```
conformance/corpus/
  MANIFEST.sha256               sha256 of every pinned file below (`sha256sum` format)
  PROVENANCE.json               oracle version, corelib archive and its sha256, entry point,
                                available gas, regeneration command
  <case>/
    program.cairo               Cairo source, entry point `fn main()`
    program.sierra.json         produced by hc-oracle (cairo-lang 2.19.6), versioned JSON
    program.sierra              the same program as upstream Sierra text
    program.casm.json           produced by hc-oracle; bytecode, instruction placement, hints
    run.json                    run status, return values, steps, holes, builtin counts
```

- Pinned outputs are regenerated only by `make pin-corpus` (`hc-conform pin`), which
  rewrites the manifest; the diff is reviewed before committing. `make conform`
  (`hc-conform verify`) recompiles with the oracle and requires byte equality, and the
  lint (rule `MANIFEST`) requires the manifest to match the files. Hand edits fail both.
- Inputs: M0 programs take no arguments (`main()` computes from constants behind
  `#[inline(never)]` functions so that constant folding cannot remove the work). Declared
  inputs per case (`inputs.json`) arrive with D-EXEC at M1.
- Sources: original programs written for this repo, and programs from upstream test
  data referenced by path (not copied; see ADR 0002). Third-party Cairo code is copied
  only with its license recorded in `PROVENANCE.json`.
- Coverage target: every generic libfunc id in `all.json` (282) appears in at least one
  case by M2. Coverage is computed, not claimed, by a `hc-conform coverage` command
  (TODO(M2)).

## 9.2 Differential tests (`rs/hc-conform`)

| Test | Compares | Milestone |
|------|----------|-----------|
| D-ORACLE-CASM | `hs` and `rs` CASM vs the pinned `program.casm.json` byte for byte. At M0 `hc-conform verify` checks the oracle against its own pins and round-trips every instruction word through `rs/hc-casm`. | M1 |
| D-HS-RS | `hs` vs `rs`: CASM, hints, certificates (canonical bytes). At M0 `hc-conform differential` compares the two Sierra readers (`hc sierra-sections`, `hc-hs sierra-sections`). | M1 |
| D-EXEC | Execution results and resource counts of our CASM vs oracle CASM on declared inputs and on generated inputs | M1 (identical while byte-identical), M3 (results equal, costs reported) |
| D-SIERRA-SIM | Lean Sierra evaluator vs upstream Sierra simulator vs CASM runner results | M2 |
| D-FRONT | Our Sierra vs oracle Sierra, compared by execution on generated inputs | M5 |
| D-GEN | Randomly generated well-typed Sierra programs (generator in `hs/`), all of the above | M2 |

## 9.3 Forgeries (`conformance/forgeries/`)

A forgery is an input that `hc-check` **must** reject. From M1 it is a triple (Sierra,
CASM, certificate) and records the obligation it targets and the expected rejection id:

```
conformance/forgeries/<class>/<name>/
  sierra.json  casm.json  cert.json
  expect.json   { "reject": "OBL-GLUE-HINT", "class": "F-HINT", "origin": "mutation:drop-assert@pc=17" }
```

At M0 the checker reads only the precursor certificate of [04 §4.7](04-certificates.md),
so a forgery is a single certificate file, grouped by what it attacks
(`forgeries/encoding/`, `forgeries/envelope/`), and the expected outcome is exit status 1.
`conformance/forgeries/README.md` tracks which classes are caught today.

Classes:

| Class | Mutation | Must be rejected by | M0 |
|-------|----------|---------------------|----|
| F-HINT | Remove or weaken the assertion that pins a hint output; add a hint whose output nothing reads; claim `constrained_by` a lemma from another libfunc | OBL-GLUE-HINT, OBL-GLUE-INSTANCE | not caught |
| F-INSTANCE | Change one instruction in a libfunc body (operand, offset, opcode, `inc_ap`), including a well-formed substitute (`add` for `mul`) | OBL-GLUE-INSTANCE | not caught |
| F-AP | Alter `ap_change` or ap tracking at a join point | OBL-GLUE-AP | not caught |
| F-STACK | Break call/return contiguity; wrong `frame_state` transition | OBL-GLUE-STACK | not caught |
| F-GAS | Under-charge a branch; overdraw the wallet | OBL-GLUE-GAS | not caught |
| F-BRANCH | Retarget a jump; break fallthrough adjacency | OBL-GLUE-BRANCH | not caught |
| F-RELOC | Off-by-one relocation; wrong const segment | OBL-GLUE-RELOC | not caught |
| F-ENCODE | Non-canonical encoding of an instruction (flag combination that decodes differently, word ≥ 2^65); wrong immediate word; instruction size that disagrees with the encoding | OBL-GLUE-DECODE | **caught** (hand-written and generated) |
| F-REFS | Swap two references at a merge point; type size mismatch | OBL-GLUE-REFS | not caught |
| F-ENTRY | Parameter or return layout mismatch | OBL-GLUE-ENTRY | not caught |
| F-BIND | A genuine certificate presented with a different Sierra or CASM program than the one it was made for | OBL-GLUE-INSTANCE, OBL-GLUE-DECODE (v1 reads the programs, §4.1 principle 2) | not caught (the M0 envelope's digests are not checked) |
| F-COST | A claimed cost below the measured or proved one | OBL-LF-COST, OBL-GLUE-GAS | not caught |
| F-CERT | Non-canonical JSON, unknown format version, wrong stage, malformed or empty body, duplicate keys | parser | **caught** for version, stage, digest shape and empty claims; canonical-JSON checks TODO(M1) |

A class is marked caught only together with forgeries that exercise it. Mutations that
turn a genuine certificate into another *valid* one are not generated for classes the
checker does not yet claim: they would be accepted, correctly, and prove nothing.

Generation: from M1, `rs/hc-conform` applies typed mutation operators to accepted
triples and keeps mutants that are **semantically** wrong (confirmed by D-EXEC finding a
divergence, or by construction for hint-weakening). Mutants that happen to be correct
are discarded, not counted as false rejections. At M0, `hc-conform forgeries` derives
encoding mutants from the genuine corpus certificates (F-ENCODE only).

## 9.4 CI policy

- Every forgery is run on every change to `spec/`, `checker/`, `libfuncs/` or a producer.
- A forgery accepted is a release blocker and a soundness incident: open an issue
  labelled `soundness`, add a minimal reproducer, fix the checker or spec, keep the
  forgery forever.
- Mutation score (killed / semantically-wrong mutants) is reported per class and must be
  100 %. It is a measured number with the command recorded.
