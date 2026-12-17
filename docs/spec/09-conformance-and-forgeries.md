# 09 Conformance and forgeries

## 9.1 Corpus (`conformance/corpus/`)

```
conformance/corpus/
  MANIFEST.json                 sha256 of every file below, plus provenance
  <case>/
    src/…cairo                  Cairo source (or a .sierra.json for Sierra-only cases)
    oracle.sierra.json          produced by hc-oracle (cairo-lang 2.19.6)
    oracle.casm.json            produced by hc-oracle; bytes + hint side table
    oracle.run.json             resource counts on the case's declared inputs
    inputs.json                 arguments for execution
```

- Pinned outputs are regenerated only by `hc-oracle regen`, which records the oracle
  version, the command, and the date in `MANIFEST.json`. Hand edits fail the manifest
  check.
- Sources: original programs written for this repo, and programs from upstream test
  data referenced by path (not copied; see ADR 0002). Third-party Cairo code is copied
  only with license recorded in the manifest.
- Coverage target: every generic libfunc id in `all.json` (282) appears in at least one
  case by M2. Coverage is computed, not claimed: `hc-conform coverage`.

## 9.2 Differential tests (`rs/hc-conform`)

| Test | Compares | Milestone |
|------|----------|-----------|
| D-ORACLE-CASM | `hs` and `rs` CASM vs `oracle.casm.json` byte for byte | M1 |
| D-HS-RS | `hs` vs `rs`: CASM, hints, certificates (canonical bytes) | M1 |
| D-EXEC | Execution results and resource counts of our CASM vs oracle CASM on `inputs.json` and on generated inputs | M1 (identical while byte-identical), M3 (results equal, costs reported) |
| D-SIERRA-SIM | Lean Sierra evaluator vs upstream Sierra simulator vs CASM runner results | M2 |
| D-FRONT | Our Sierra vs oracle Sierra, compared by execution on generated inputs | M5 |
| D-GEN | Randomly generated well-typed Sierra programs (generator in `hs/`), all of the above | M2 |

## 9.3 Forgeries (`conformance/forgeries/`)

A forgery is an input triple (Sierra, CASM, certificate) that `hc-check` **must** reject.
Each forgery records the obligation it targets and the expected rejection id.

```
conformance/forgeries/<class>/<name>/
  sierra.json  casm.json  cert.json
  expect.json   { "reject": "OBL-GLUE-HINT", "class": "F-HINT", "origin": "mutation:drop-assert@pc=17" }
```

Classes:

| Class | Mutation | Must be rejected by |
|-------|----------|---------------------|
| F-HINT | Remove or weaken the assertion that pins a hint output; add a hint whose output nothing reads; claim `constrained_by` a lemma from another libfunc | OBL-GLUE-HINT, OBL-GLUE-INSTANCE |
| F-INSTANCE | Change one instruction in a libfunc body (operand, offset, opcode, `inc_ap`) | OBL-GLUE-INSTANCE |
| F-AP | Alter `ap_change` or ap tracking at a join point | OBL-GLUE-AP |
| F-STACK | Break call/return contiguity; wrong `frame_state` transition | OBL-GLUE-STACK |
| F-GAS | Under-charge a branch; overdraw the wallet | OBL-GLUE-GAS |
| F-BRANCH | Retarget a jump; break fallthrough adjacency | OBL-GLUE-BRANCH |
| F-RELOC | Off-by-one relocation; wrong const segment | OBL-GLUE-RELOC |
| F-ENCODE | Non-canonical encoding of an instruction (flag combination that decodes differently); wrong immediate word | OBL-GLUE-DECODE |
| F-REFS | Swap two references at a merge point; type size mismatch | OBL-GLUE-REFS |
| F-ENTRY | Parameter or return layout mismatch | OBL-GLUE-ENTRY |
| F-CERT | Non-canonical JSON, unknown format version, duplicate keys | parser |

Generation: `rs/hc-conform mutate` applies typed mutation operators to accepted triples
and keeps mutants that are **semantically** wrong (confirmed by D-EXEC finding a
divergence, or by construction for hint-weakening). Mutants that happen to be correct
are discarded, not counted as false rejections.

## 9.4 CI policy

- Every forgery is run on every change to `spec/`, `checker/`, `libfuncs/` or a producer.
- A forgery accepted is a release blocker and a soundness incident: open an issue
  labelled `soundness`, add a minimal reproducer, fix the checker or spec, keep the
  forgery forever.
- Mutation score (killed / semantically-wrong mutants) is reported per class and must be
  100 %. It is a measured number with the command recorded.
