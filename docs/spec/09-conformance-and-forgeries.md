# 09 Conformance and forgeries

## 9.1 Corpus (`conformance/corpus/`)

```
conformance/corpus/
  MANIFEST.sha256               sha256 of every pinned file below (`sha256sum` format)
  PROVENANCE.json               oracle version, corelib archive and its sha256, entry point,
                                available gas, regeneration command
  <case>/
    program.cairo               Cairo source, entry point `fn main()`
    program.sierra.json         produced by hc-oracle (cairo-lang 2.22.0), versioned JSON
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
| D-DESCRIPTIONS | The shared operation descriptions (ADR 0055) vs upstream: signatures, reference kinds, `ap` changes, prices, words and hints, with mutated descriptions that must be caught (`make check-descriptions`). | M1 |
| D-HS-RS | `hs` vs `rs`: CASM, hints, certificates (canonical bytes). At M0 `hc-conform differential` compares the two Sierra readers (`hc sierra-sections`, `hc-hs sierra-sections`). | M1 |
| D-EXEC | Execution results and resource counts of our CASM vs oracle CASM on declared inputs and on generated inputs | M1 (identical while byte-identical), M3 (results equal, costs reported) |
| D-SIERRA-SIM | Lean Sierra evaluator vs upstream Sierra simulator vs CASM runner results | M2 |
| D-FRONT | Our Sierra vs oracle Sierra, compared by execution on generated inputs | M5 |
| D-GEN | Randomly generated well-typed Sierra programs (generator in `hs/`), all of the above | M2 |

## 9.3 Forgeries (`conformance/forgeries/`)

A forgery is an input that `hc-check` **must** reject. From M1 it is a triple (Sierra,
CASM, certificate) and records the obligation it targets. Triples are stored as *recipes*,
not copies:

```
conformance/forgeries/sierra-casm/<class>/<case>.<operator>.json
  { "format": "hc-forgery/sierra-casm/v1", "class": "F-HINT", "reject": "OBL-GLUE-HINT",
    "operator": "drop-hint-assert", "case": "u128_math", "claimed": true,
    "description": "...", "edits": [ ... ], "base_sha256": {...}, "forged_sha256": {...} }
```

The base triple is the corpus case's pinned Sierra and CASM with the oracle's v1 certificate
(`hc-oracle cert`, [04 §4.2](04-certificates.md)); replaying the edits must reproduce
`forged_sha256` exactly. `claimed` says whether the genuine certificate claims the edited site:
a claimed forgery must be rejected (an acceptance is a soundness failure); an unclaimed one lies
inside a statement a `partial` certificate leaves uncertified, so its acceptance is outside what
the certificate asserts and is reported, not required. `make forge` regenerates the recipes,
claimed sites first, from the Cairo 2.22.0 release corpus. There the base certificate makes
registry claims and the checker receives upstream's gas metadata for the Sierra under check
(`hc-check --meta`) as the verifier's input, never from the recipe.

The M0 precursor envelope forgeries remain single certificate files
(`forgeries/encoding/`, `forgeries/envelope/`) whose expected outcome is exit status 1.
`conformance/forgeries/README.md` tracks which classes are caught;
[docs/milestones/M1-status.md](../milestones/M1-status.md) has older verdicts, measured for Cairo 2.19.6.

Classes:

| Class | Mutation | Must be rejected by | Status (M1) |
|-------|----------|---------------------|-------------|
| F-HINT | Remove or weaken the assertion that pins a hint output; add a hint whose output nothing reads; claim `constrained_by` a lemma from another libfunc | OBL-GLUE-HINT, OBL-GLUE-INSTANCE | caught where claimed (drop-hint-assert, cite-wrong-lemma, swap-hint-kind; review case `hint-kind`); not where the statement is uncertified |
| F-INSTANCE | Change one instruction in a libfunc body (operand, offset, opcode, `inc_ap`), including a well-formed substitute (`add` for `mul`) | OBL-GLUE-INSTANCE | caught where claimed (drop-ap-increment, swap-operands, truncate-body) |
| F-AP | Alter `ap_change` or ap tracking at a join point | OBL-GLUE-AP | caught where claimed (call-ap-change, branch-ap-change; review case `call-ap-change-complete`): a call's ap change is derived from the callee since the M1 review |
| F-STACK | Break call/return contiguity; wrong `frame_state` transition | OBL-GLUE-STACK | caught for call results (resplit-call-results; review case `call-results-split`); frame state not generated |
| F-GAS | Under-charge a branch; overdraw the wallet | OBL-GLUE-GAS | not caught: v1 has no gas fields; generated forgeries lie in uncertified `withdraw_gas` code |
| F-BRANCH | Retarget a jump; break fallthrough adjacency | OBL-GLUE-BRANCH | caught where claimed (retarget-jump, shrink-pc-range) |
| F-RELOC | Off-by-one relocation; wrong const segment | OBL-GLUE-RELOC | not generated |
| F-ENCODE | Non-canonical encoding of an instruction (flag combination that decodes differently, word ≥ 2^65); wrong immediate word; instruction size that disagrees with the encoding | OBL-GLUE-DECODE | **caught** (hand-written and generated) |
| F-REFS | Swap two references at a merge point; type size mismatch | OBL-GLUE-REFS | caught (perturb-refs-out) |
| F-ENTRY | Parameter or return layout mismatch | OBL-GLUE-ENTRY | caught (perturb-params, resplit-params; review case `entry-unknown-size`) |
| F-BIND | A genuine certificate presented with a different Sierra or CASM program than the one it was made for | OBL-GLUE-INSTANCE, OBL-GLUE-DECODE (v1 reads the programs, §4.1 principle 2) | caught (bind-other-programs): v1 reads the programs |
| F-COST | A claimed cost below the measured or proved one | OBL-LF-COST, OBL-GLUE-GAS | not generated |
| F-GAS-COMPOSE | A local tariff branch lowered below the kernel fragment's steps and range checks, with metadata that still agrees | OBL-LF-COST in the `gas_composition` receipt | caught (registry replay: every such edit of six 2.22.0 programs, one runtime-priced, one with a gas reserve, two with syscalls under STARKNET-SYSCALL-GAS-HOST and one with a dictionary under SEGMENT-ARENA-VALIDATED, leaves the receipt open) |
| F-CERT | Non-canonical JSON, unknown format version, wrong stage, malformed or empty body, duplicate keys | parser | **caught** for version, stage, digest shape and empty claims; canonical-JSON checks TODO(M1) |

A class is marked caught only together with forgeries that exercise it. Mutations that
turn a genuine certificate into another *valid* one are not generated for classes the
checker does not yet claim: they would be accepted, correctly, and prove nothing.

Generation: `rs/hc-conform forge` applies typed mutation operators
(`rs/hc-conform/src/sierra_casm/operators.rs`) to the genuine triples. Each mutant is wrong by
construction (a CASM word that is no longer upstream's instance, or a certificate field that
contradicts upstream's own lowering data); confirming the CASM mutants by D-EXEC divergence is
TODO(M3). `hc-conform forgeries` also derives F-ENCODE mutants from the genuine M0 envelopes.

### Metered replay and input boundaries

The table above records the historical M1 scope. `make conform` also runs
[registry replay](../../tools/check_registry_forgeries.py) and the
[certificate schema suite](../../tools/check_cert_schema.py). The JSON
reports under `build/conform` are `registry-forgeries.json` and
`cert-schema.json`. Each lists the mutations actually attempted and the
expected diagnostic. A mismatched reason, unexpected exit code, missing
control or missing planned mutation fails the run.

* For each pinned profile the replay obtains fresh registry certificates,
  verifier metadata and local costs for every program. Both ordinary and
  complete checking must accept the untouched input before any edit.
  Case counts distinguish applicability, execution and rejection per class,
  target and checker mode. Local frame movement is split out as F-FRAME.
* Of the 45 F-GAS edits recorded for Cairo 2.19.6 (history, their recipes are gone), seven moved the price-table
  pointer. Replay checks those exact words as F-RELOC and changes the
  corresponding withdrawal amounts separately. Every withdrawal is exercised.
  Every refund and remaining-gas query is checked against unchanged local costs.
  F-COST checks the wallet and supplied prices. A measured instruction cost
  or a proved per-branch resource bound is a separate obligation.
* F-GAS-COMPOSE runs `sierra-casm-math-report` on `loop_sum`, the
  runtime-priced `hash_mix` (2.22.0, `withdraw_gas_all` with Pedersen and
  Poseidon tokens), `boxed_enum_gas` (a gas reserve), `sn_storage`
  (syscalls), `keccak_u256` (a syscall and `u128_byte_reverse`'s four
  Bitwise records) and `dict_felt` (a dictionary). The
  untouched receipt must be discharged with `lf_cost` `ok`. For
  the last three it must instead have status `conditional-on-contracts`
  and name exactly the contract it needs: STARKNET-SYSCALL-GAS-HOST for
  the first two, SEGMENT-ARENA-VALIDATED for `dict_felt`. Each regular
  branch constant is then lowered by 10 in turn. An edit the wallet check
  rejects belongs to another class. Every accepted edit must leave the
  receipt open with `OBL-LF-COST`. The open receipt, with exit status 0,
  is the rejection. The number of accepted edits is pinned per program
  (68 in total), so a lost forgery fails the suite.
* The two unpriced, partial historical observations are retained separately.
  Neither earns rejection credit. The generated M0 cases, other historical
  recipes and optimization certificates have their own harnesses. Their
  inventory entries do not contribute to the metered score.
* Schema and input diagnostics have their own controls. A parse failure
  cannot stand in for a failed semantic obligation. See [§4.2.2](04-certificates.md#422-registry-mode).

## 9.4 CI policy

- Every forgery is run on every change to `spec/`, `checker/`, `libfuncs/` or a producer.
- A forgery accepted is a release blocker and a soundness incident: open an issue
  labelled `soundness`, add a minimal reproducer, fix the checker or spec, keep the
  forgery forever.
- Mutation score (killed / semantically-wrong mutants) is reported per class and must be
  100 %. It is a measured number with the command recorded.
