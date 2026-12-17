# checker — HairyCairoChecker and `hc-check`

The small program that decides whether a certificate is valid. Depends on `../spec` and Lean core
only; the compilers never link it, they only emit the JSON it reads.

```
hc-check sierra-casm <program.sierra.json> <program.casm.json> <cert.json>
hc-check <certificate.json>...    v1 certificates name their inputs; M0 envelopes are self-contained
hc-check type-sizes <program.sierra.json>   the checker's type sizes (compared with upstream's)
exit 0 = all accepted, 1 = some rejected, 2 = usage / I/O error
```

| Module | Contents |
|--------|----------|
| `HairyCairoChecker/Registry` | the certified implementations: `Impl.build` (runs the proved builders), `Impl.sem`, `Impl.build_sound` (every built fragment implements its Sierra relation), the lemma each hint must cite |
| `HairyCairoChecker/SierraCasm/` | `hc-cert/sierra-casm/v1`: `Json` readers; `Sierra` (program, upstream type sizes, libfunc-to-registry table); `Casm` (words, hint text); `Cert`; `Glue` (layout, entries, references, calls and their ap changes, instances, branches, hints; `docs/spec/04-certificates.md` §4.2) |
| `HairyCairoChecker/Certificate`, `Check` | the M0 `casm-encoding` envelope (§4.7), kept for the M0 producers |
| `Main` | the executable |

Self-tests (`tools/run_checker_tests.py`, `make test-lean`):

- `test/accept/v1-<program>.json`: partial certificates for every program in
  `conformance/corpus/`; `v1-u128_add_call.json` is a complete certificate for
  `test/fixtures/u128_add_call/` (a two-function Sierra program written for this test and
  compiled by cairo-lang 2.19.6).
- `test/reject/v1-*.json`: forgeries. `v1-dropped-range-check` removes the range check that
  constrains the `TestLessThan` hint of `u128_overflowing_add`; `v1-hint-unconstrained` adds a
  hint the certificate does not account for; `v1-hint-uncited`, `v1-hint-wrong-lemma`,
  `v1-hint-in-uncertified`, `v1-scope-overclaimed` and `v1-param-refs` break one claim each.
- `test/accept/ret.json`, `test/reject/{bad-version,empty-body,truncated}.json`: M0 envelope.

Provenance of the v1 fixtures: the certificates were produced from upstream's own compilation
data (statement offsets, reference expressions and `ap` changes from
`cairo-lang-sierra-to-casm 2.19.6` debug info) by a scratch tool outside the repository; per
DEP-6 only `rs/hc-oracle` may link upstream, so a committed producer belongs there (open item).
The checker does not trust the certificates: everything except the fields listed as unverified
in §4.2 is recomputed.

Regression tests for the M1 review findings live in `conformance/forgeries/review/` (run by
`make test-lean`): five forged CASM/certificate pairs this checker accepted at `272443a`, each of
which must now be rejected by a named obligation.

Not checked yet: gas and cost claims (F-COST), the sizes of values `return` hands back,
canonical JSON, and the whole-program composition theorem (`check_sound`, REQ-SND-1): until it
is proved the glue in `SierraCasm/Glue.lean` is part of the trusted base.
