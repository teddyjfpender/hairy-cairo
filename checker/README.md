# checker — HairyCairoChecker and `hc-check`

The small program that decides whether a certificate is valid. Depends on `../spec` and Lean core
only; the compilers never link it, they only emit the JSON it reads.

```
hc-check sierra-casm <program.sierra.json> <program.casm.json> <cert.json>
hc-check <certificate.json>...    v1 certificates name their inputs; M0 envelopes are self-contained
exit 0 = all accepted, 1 = some rejected, 2 = usage / I/O error
```

| Module | Contents |
|--------|----------|
| `HairyCairoChecker/Registry` | the certified implementations: `Impl.build` (runs the proved builders), `Impl.sem`, `Impl.build_sound` (every built fragment implements its Sierra relation), the lemma each hint must cite |
| `HairyCairoChecker/SierraCasm` | `hc-cert/sierra-casm/v1`: Sierra and CASM parsing, type sizes, environment propagation, instance/glue/hint checks (`docs/spec/04-certificates.md` §4.2) |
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

Not checked yet: gas and cost claims (F-COST), the callee `ap` change at `function_call`,
canonical JSON, and the whole-program composition theorem.
