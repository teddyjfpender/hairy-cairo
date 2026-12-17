# checker — HairyCairoChecker and `hc-check`

The small program that decides whether a certificate is valid. Depends on `../spec` and Lean core
only; the compilers never link it, they only emit the JSON it reads.

```
hc-check <certificate.json>...    exit 0 = all accepted, 1 = some rejected, 2 = usage / I/O error
```

| Module | Contents |
|--------|----------|
| `HairyCairoChecker/Certificate` | envelope parsing: format version, stage, digest shape, body |
| `HairyCairoChecker/Check` | body checkers; today `sierra-to-casm` / `casm-encoding` |
| `Main` | the executable |

`casm-encoding` is the first, smallest slice of a Sierra→CASM certificate: each listed word must
be the spec encoding of an instruction (`decode` then `encode` returns the word) with the stated
size. Any other body is rejected; a certificate that claims nothing is never accepted.

Self-tests: `test/accept/*.json` and `test/reject/*.json` (format cases), run by
`tools/run_checker_tests.py`. Adversarial cases live in `conformance/forgeries/`.

Not checked yet (see `conformance/forgeries/README.md`): artifact binding (F-BIND), refinement
and hint constraints (F-HINT, F-INSTANCE), cost claims (F-COST). The envelope read here is the M0
precursor format of `docs/spec/04-certificates.md` §4.7; the v1 Sierra→CASM certificate and the
`hc-check sierra-casm <sierra> <casm> <cert>` interface of §5.3 replace it at M1.
