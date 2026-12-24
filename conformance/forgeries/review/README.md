# Review counterexamples (M1 adversarial review)

These were accepted forgeries against `hc-check sierra-casm` at `main` 272443a. In each one, the
forged CASM either does not implement the Sierra or carries code the certificate does not
account for. The forged certificate still claims the edited site, and the checker accepted it.
Under REQ-PROC-6 each one was a soundness incident. The checker now rejects all five, each by
the obligation in the table, and `make test-lean` runs them as regression tests
(`forge.py --check`, which also requires every genuine pair to be accepted). The generated
operators `resplit-params`, `resplit-call-results` and `swap-hint-kind` (`make forge`) cover the
first, second and fourth classes across the corpus.

| Case | Scope | Rejected by | What the forged CASM does |
|---|---|---|---|
| `entry-unknown-size` | complete | OBL-GLUE-ENTRY | `twice(a, p: EcPoint)` returns `2·p.y`, not `2·a`. The parameter cells are re-split; EcPoint had no "claimable size", so the split went unchecked. |
| `call-results-split` | partial (edited statements are certified) | OBL-GLUE-STACK | Results `(felt252, EcPoint, felt252)` are re-split, so `a + r` reads `p.y`. |
| `call-ap-change-complete` | complete | OBL-GLUE-AP | A call's ap change is claimed as 4 when it is 3, so `x + y` reads `foo`'s saved return pc. This is the known `call-ap-change` class, shown here as a real miscompile under a complete certificate. |
| `hint-kind` | partial | OBL-GLUE-HINT | `u128_overflowing_add`'s `TestLessThan` is replaced by a Starknet `SystemCall`, and a second `SystemCall` is added; the checker compared only hint positions. |
| `code-prefix` | complete | OBL-GLUE-INSTANCE (layout) | Three uncertified words (`[ap] = 57005; ret`) are placed before statement 0, and every pc is shifted. |

Genuine inputs:
- `program.sierra.json` and `program.casm.json` were made with `rs/target/release/hc-oracle`
  (cairo-lang 2.22.0), using `compile` then `casm`, from `program.cairo`.
- `cert.json` comes from `hc-oracle cert`. In `hint-kind` and `code-prefix` it comes instead from
  `checker/test/accept/v1-{u128_math,u128_add_call}.json`, with `inputs` removed.

Reproduce:

```
make lean
python3 -I conformance/forgeries/review/forge.py --check checker/.lake/build/bin/hc-check
```

The script exits 1 if any genuine pair is rejected or any forged pair is not rejected by its
obligation. Each case's docstring in `forge.py` gives
the exact word that was edited. The checker's own builder comparison confirms that each edited
word encodes the instruction text written next to it.
