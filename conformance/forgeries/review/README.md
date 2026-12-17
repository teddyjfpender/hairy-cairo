# Review counterexamples (M1 adversarial review)

These are accepted forgeries against `hc-check sierra-casm` at `main` 272443a. In each one, the
forged CASM either does not implement the Sierra or carries code the certificate does not
account for. The forged certificate still claims the edited site, and the checker accepts it.
Under REQ-PROC-6 each one is a soundness incident, so it stays here until the checker rejects it.
When that happens, fold it into the main forgery suite.

| Case | Scope | Obligation | What the forged CASM does |
|---|---|---|---|
| `entry-unknown-size` | complete | OBL-GLUE-ENTRY | `twice(a, p: EcPoint)` returns `2·p.y`, not `2·a`. The parameter cells are re-split because EcPoint has no claimable size. |
| `call-results-split` | partial (edited statements are certified) | OBL-GLUE-STACK | Results `(felt252, EcPoint, felt252)` are re-split, so `a + r` reads `p.y`. |
| `call-ap-change-complete` | complete | OBL-GLUE-AP | A call's ap change is claimed as 4 when it is 3, so `x + y` reads `foo`'s saved return pc. This is the known `call-ap-change` class, shown here as a real miscompile under a complete certificate. |
| `hint-kind` | partial | OBL-GLUE-HINT | `u128_overflowing_add`'s `TestLessThan` is replaced by a Starknet `SystemCall`, and a second `SystemCall` is added. Only hint positions are checked. |
| `code-prefix` | complete | OBL-GLUE-INSTANCE / layout | Three uncertified words (`[ap] = 57005; ret`) are placed before statement 0, and every pc is shifted. |

Genuine inputs:
- `program.sierra.json` and `program.casm.json` were made with `rs/target/release/hc-oracle`
  (cairo-lang 2.19.6), using `compile` then `casm`, from `program.cairo`.
- `cert.json` comes from `hc-oracle cert`. In `hint-kind` and `code-prefix` it comes instead from
  `checker/test/accept/v1-{u128_math,u128_add_call}.json`, with `inputs` removed.

Reproduce:

```
make lean
python3 -I conformance/forgeries/review/forge.py --check checker/.lake/build/bin/hc-check
```

The script exits 1 while any forged pair is accepted. Each case's docstring in `forge.py` gives
the exact word that was edited. The checker's own builder comparison confirms that each edited
word encodes the instruction text written next to it.
