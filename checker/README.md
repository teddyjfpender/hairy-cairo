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
| `HairyCairoChecker/SierraCasm/Kernel` | the entry table check, the soundness kernel (Bool re-checks of `Annot.Valid` over the glue's environments), `check`, and `kernelC` (calls), and the theorems `check_sound : CheckSound` and `check_sound_callFree` |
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
- `test/accept/v1-callfree-complete.json`: a complete certificate for `test/fixtures/callfree/`
  (call-free; felt252 arithmetic, `u32_overflowing_sub` with both branches, `struct_construct`),
  on which the soundness kernel runs. `test/reject/v1-entry-pc-{wrong,missing}.json` break its
  entry table.
- `test/accept/v1-<program>-claimed.json`: producer certificates for corpus programs rewritten by
  `test/claim_registry.py` to claim the statements the registry gained (locals, structs, gas,
  identities); `test/reject/v1-withdraw-gas-refs.json` and `v1-alloc-local-slot.json` forge one
  claim each.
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

## Entry table (M1-5)

The CASM artifact has no entry table, so the certificate carries one: each `functions[i]` may
give `entry_pc`, the pc of function `i`'s entry. The checker rejects (OBL-GLUE-ENTRY) any given
`entry_pc` that is not the pc of the function's entry statement, and, for every `complete`
certificate (with or without calls), a missing one (`check_entries`, `entries_given`), so the
soundness statements quantify over every function (review2 finding 5). The table is bound to
the certificate's own pcs only: binding it to a deployed class's entry-point table is open.

## Upstream gas metadata (`--meta`)

`hc-check sierra-casm <sierra> <casm> <cert> --meta <gas-meta.json>` (or
`hc-check --meta <gas-meta.json> <cert.json>...` in certificate-file mode) gives the checker upstream's gas amount for every `withdraw_gas` and
`redeposit_gas` statement (`hc-meta/gas/v1`, written by `hc-oracle gas-meta` from upstream's
gas solver). These amounts change what the statements *mean*, so they are never read from the
code or the certificate: the builder emits the code for the metadata's amount and byte
equality rejects any other (review2 finding 1). Without `--meta` the gas libfuncs are not
certifiable and a claim of one is rejected (OBL-LF-COST). The metadata is trusted input, like
the Sierra program: nothing checks it against a cost model yet (OBL-LF-COST / OBL-GLUE-GAS).

Only the verifier supplies the metadata. A certificate that names one (`inputs.meta`) is rejected:
before review 3 (finding 2) the checker read it from there, so a certificate could pick the
semantics of its own gas statements (`checker/test/reject/v1-inputs-meta.json`,
`conformance/forgeries/review3/run.py` A). Every v1 verdict ends with the metadata file used
and its row count. Open: the metadata is not bound to the Sierra program by a digest, and the
verdict does not print a sha256 of it (no SHA-256 in the checker yet).

OBL-GLUE-FRAME: every certified `alloc_local` must lie inside the cells its function's
`finalize_locals` reserves, without overlapping another, and every `alloc_local` and
`finalize_locals` of such a function must be certified (review2 finding 3).

## Soundness

`check_sound : CheckSound` (`SierraCasm/Kernel.lean`; axioms: `propext`, `Classical.choice`,
`Quot.sound`): if `check` accepts a `complete` certificate, then for every function `f` with table
entry `e`, every entry state with `ap = fp` and arguments of `f`'s parameter sizes laid out at
`[fp - n - 2] .. [fp - 3]`, every run of the loaded code from `base + e` that stays in the code
and ends when a `return` executes in `f`'s own frame (`fp` back at the entry's; callees' `ret`s
run in deeper frames) is matched by a Sierra execution of `f`, callees included (`Returns.call`),
returning exactly the values at `[ap - m] .. [ap - 1]`, or by one that reaches an ill-typed
invocation. Recursion is covered: the induction is on the run's length, and a callee's run is a
strict part of its caller's. Hypotheses: memory total; code below `2^64`; `ap < 2^64` and the
range-check hypothesis at every state the run visits. For such certificates `check` runs
`kernelC` after the glue (`OBL-SOUND` if it disagrees) and the summary says "check_sound
applies"; the glue is then not trusted. `check_sound_callFree` is the earlier call-free form
(runs that stop at the first `ret`), kept proved.

The call kernel needs per-statement frame facts (`Frm`: the returned values' cell counts, the
function's `ap` change if known, `ap - fp` if known). `frmsOf` computes them by unverified code;
only their check (`stmtOkCB`) is proved, so a wrong computation can only cause a rejection.
After a call, `ap`-based references survive shifted by `2 + d` when the callee's `ap` change `d`
is known, and are dropped otherwise (`Env.keepAcross`).

Both statements are about `meaning p md`: the Sierra semantics of the program `p` under
upstream's metadata `md` (the gas amounts), an explicit input and so a hypothesis. Nothing the
compiler under check writes changes it (`Sierra.implFor_sem`, `meaning_of_instAt`): the layout
amounts it supplies (`align`, a local's slot, the locals frame size) change no statement's
meaning (review2 finding 2).

Partial certificates: the registry's newer entries (locals, structs, gas, identities) are not in
the producers' claim tables yet; a `partial` certificate may leave such a statement
`uncertified`, and the summary counts these as "certifiable, left unclaimed".

Not checked yet: gas and cost claims (F-COST; the gas amounts are upstream's metadata, trusted,
not re-derived), the sizes of values `return` hands back, canonical JSON,
and the whole-program composition theorem for programs with calls (`check_sound`, REQ-SND-1):
until it is proved the glue in `SierraCasm/Glue.lean` is part of the trusted base.
