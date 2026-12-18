# hairy-cairo compiler preview

This unsigned package targets the operating system and architecture recorded
in `manifest.json`. Use it for local evaluation. Keep the executables together
in `bin/`. The Rust driver locates the Haskell front end and back end,
the Lean checker and the optimizers next to itself. Explicit `HC_*` tool
overrides take precedence, so use trusted paths and a clean environment.

## Try the supplied loop

From the unpacked directory, choose a fresh output directory.

```sh
mkdir example-build
bin/hc compile-cairo examples/felt_loop.cairo --no-gas --require-complete \
  -o example-build/loop.sierra.json --casm example-build/loop.casm.json \
  --cert-v1 example-build/loop.cert.json --receipt example-build/receipt.json
bin/hc-check sierra-casm-complete example-build/loop.sierra.json \
  example-build/loop.casm.json example-build/loop.cert.json --no-gas --json
bin/hc optimize examples/felt_loop.cairo --no-gas --require-complete \
  --require-rewrite -o example-build/optimized
bin/hc verify example-build/optimized --against examples/felt_loop.cairo \
  --no-gas --require-complete --require-rewrite
```

The verifier should print the same JSON as the receipt. The optimized
executable is `example-build/optimized/output.casm.json`. Keep the rest
of that directory and the original program for independent replay.

## Scope and dependencies

* The native Cairo front end is experimental. Its output and costs can depart
  from the pinned Cairo 2.22.0 compiler, especially at tight gas budgets.
  For gas-sensitive builds supply versioned Sierra JSON from the pinned
  compiler. Use `bin/hc compile INPUT -o OUTPUT --require-complete --costs TABLE`
  with a trusted local cost table bound to the exact input bytes.
* With the separate, trusted Cairo 2.22.0 `hc-oracle` installed, set
  `HC_ORACLE` to its absolute path and pass `--frontend compare` to
  `compile-cairo`, `optimize` and `verify`. This emits native output only
  on Sierra agreement after concrete declaration renumbering. A mismatch
  or an unavailable front end stops the build.
* A complete receipt covers Sierra to CASM. It retains typing, execution,
  memory and range-check assumptions. See `proof_scopes` for recorded
  dependencies. Use `--reject-external` on strict compilation to refuse
  external contracts such as host diagnostics or System calls. The same
  flag works with `--require-complete` on optimization and replay.
* For metered off-chain optimization use `--preserve-gas --costs TABLE`
  in place of `--no-gas` on both `optimize` and `verify`. This requires
  a complete base proof and allows checked stack and branch compaction. The
  caller supplies trusted costs independently on each invocation. The
  executable CASM lift and source front end have separate trust boundaries.
  Add `--compact-products` on both commands for a distinct off-chain
  bundle that can reduce range-check use while preserving charges. This
  requires a second complete lowering receipt whenever products change.
  Use `--compact-arithmetic` for products and short singleton divisions.
  Both use the supplied metering and require independent replay.
* The upstream oracle, corelib, VM, Scarb, proof generation and deployment
  tools are separate. No protocol approval or external audit is implied.
  Consult the source commit identified by the manifest for setup and tests.

## Integrity

The package is unsigned. Compare its archive digest with an independently
trusted SHA-256 before extraction or execution. The source tree includes
`tools/package_preview.py verify ARCHIVE --sha256 DIGEST`, which checks the
archive and each packaged file without executing the binaries. A checksum
shipped beside a download cannot establish who published it.
