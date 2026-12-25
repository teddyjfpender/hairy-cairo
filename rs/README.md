# rs — Rust implementation

The Rust compiler driver, independent Sierra backend and pinned upstream oracle.

| Crate | Role | May link upstream? |
|-------|------|--------------------|
| `hc-core` | resource reports, certificate envelope, canonical JSON, digests | no |
| `hc-sierra` | Sierra program model: textual section reader, versioned-JSON reader and contract class reader | no |
| `hc-casm` | instruction model and encoding (mirrors `spec/HairyCairoSpec/Casm`); assembly-level instructions, operands and hints with upstream's renderings | no |
| `hc-compile` | Sierra→CASM lowering, gas and AP metadata, structured CASM and `hc-cert/sierra-casm/v1` certificates | no |
| `hc-cli` | `hc` drives `compile-cairo`, `compile`, `optimize`, `verify` and `assemble-ir` | no |
| `hc-oracle` | wraps cairo-lang `=2.22.0`: Cairo → Sierra, Sierra → CASM, run with resources, libfunc ids, the oracle's Sierra→CASM certificate | yes |
| `hc-conform` | pin/verify corpus, staged differential tests, forgery generation and rejection | yes (via `hc-oracle`) |
| `hc-bench` | benchmark harness and scoreboard (`hc-scoreboard/v0`) | yes (via `hc-oracle`) |

The split is enforced by `tools/lint_structure.py`: hairy-cairo's own crates never link the
upstream compiler, so every agreement with it is a real, independent agreement.

```
hc compile <in.sierra.json> -o <out.casm.json> [--cert-v1 <cert.json>]   # exit 3: outside the subset
hc-oracle compile <file.cairo> -o <out.sierra.json> [--text <out.sierra>]
hc-oracle casm <in.sierra.json> -o <out.casm.json>
hc-oracle run <in.sierra.json> [--entry ::main]       # JSON: status, values, steps, holes, builtins
hc-oracle cert <in.sierra.json> -o <out.json> [--draft] # v1 certificate (canonical JSON); --draft: upstream's lowering record
hc-oracle libfuncs                                      # JSON array of generic libfunc ids

hc-conform pin|verify --corpus <dir>
hc-conform differential --corpus <dir> --rust <hc> --haskell <hc-hs> [--checker <hc-check>] --scratch <dir>
hc-conform forge --corpus <dir> --out <recipes dir> [--per-operator N]
hc-conform forgeries --checker <hc-check> --scratch <dir> [--envelopes <dir>]... [--genuine <cert>]...
                     [--recipes <dir> --corpus <dir>]
hc-bench --programs <dir>... --cost-table <table.json> --out <scoreboard.json> [--repeat N]
```

For [complete verification](../docs/reference/commands.md#choose-the-verification-policy), add
`--require-complete` and either `--costs FILE` or `--no-gas`. The driver selects
registry claims, compares both backends, validates any structured output by
reassembly and checks the Lean receipt before publishing. `--receipt FILE`
saves that receipt. `--cert-v1 FILE` and `--gas-meta FILE` keep the evidence
for replay. The driver installs the receipt last. Each rename replaces one
file, so readers should verify the generation's hashes before using it.

The compiler locates trusted tools through explicit `HC_HS`, `HC_CHECK` and
`HC_ORACLE` settings, then sibling executables, then the search path.
Metered compilation uses the cost file supplied by the verifier. The driver
only invokes the oracle for an explicit upstream Cairo front end.

See `conformance/README.md` for the differential stages and PENDING semantics, and
`conformance/forgeries/README.md` for the recipe format.

Upstream is depended on, never vendored. The crates.io packages do not ship `corelib/`;
`make setup` extracts it from the v2.22.0 source archive (SHA-256 pinned in
`hc-oracle/src/corelib.rs` and `tools/fetch_corelib.py`) into `~/.cache/hairy-cairo/`
(override with `HC_CORELIB=<path>/corelib/src`). In the download of `make dist`, `hc-oracle` takes the copy in
`lib/` next to its own directory.

Version skew: the installed `scarb` is 2.18.0 (cairo 2.18.0, Sierra 1.8.0); the oracle is the
2.22.0 crates. Scarb is not used by any target.

Pins worth knowing: `serde_json` stays below 1.0.150 because `cairo-vm` 3.2.0 (pulled in by
`cairo-lang-runner`) calls an API that 1.0.157 moved; see the comment in `Cargo.toml`.

Lints: `[workspace.lints]` forbids `unsafe_code` and denies `clippy::all` (pedantic as warnings);
`make lint` runs clippy with `-D warnings` and `cargo fmt --check`.
