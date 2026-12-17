# rs — Rust implementation

The production compiler (eventually Scarb and language-server compatible) and the upstream oracle.

| Crate | Role | May link upstream? |
|-------|------|--------------------|
| `hc-core` | resource reports, certificate envelope, digests | no |
| `hc-sierra` | Sierra program model and textual reader | no |
| `hc-casm` | instruction model and encoding (mirrors `spec/HairyCairoSpec/Casm`) | no |
| `hc-cli` | `hc`: `sierra-sections`, `decode`, `version` | no |
| `hc-oracle` | wraps cairo-lang `=2.19.6`: Cairo → Sierra, Sierra → CASM, run with resources, libfunc ids | yes |
| `hc-conform` | pin/verify corpus, differential tests, forgery rejection | yes (via `hc-oracle`) |
| `hc-bench` | benchmark harness and scoreboard | yes (via `hc-oracle`) |

The split is enforced by `tools/lint_structure.py`: hairy-cairo's own crates never link the
upstream compiler, so every agreement with it is a real, independent agreement.

```
hc-oracle compile <file.cairo> -o <out.sierra.json> [--text <out.sierra>]
hc-oracle casm <in.sierra.json> -o <out.casm.json>
hc-oracle run <in.sierra.json> [--entry ::main]       # JSON: status, values, steps, holes, builtins
hc-oracle libfuncs                                      # JSON array of generic libfunc ids
```

Upstream is depended on, never vendored. The crates.io packages do not ship `corelib/`;
`make setup` extracts it from the v2.19.6 source archive (SHA-256 pinned in
`hc-oracle/src/corelib.rs` and `tools/fetch_corelib.py`) into `~/.cache/hairy-cairo/`
(override with `HC_CORELIB=<path>/corelib/src`).

Version skew: the installed `scarb` is 2.18.0 (cairo 2.18.0, Sierra 1.8.0); the oracle is the
2.19.6 crates. Scarb is not used by any target.

Pins worth knowing: `serde_json` stays below 1.0.150 because `cairo-vm` 3.2.0 (pulled in by
`cairo-lang-runner`) calls an API that 1.0.157 moved; see the comment in `Cargo.toml`.

Lints: `[workspace.lints]` forbids `unsafe_code` and denies `clippy::all` (pedantic as warnings);
`make lint` runs clippy with `-D warnings` and `cargo fmt --check`.
