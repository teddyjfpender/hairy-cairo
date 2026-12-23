# 0048 Offline Scarb workspace builds

Status: Proposed. Support for 2.19.6 is superseded by [0057](0057-one-cairo-release.md)

## Decision

`hc build` uses the selected Scarb's offline v1 metadata protocol. The
supported provider pairs are Scarb and Cairo 2.19.6, and Scarb and Cairo
2.22.0. The driver checks both versions, the metadata version and the
selected profile before passing the resolved compilation unit to
`hc-hs`. Set `HC_SCARB` or pass `--scarb` to select the executable.
`make setup` installs pinned providers in the private cache.

A workspace manifest selects its members. A member manifest selects
that member by default. `--package`, `--target-name` and `--target-kind`
narrow the selection. Test targets are excluded. The first version
accepts library targets without compiler plugins. It refuses unsupported
units before staging any output. An offline build needs local path
dependencies, cached Git checkouts and accessible registry packages.
Both pinned providers reopen file-registry archives during resolution.
Fetching dependencies and running a plugin host are outside this build
interface.

`--profile` defaults to `dev`. Feature flags are passed explicitly to
metadata and inherited feature environment variables are cleared.
`--locked` checks an existing regular lockfile. The driver locates the
workspace with `--no-deps` and resolves a private copy of its manifests
and Cairo sources, verifies that the lock stays byte-identical, then
rebases metadata paths to the real workspace. The initial implementation
requires the staged tree to contain relative path dependencies.
Without `--locked`, Scarb may refresh the workspace lockfile.

## Output and trust

For each unit the Haskell compiler emits native Lowered blocks, their
witness and Sierra in a single invocation. Rust lowers those Sierra
bytes and writes CASM, registry claims and metering inputs as applicable.
The `hc-project/v1` manifest records the provider, compiler configuration,
package identities, dependency edges, source and lockfile digests, loaded
files, profile, gas and evidence policies, and file hashes. Paths in
private metadata stay out of the manifest. The driver rechecks project
inputs before publishing a new directory. `--verify` reconstructs the
entire directory in private storage and compares the full file set.

For a workspace with a current lockfile and a pinned Scarb on PATH,
a minimal build and replay are

```sh
hc build --target-cairo 2.22.0 --locked -o artifacts
hc build --target-cairo 2.22.0 --locked -o artifacts --verify
```

`--require-complete` requires independent Haskell and Rust production
and a complete Sierra to CASM verdict for every selected unit.
`--require-lir` additionally binds the placed Lowered receipt described
in [0047](0047-placed-lir.md) to that same Sierra. For strict metered
builds supply `--costs DIR` with verifier-authorized
`<package>.<kind>.<target>.costs.json` per unit. If an entry map is
required, provide `--entry-costs DIR` with matching `.entries.json`
files. Replay requires the same flags and independent price authority.
`--reject-external` requests the stricter external-contract policy.
The checker assumptions and trust in the earlier frontend stages remain.

## Evidence and exclusions

[The project test](../../tools/check_project_build.py) creates private
workspaces and denies native access to an oracle and to Scarb build
commands. It compares against a separately built reference, checks
direct and project evidence, alters a dependency, and exercises stale
locks, wrong profiles, substituted receipts and prices. It includes a
local Git dependency with the origin removed and a private file registry.
These controls cover the offline library workflow. Starknet class
packaging, editor diagnostics and installed-toolchain qualification
have separate acceptance criteria.
