# 01 Compatibility

> **Supported target.** Cairo 2.22.0 is the only supported target and the only profile in the
> release gate (`make check`, `make production-preflight`). Cairo 2.19.6 is legacy: it is no longer
> part of the release gate and is pending removal. Its 2.19.6-only checks run only under the opt-in
> `make legacy-2.19.6`. The 2.19.6 inventory below is retained as the legacy profile's record.

## 1.1 Pinned upstream

| Item | Pin | Where |
|------|-----|-------|
| Oracle crates | `cairo-lang-*` **=2.19.6** | cargo dependencies of `rs/hc-oracle`; source cached at `~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/cairo-lang-*-2.19.6` |
| Sierra version emitted by 2.19.6 | 1.9.5 | `cairo-lang-starknet-classes-2.19.6/src/compiler_version.rs`, `current_sierra_version_id()` |
| CairoVM used by the oracle runner | `cairo-vm` 3.2.0, feature `mod_builtin` | `cairo-lang-runner-2.19.6/Cargo.toml` |
| Installed CLI | scarb 2.18.0, cairo 2.18.0, sierra 1.8.0 | `scarb --version` |

**Version skew.** The installed Scarb compiles with cairo 2.18.0 and reports Sierra 1.8.0,
while the oracle crates are 2.19.6 (Sierra 1.9.5). Corpus artifacts are always produced
by `rs/hc-oracle` (2.19.6), never by `scarb build`, so the skew cannot leak into pinned
outputs. Scarb is used only for project scaffolding and for M6 integration tests, where
the skew must be resolved by pinning a Scarb release whose bundled cairo matches the
oracle. Resolving it is tracked as risk R-07 in [14-risks](14-risks.md).

**Build notes.** Recorded while building `rs/` at M0:

- `cargo build --offline` on a fresh lockfile failed because `schemars_derive 1.2.3` (and
  `serde_derive_internals 0.30.0`) were not in the local cache. A probe program pinned
  `schemars` to 1.2.1 offline instead; `rs/` resolved it by fetching the two crates
  once (`cargo fetch`, part of `make setup`). The committed `rs/Cargo.lock` uses
  `schemars 1.2.3`.
- `cairo-vm 3.2.0` (via `cairo-lang-runner`) does not build against `serde_json 1.0.157`;
  `rs/Cargo.toml` constrains `serde_json` to `<1.0.150` (locked at 1.0.149).
- The crates.io packages do not ship `corelib/`. `make setup` (`tools/fetch_corelib.py`)
  downloads the v2.19.6 source archive from GitHub, checks its SHA-256 (pinned in
  `tools/fetch_corelib.py` and `rs/hc-oracle/src/corelib.rs`) and extracts only
  `corelib/` to `~/.cache/hairy-cairo/`, outside the repository. GitHub archive bytes are
  not guaranteed stable; a hash mismatch fails `make setup` loudly.

`rs/Cargo.lock` is committed so builds stay reproducible offline after `make setup`.

**Upgrading the pin** is an ADR-level decision: bump all `cairo-lang-*` crates together,
regenerate the corpus manifests, diff the libfunc list (§1.4), and re-run the full
conformance and forgery suites.

## 1.2 Starknet deployment model (NEEDS-VERIFICATION)

As we understand it, and to be verified against the Starknet protocol documentation and
the sequencer source before anyone relies on it:

- Contracts are declared on Starknet as **Sierra** (contract class), together with a
  `compiled_class_hash` of the CASM the declarer expects.
- The sequencer compiles Sierra → CASM with the **official** compiler version it ships,
  and checks the program uses only libfuncs on an **allowed list**. The upstream code for
  this path is `cairo-lang-starknet-classes-2.19.6/src/casm_contract_class.rs` (it calls
  `compile` with `SierraToCasmConfig { gas_usage_check: true, max_bytecode_size }`,
  line 546) and `allowed_libfuncs.rs`.
- Sierra gas costs charged on chain come from the per-libfunc cost tables in
  `cairo-lang-sierra-gas` (`core_libfunc_cost_base.rs`, `starknet_libfunc_cost_base.rs`),
  not from the CASM actually executed.

Consequences for this project:

1. **Sierra→CASM improvements do not change on-chain execution** unless upstream adopts
   them. They apply where we control the compiler: stwo-cairo proving of Cairo
   executables, bootloader and OS-adjacent programs, and any off-chain proving pipeline.
2. **LIR→Sierra and front-end improvements can affect on-chain cost**, because the
   declared Sierra is ours. They must still use only allowed libfuncs to be declarable.
3. A CASM implementation we emit must never cost more than upstream's gas table says
   (otherwise `gas_usage_check` semantics break); cheaper is fine.

## 1.3 Allowed-libfunc lists in 2.19.6

Measured with
`python3 -I -c 'import json; print(len(json.load(open(F))["allowed_libfuncs"]))'` on the
files in `cairo-lang-starknet-classes-2.19.6/src/allowed_libfuncs_lists/`:

| List | Entries |
|------|---------|
| `all.json` | 282 |
| `audited.json` | 259 |

Every entry of `all.json` is a generic libfunc id of `CoreLibfunc` (set difference empty).
The five core ids not in `all.json` are `cheatcode`, `dummy_function_call`,
`get_available_gas`, `get_unspent_gas`, `print` (test, debug or introspection libfuncs).

## 1.4 Measured upstream facts

All counts below were produced on 2026-12-17 against the cached 2.19.6 sources. `$R`
is `~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f`.

| Fact | Value | Command / source |
|------|-------|------------------|
| Generic libfunc ids (`CoreLibfunc::supported_ids()`) | **287** | A 10-line Rust program depending on `cairo-lang-sierra =2.19.6` printing `CoreLibfunc::supported_ids()`; run with `cargo run --offline`. The same program becomes `hc-oracle libfuncs`. |
| Top-level `CoreLibfunc` families | 51 | variants of `define_libfunc_hierarchy! { pub enum CoreLibfunc ... }` in `$R/cairo-lang-sierra-2.19.6/src/extensions/core.rs` |
| Top-level `CoreType` families | 46 | variants of `CoreType` in the same file |
| Sierra extension module files | 61 | `ls $R/cairo-lang-sierra-2.19.6/src/extensions/modules/{*,*/*}.rs \| grep -v test \| wc -l` |
| Invocation source files | 41 (incl. 3 `mod.rs`) | `find $R/cairo-lang-sierra-to-casm-2.19.6/src/invocations -name '*.rs' ! -name '*test*'` |
| Invocation non-test lines | 8,349 | same `find` piped to `xargs cat \| wc -l` |
| CASM instruction bodies | 8: `AddAp`, `AssertEq`, `QM31AssertEq`, `Call`, `Jnz`, `Jump`, `Ret`, `Blake2sCompress` | `InstructionBody` in `$R/cairo-lang-casm-2.19.6/src/instructions.rs` |
| Hint variants | `CoreHint` 30, `DeprecatedHint` 7, `StarknetHint` 2, `ExternalHint` 4 | enums in `$R/cairo-lang-casm-2.19.6/src/hints/mod.rs`, counted by a top-level-variant parser |
| Cost token types | `Const`, `Step`, `Hole`, `RangeCheck`, `RangeCheck96`, `Pedersen`, `Poseidon`, `Bitwise`, `EcOp`, `AddMod`, `MulMod`, `Blake` | `CostTokenType` in `$R/cairo-lang-sierra-2.19.6/src/extensions/modules/gas.rs` line 175 |
| Default metadata solvers | linear gas solver and linear ap-change solver | `MetadataComputationConfig::default()` in `$R/cairo-lang-sierra-to-casm-2.19.6/src/metadata.rs` |

Sierra statement forms (`GenStatement` in `program.rs`): `Invocation` and `Return`.
Generic arguments (`GenericArg`): `UserType`, `Type`, `Value`, `UserFunc`, `Libfunc`.

## 1.5 Instruction encoding facts used by the spec

From `$R/cairo-lang-casm-2.19.6/src/encoder.rs`: three 16-bit biased offsets
(`OFFSET_BITS = 16`, bias `2^15`) occupy bits 0..47; flags start at bit 48 with
`DST_REG` 0, `OP0_REG` 1, `OP1_IMM` 2, `OP1_FP` 3, `OP1_AP` 4, `RES_ADD` 5, `RES_MUL` 6,
`PC_JUMP_ABS` 7, `PC_JUMP_REL` 8, `PC_JNZ` 9, `AP_ADD` 10, `AP_ADD1` 11, `OPCODE_CALL` 12,
`OPCODE_RET` 13, `OPCODE_ASSERT_EQ` 14, and an opcode extension field at bit 63
(`OpcodeExtension` in `assembler.rs`: `Stone` = 0, `Blake2s` = 1, `Blake2sFinalize` = 2,
`QM31` = 3; encoder lines 119 to 126). An immediate operand occupies
a second word. `HairyCairoSpec.Casm.Encoding` states this layout and proves
`decode ∘ encode = id` on well-formed instructions.

## 1.6 Reference Lean work (read-only)

`/Users/theodorepender/code/starknet/cairo-vm-lean` and
`/Users/theodorepender/code/protocol/cairo-vm-lean` are Apache-2.0 (their `LICENSE`
files), pinned to Lean `v4.23.0-rc2`, and model the Cairo VM against cairo-vm 3.2.0.
We may reuse ideas freely. Copying code requires keeping their notices and recording
the origin in `THIRD_PARTY.md`; prefer re-deriving small definitions so `spec/` stays on
core Lean (ADR 0005).
