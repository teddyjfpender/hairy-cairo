# hs — Haskell reference implementation

The reference compiler, optimiser and an independent second implementation of every reader and
encoder, so that the Rust side can be differentially tested against it.

| Package | Role |
|---------|------|
| `hc-core` | felts, resource reports; also the `hc-core:test-kit` sublibrary every test-suite uses |
| `hc-sierra` | Sierra program model, versioned-JSON reader, type/libfunc registry for the M1 subset, and the textual section reader (independent of the Rust one) |
| `hc-casm` | instruction model and encoding (mirrors `spec/HairyCairoSpec/Casm`), assembly-level CASM, and a port of upstream's `CasmBuilder` |
| `hc-compile` | Sierra → CASM for the M1 subset, byte-identical to cairo-lang 2.19.6 (below) |
| `hc-cert` | certificate emission: the M0 envelope and the `hc-cert/sierra-casm/v1` certificate `hc-check sierra-casm` validates |
| `hc-opt` | cost model: estimates from measured resources and a cost table |
| `hc-front` | Cairo front end (explicit placeholder) |
| `hc-cli` | `hc-hs`: `compile`, `cert-casm`, `sierra-sections`, `version` |

Every package compiles with `-Wall -Werror` and more (see each `.cabal`'s `common warnings`) and
has a test-suite (`cabal test all`). Dependencies are GHC boot packages plus `aeson`, `QuickCheck`
and `SHA`, pinned in `cabal.project.freeze`. Run `make setup` at the repository root to
prepare the local Cabal store before building with `--offline`.

GHC 9.6.6 on this machine: the Xcode linker (ld-1267) cannot read the Command Line Tools 27 SDK
stubs that GHC's `rts` package points at, so the Makefile sets
`DEVELOPER_DIR=/Library/Developer/CommandLineTools` for Haskell targets on macOS when that
directory exists.

Not installed here: `hlint`, `ormolu`. `make lint` runs them when present and says so when not.

## The M1 compiler

```
hc-hs compile <program.sierra.json> -o <program.casm.json> [--cert <m0.json>] [--cert-v1 <cert.json>]
              [--claims baseline|registry] [--gas-meta <gas-meta.json>]
```

Reads upstream's versioned Sierra JSON (the oracle's `program.sierra.json`) and writes the
oracle's `casm.json` shape. On every program inside the subset every field but `producer` equals
the cairo-lang 2.19.6 oracle's: the bytecode, every instruction's `pc`, `size` and `text` (hint
lines included) and its hints (upstream's Rust `Debug` rendering). The golden test
(`hc-compile` test-suite) checks this for every program in `conformance/corpus/`, and
`make conform` checks the CLI's output file. A program outside the subset exits with status 3
(UNSUPPORTED), naming its first unsupported libfunc; other errors exit 1.

Subset (generic libfunc ids): `felt252_{add,sub,mul,div}`, their `_const` forms,
`felt252_const`, `felt252_is_zero`, `store_temp`, `rename`, `drop`, `dup`, `jump`,
`branch_align`, `{enable,disable,revoke}_ap_tracking`, `function_call`, `const_as_immediate`,
`struct_{construct,deconstruct,snapshot_deconstruct}`, `enum_{init,match,snapshot_match}`,
`u{8,16,32,64,128}_{const,overflowing_add,overflowing_sub,eq,is_zero,safe_divmod,to_felt252}`,
`u{8,16,32,64}_wide_mul`, `u{8,16,32,64}_bitwise`, `bitwise`, `u128_guarantee_mul`,
`u128_mul_guarantee_verify`, `u128s_from_felt252`, `u256_safe_divmod`,
`u512_safe_divmod_by_u256`, `i{8,16,32,64,128}_{const,to_felt252,eq,diff,overflowing_add_impl,
overflowing_sub_impl}`, `i{8,16,32,64}_wide_mul`, `upcast`, `downcast` (from integer ranges of at
most 2^128 values), `bounded_int_{add,sub,mul,trim_min,trim_max,div_rem,constrain}`,
`enum_from_bounded_int`, `bool_not_impl`, `snapshot_take`, `unwrap_non_zero`, `array_{new,append,
pop_front,snapshot_pop_front,snapshot_pop_back,get,len,slice}`, `unbox`, `const_as_box`, `null`,
`nullable_from_box`, `match_nullable`, `bytes31_{to_felt252,try_from_felt252}`, `pedersen`,
`hades_permutation`, `withdraw_gas`, `withdraw_gas_all`, `redeposit_gas`, `get_builtin_costs`,
`alloc_local`, `store_local`, `finalize_locals`. Any other libfunc rejects the program before code
is produced, naming the generic id and its first concrete declaration, e.g.
`unsupported libfunc ec_point_try_new_nz (first declared as ec_point_try_new_nz)`.

Corpus: 42 of the 49 programs compile byte-identically (the golden test checks every one). The
other seven are rejected for the libfunc named in `hc-compile/test/Main.hs`
(`expectedRejections`): circuits, `Felt252Dict`, `ec_*`, `u64_sqrt`, and the keccak and sha256
syscalls. Of the ten `bench/programs`, seven compile byte-identically to the oracle
(`bubble_sort`, `fib_iterative`, `fib_u128`, `pedersen_chain`, `poseidon_chain`, `u256_mulmod`,
`u512_divmod_chain`); `dict_heavy`, `ec_scalar_chain` and `sha256_block` are rejected.

Gas and ap-change metadata (`HairyCairo.Compile.Gas`, `HairyCairo.Compile.ApChange`) port
upstream's `calc_metadata` with the configuration the oracle's `RunnableBuilder` uses (linear
gas and ap-change solvers): pre-cost (builtin tokens) through `compute_costs`, ap changes from
`compute_ap_change` with the pre-cost token usages, post-cost (`Const`) through `compute_costs`
with the ap-change variables, then both merged into per-statement variables and per-function
costs. Only the costs and ap changes of subset libfuncs are tabled
(`core_libfunc_cost_base.rs`, `core_libfunc_ap_change.rs`).

Where it differs from upstream, without changing the bytes of any accepted program:

- The **gas wallet** upstream threads through annotations only double-checks the gas metadata,
  so it is not modelled; nor is the builder's per-libfunc cost validation (an assertion).
- **Circuits** in constant segments are outside the subset (`const_as_box` segments hold plain
  constants only).
- Upstream **panics** (internal invariant failures) are reported as errors.

Upstream sources are cited by path in each module header (`cairo-lang-*-2.19.6` in the cargo
registry); nothing is copied.

Certificates: `--cert` writes the M0 `casm-encoding` envelope (`docs/spec/04-certificates.md`
§4.7) over this compiler's own words; `hc-check` accepts it for every subset program (the
`hc-cert` test-suite runs the `hc-check` executable named by `HC_CHECK`, and reports PENDING
when it is unset). `--cert-v1` writes the `hc-cert/sierra-casm/v1` certificate (§4.2) from this
compilation's own layout, ap changes and references, claiming statements by the rules of §4.2.1.
On every subset program it is byte-identical to the oracle's (`hc-oracle cert`) and accepted by
`hc-check sierra-casm`; `make conform` checks both (`hc-conform differential`, stages
`certificate` and `checked`).

`--claims registry` (default `baseline`) makes `--cert-v1` claim every statement the checker's
registry certifies, not only the §4.2.1 baseline: identities and passthroughs, structs, locals,
and `withdraw_gas` / `redeposit_gas` in their constant-cost form (a statement that charges a
builtin cost token reads upstream's cost table, which the registry does not certify, and stays
`uncertified`). It also writes the entry table (`functions[i].entry_pc`). The checker reads gas
amounts only from upstream's metadata (`hc-oracle gas-meta`), which the verifier passes as
`hc-check --meta`; the certificate never names it (review 3 finding 2). A program the registry
covers entirely gets a `complete` certificate. `hc-oracle cert --claims registry` writes the same
bytes. The baseline stays the default because it is what `hc-conform differential` compares
across the oracle, this compiler and `rs/hc-compile`.

`--gas-meta` writes this compiler's own gas amounts in the `hc-meta/gas/v1` shape. The checker
must be given upstream's (`hc-oracle gas-meta`); this one exists to compare the Haskell gas
solver with upstream's and to let tests run without the oracle.

The `hc-cert` test-suite compiles every supported corpus program with `--claims registry` and
requires `hc-check --meta program.gas-meta.json` to accept it (file mode) with nothing
certifiable left unclaimed except cost-table gas statements. When the checker's registry gains
an entry this fails until both claim tables (`hs/hc-cert`, `rs/hc-oracle/src/certificate/v1.rs`)
adopt it. When `hc-oracle` is built (`HC_ORACLE`, else `rs/target/release/hc-oracle`), it also
requires upstream's gas metadata and the oracle's registry certificate to equal this compiler's
byte for byte.
