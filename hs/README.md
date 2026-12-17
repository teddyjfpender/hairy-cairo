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
and `SHA`, all available in the local cabal store, so builds run `--offline`.

GHC 9.6.6 on this machine: the Xcode linker (ld-1267) cannot read the Command Line Tools 27 SDK
stubs that GHC's `rts` package points at, so the Makefile sets
`DEVELOPER_DIR=/Library/Developer/CommandLineTools` for Haskell targets on macOS when that
directory exists.

Not installed here: `hlint`, `ormolu`. `make lint` runs them when present and says so when not.

## The M1 compiler

```
hc-hs compile <program.sierra.json> -o <program.casm.json> [--cert <m0.json>] [--cert-v1 <cert.json>]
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
`u{8,16,32,64}_wide_mul`, `u128_guarantee_mul`, `u128_mul_guarantee_verify`, `upcast`,
`downcast` (from integer ranges of at most 2^128 values), `snapshot_take`, `unwrap_non_zero`,
`array_new`, `array_append`. Any other libfunc rejects the program before code is produced,
naming the generic id and its first concrete declaration, e.g.
`unsupported libfunc bitwise (first declared as bitwise)`.

Exercised byte-identically by the eight corpus programs in the subset (`conversions`, `div_rem`,
`felt_arith`, `match_enum`, `panic_path`, `u32_math`, `u64_math`, `u128_math`; the libfunc list
below was recorded for the first six): `felt252_{add,sub,mul,div,is_zero}`,
`store_temp`, `drop`, `dup`, `jump`, `branch_align`, `function_call`, `const_as_immediate`,
`struct_{construct,deconstruct}`, `enum_{init,match}`, `u32_{overflowing_add,overflowing_sub,
wide_mul,is_zero,safe_divmod}`, `u64_{overflowing_add,overflowing_sub,wide_mul}`,
`u128_{overflowing_add,safe_divmod,to_felt252,guarantee_mul,mul_guarantee_verify}`, `downcast`,
`array_{new,append}`. The rest of the subset is implemented from the upstream source but has no
golden program yet (TODO: corpus programs for them before calling them reproduced).

Where it differs from upstream, without changing the bytes of any accepted program:

- **Gas** is outside the subset: `withdraw_gas`, `redeposit_gas`, `get_builtin_costs` and the
  rest are rejected, so the gas wallet upstream threads through annotations is not modelled.
- **Locals** (`alloc_local`, `store_local`, `finalize_locals`) are outside the subset, so the
  frame state is not modelled.
- **Constant segments** (`const_as_box`) are outside the subset, so there is no data tail.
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
