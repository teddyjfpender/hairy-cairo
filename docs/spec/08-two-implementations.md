# 08 Two implementations

## 8.1 Roles

| | Haskell (`hs/`) | Rust (`rs/`) |
|-|-----------------|--------------|
| Purpose | Reference compiler; optimiser research; independent certificate producer | Production compiler; Scarb and language-server integration; oracle wrapper; conformance and benchmark harness |
| Packages | `hc-core` (IR types), `hc-sierra` (parse, typecheck), `hc-casm` (encode, emit), `hc-compile` (Sierra→CASM), `hc-cert` (certificate emit), `hc-opt` (optimiser), `hc-front` (Cairo to Sierra), `hc-cli` | `hc-core`, `hc-sierra`, `hc-casm`, `hc-oracle` (wraps cairo-lang 2.22.0: Cairo→Sierra, Sierra→CASM, run with resource counts), `hc-conform` (differential and forgery runner), `hc-bench` (benchmark harness), `hc-cli` |
| Depends on upstream crates | No | `hc-oracle` only; production crates do not link the oracle |
| Executables | `hc-hs` (package `hc-cli`) | `hc` (crate `hc-cli`), `hc-oracle`, `hc-conform`, `hc-bench` |
| Cairo source | The native front end | `hc` starts `hc-hs` for it, so the two do not check each other there |
| Optimisation | Rules for off-chain programs, on CASM and for loops on Sierra (`hc-opt`) | Rules on Sierra for contracts, the search and the certificate. See [chapter 27](27-optimizer.md) |

## 8.2 What "identical" means

On every corpus program and every generated program in the differential suite, for the
same flags:

1. CASM bytes are identical.
2. The hint side table is identical (canonical JSON).
3. Certificates are identical (canonical JSON, §4.1).
4. Diagnostics agree on accept vs reject and on the invariant or obligation id; message
   text may differ.

Non-identity is a bug in one of the two, never "acceptable drift".

## 8.3 How improvements flow

Not by porting code. Through shared, reviewed artefacts:

| Artefact | Location | Consumed by |
|----------|----------|-------------|
| Libfunc implementations and variants | `spec/…/Refine/Libfuncs/` (definition), `libfuncs/<id>/` (metadata) | Both producers emit the same instructions; the checker verifies |
| Operation descriptions | `libfuncs/operations.sierra-ops` | Both producers, each with its own reader and evaluator |
| Rewrite rules | `hs/hc-opt` and `rs/hc-cli/src/engine/` ([chapter 27](27-optimizer.md)) | `hc optimize`, which asks the checker about each result |
| Cost tables | `bench/cost-tables/` | Both optimisers |
| Certificate formats | `docs/spec/04-certificates.md`, `checker/` parsers | Both emitters |

Direction is both ways. Rust → Haskell: production bugs and Scarb-facing requirements
become spec changes and corpus entries. Haskell → Rust: optimiser wins become libfunc
variants, rules and cost tables.

## 8.4 Why two at all

- **Independent producers catch producer bugs before the checker has to.** The checker
  catches unsoundness; it does not catch "both compile the same wrong but sound program".
  Two independent producers that agree byte for byte make that unlikely. The operation
  descriptions are shared, so this does not hold for them; they are compared with upstream
  instead ([ADR 0055](../adr/0055-one-description-per-operation.md)).
- **Haskell is where we search** (algebraic data types, rewriting, property testing);
  **Rust is where users are** (Scarb, the language server, upstream crate ecosystem).
- Maintenance cost is the real risk (R-05 in [14-risks](14-risks.md)). The mitigation is
  that most of the per-libfunc knowledge lives once in Lean and data, not twice in code.
  Whether each producer's per-libfunc code is a mechanical instantiation of the Lean
  definition is UNMEASURED.

## 8.5 Rule for disagreements

The Lean spec decides what is *correct*; the oracle decides what is *compatible*; the
scoreboard decides what is *better*. Neither implementation is the authority over the
other.
