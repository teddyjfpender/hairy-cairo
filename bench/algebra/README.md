# Checked algebraic search

The unmetered `hc-power` stage tries equivalent arithmetic graphs. The Rust optimizer keeps its existing stage order and verifier invocation. To request explicit, byte-bound replay directly, use the same independently selected target for both tools.

```sh
hc-power program.sierra.json original.ir -o optimized.ir --cert proof.json \
  --checker hc-check --target-cairo 2.22.0
hc-check casm-power program.sierra.json original.ir optimized.ir proof.json \
  --target-cairo 2.22.0
```

This envelope binds Sierra, original and resulting structured CASM bytes with SHA-256. The caller must establish the source-to-Sierra and original lowering separately. Sierra lacks a compiler version. The requested profile is bound, never inferred. Without the target flag, bundle compatibility uses the existing structural v1 witness and the enclosing bundle's artifact checks. The two verification commands refuse each other's certificate formats. The checker compares executable operands, layout, live outputs and relocation. The search report is diagnostic and confers no authority.

## Region and cost model

A region consists of fresh AP pushes over felt252 with known previous cells. The input is either the arithmetic subgraph of a powered update, or a single straight-line felt function ending in ret. The latter has no internal caller depending on its AP change. Only arguments in the FP parameter range can be read. The checker constructs each successive symbolic stack cell, refuses missing operands, checks the complete output vector in ABI order and uses `matchesVec_sound` for equality under every assignment. It shares the existing CASM lift, typed execution and return ABI assumptions. This check does not establish full VM refinement by itself.

The producer normalizes sparse polynomials, tries distributed and three deterministic Horner orders with commutative common subexpressions, and scores the emitted instruction graph. Powering also tries grouping the two endpoint terms of D² + 2D, sharing the diagonal sum across symmetric positions. For i ≠ j this term is Dᵢⱼ(2+Dᵢᵢ+Dⱼⱼ). For i = j it is Dᵢᵢ(2+Dᵢᵢ). The implicit affine row is zero.

At most six plans including the incumbent are scored per region. Only a strict step reduction without word growth can win. Ties between improvements favor fewer words and then declaration order. The generic search bounds input length at 1,024, degree at four, each row at 256 terms, each expansion at 1,024 products and all live outputs at 1,024 terms. Search uses no measured timings in selection. A checked unchanged power schedule remains valid. If the pass refuses or replay exceeds 30 seconds, exit 3 leaves existing outputs untouched and the driver can keep the incoming program. Unsupported pointer operations, effects, hints and checked integer operations stay outside scalar search. Metered inputs never enter this pass.

## Reproduction

Run `python3 -I tools/check_algebra.py` with hc-hs, hc-opt, hc-o2, hc-power, hc-check and o2-run available. Set STOCK_POWER to hc-power from 2061690 to add the prior powered implementation. The Makefile runs the differential and rejection suite during conformance. The script compiles native source separately under each profile and uses the same VM runner for both. Each JSONL result records resources in order of input, incumbent and selected output. With no stock executable the loop comparison repeats the input in the second column and marks stock unavailable.

| Case | Input steps | Incumbent | Selected | Words before → after search |
|---|---:|---:|---:|---:|
| Shared factor | 4 | 4 | 3 | 4 → 3 |
| Held-out four-argument polynomial | 8 | 8 | 5 | 9 → 6 |
| Repeated products | 8 | 8 | 5 | 8 → 6 |
| Fibonacci, 1,000 iterations | 3,025 | 568 | 478 | 124 → 117 |
| Felt accumulator, 1,000 iterations | 4,013 | 422 | 372 | 102 → 98 |
| a × b + c | 3 | 3 | retained | unchanged |

Both targets gave the same counts. Each selected program has one memory hole and no builtin uses. The repeated-products example chooses expansion over factoring. The run used GHC 9.6.6 with -O0, the native Lean 4.37.1 checker and o2-run 2.22.0. Input compilation, proposal including mandatory replay, and standalone replay times include process startup. These are reproducibility observations, not production latency estimates. No Stwo measurements or metered savings are claimed.

## Powered frames and cost accounting

The complete Fibonacci program keeps all three live cells, with counter offset −2 and five sparse slots. Its update drops from 43 to 34 pushes per bit. At 1,000 iterations the enclosing function adds 17 steps to both pilot loop totals. The accumulator needs only two live cells after lowering, with counter offset −1 and four sparse slots. Its update drops from 29 to 24 pushes per bit. The earlier three-cell model used 34 and 29. The zero-trip paths tie and no tested count regressed against the prior powered implementation. Powering itself costs more than ordinary iteration on small inputs. The search objective compares schedules within a powered update and does not predict the runtime trip count.

The JSONL records [count, previous steps, selected steps] in per_count for loops. The per-candidate counts refer to a single evaluation of the region. For Fibonacci, additions fell from 19 to 12, products from 14 to 12, data reads from 75 to 55 and writes from 43 to 34. For the accumulator, products stayed at eight while additions fell from 13 to eight. Each field operation has one modular result. Physical reductions inside the VM are implementation-dependent. Reads count repeated source cells separately and exclude immediate words. Writes count fresh AP pushes. The executable mutation suite also exchanges two live outputs with AP-relative offsets adjusted and changes declared code size, each time refreshing the outer digest.
