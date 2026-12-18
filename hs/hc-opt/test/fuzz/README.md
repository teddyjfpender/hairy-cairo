# O1/O2 differential fuzzer

`o2fuzz.py` generates small Cairo programs with loops (several felt252 accumulators updated in
sequence, affine updates `x = x * c + i`, u32 accumulators with range-checked and overflowing
arithmetic, breaks, calls to helpers, helpers with loops of their own) and compares, for every
`n` of its set, upstream cairo-lang 2.19.6 on the program against upstream on O1's Sierra
(`hc-opt --range on --loop stores`) and upstream's VM on O2's CASM (`hc-o2`). It also runs the
Lean checker's `casm-o2` rule on every O2 output and flags a checker that accepts a miscompile.

* `make check` replays `corpus/` (fixed seeds 0..23, plus pinned bug cases) in `hc-opt-test`
  with the test interpreter: no Rust runner is needed (`test/Fuzz.hs`).
* `make fuzz-o2 [FUZZ_SEEDS=a:b]` builds the runners (`make runners`) and generates new
  programs; the report is `build/o2fuzz.json`. Exit 1 on any miscompile or checker unsoundness.
* `python3 -I hs/hc-opt/test/fuzz/o2fuzz.py --print <seed>` prints one program.
* `--emit-corpus hs/hc-opt/test/fuzz/corpus` writes replay cases (review the diff).

Classes: `ok`, `ok-no-o2-loop` (O2 found no loop to rewrite), `o1-refused`,
`O1-BUG-unlowerable` (upstream rejects O1's Sierra: hc-opt emitted invalid Sierra; loud, not a
miscompile), `MISCOMPILE-O1`, `MISCOMPILE-O2`, `CHECKER-UNSOUND`.

A corpus case whose `expected.json` has `"class": "MISCOMPILE-O2"` pins an open hc-o2 bug: the
replay requires the miscompile to still show and the checker to reject it.

`O2FUZZ_O2_FLAGS` passes extra flags to `hc-o2` (e.g. `"--no-inline --no-range --no-dead-ret"`,
bench/o2's `o2_checked`: the rewrites `hc-check casm-o2` has a rule for).

Pinned cases (integration of r4, `main`):
- `s0110` (O2-CONST on a `break` exit, found on `r4/o2check`): no longer reproduces with
  `r4/o2perf`'s hc-o2; it is an ordinary `ok` case now.
- `s0163`, `s0318`, `s1222`, `s1321`: **open** O2 miscompiles found by the integration run
  against the merged hc-o2. Each needs O2-INLINE and O2-COPY together: with `--no-inline` or
  `--no-mid-copies` alone the output agrees with upstream. `hc-check casm-o2` rejects all four.
- With O2-INLINE on, `hc-check casm-o2` rejects correct output too (it has no INLINE rule); the
  replay then requires the INLINE-off output to be accepted.
