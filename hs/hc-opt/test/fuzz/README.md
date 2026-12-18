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
