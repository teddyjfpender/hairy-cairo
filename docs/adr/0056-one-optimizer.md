# 0056. One optimizer

Accepted for experimental use. It replaces the driver parts of
[0020](0020-checked-builds.md), [0030](0030-checked-superopt.md) and
[0045](0045-repriced-sierra.md). Their rules and checkers stay.

## Context

There were seven programs for CASM (`hc-opt`, `hc-o2`, `hc-power`, `hc-unroll`, `hc-fold`,
`hc-product`, `hc-superopt`), and a command for Sierra with one flag per pass. Each had its own way
to search, to call the checker, to publish files and to stop. Some stopped after a number of seconds,
so a loaded machine could give other code.

## Decision

- One engine in `rs/hc-cli/src/engine` with one search, one certificate and one command,
  `hc optimize`. [Chapter 27](../spec/27-optimizer.md) describes it.
- Rules are rows of data that point to small functions. Rules on CASM stay in Haskell. `hc-opt` offers
  sites and builds candidates and decides nothing.
- Two tables keep off-chain rules apart from rules for contracts.
- `hc optimize --contract` compares with the original by default. `--allow-dearer` turns that off.
- All limits are counts.

The old programs were removed after the engine gave the same instructions on all 132 programs of the
off-chain benchmarks, and the tests of their refusals passed against it.

## Consequences

- Bundles have a new format. Older bundles need the version that wrote them.
- A new rule needs a row, a function and a checker, or the comparison of gas.
- `hc optimize` starts `hc-opt` more often than before. On the 132 programs it took 133 seconds
  where the old programs took 86, on a loaded machine.
- `--sample` and the estimate for contracts decide between versions that are all accepted. A bad
  estimate can lose a saving. It cannot make a refused program pass.
