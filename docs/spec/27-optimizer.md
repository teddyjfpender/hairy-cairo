# 27. The optimizer

`hc optimize` is the only optimizer. It has one rule library, one search, one certificate and one
way to compare versions. [ADR 0056](../adr/0056-one-optimizer.md) gives the reasons.

```
program -> rule offers sites -> search asks hc-check about candidates -> versions are priced -> cheapest
```

The rules, the search and the prices are not trusted. A rewrite is kept only if `hc-check` accepts
it, and `hc verify` asks `hc-check` again about a finished bundle without running any rule.

## 27.1 Rules

A rule is a row in [`rules.rs`](../../rs/hc-cli/src/engine/rules.rs). There are two tables, and a
certificate uses one of them.

Rules for contracts are functions on Sierra. The output is ordinary Sierra for the stock 2.22.0 class
compiler. They run in the order of the table.

| Rule | What it does | Own checker | Default |
| --- | --- | --- | --- |
| `front` | [Another version from the front end](../adr/0059-front-versions.md), for a program from Cairo source | no | yes |
| `products` | Wide products in the field where ranges allow it | no | yes |
| `narrow` | Two-limb products with a zero or small limb | `sierra-narrow` | yes |
| `divisions` | [Division by a constant](../adr/0053-constant-divisions.md) | no | yes |
| `hash` | Repeated hash and storage address of a fixed form | `sierra-hash` | no, `reuse` finds more |
| `share` | One store for a shared divisor | `sierra-share` | yes |
| `tail` | Self calls at the end as jumps | `sierra-tail` | no, needs `--allow-dearer` |
| `inline` | Straight-line functions with one call | `sierra-inline` | no |
| `branches` | Functions with branches and one call | `sierra-branches` | no |
| `reuse` | [Equal hashes and addresses once](../adr/0054-reuse-hashes.md) | no | yes |
| `known` | [Operations on constants](../optimization-lab.md) | no | yes |
| `again` | [Repeated checked operations](../optimization-lab.md) | no | yes |
| `joins` | [A copy of the code after a join for each way into it](../adr/0058-joins.md) | no | yes |
| `refund` | [Gas that a branch did not use](../adr/0052-refund-branches.md) | no | yes |

After the rules, a step without a name of its own orders the blocks so that jumps fall through
(`sierra-traces`).

Off-chain rules are pure functions of `hc-opt` on CASM. Their results cannot be deployed, since the
network compiles contracts from Sierra.

| Rule | What it does | Checker |
| --- | --- | --- |
| `fold` | [Loops with a closed form](../adr/0023-guarded-integer-folds.md), [sorting](../adr/0031-sorting.md), [transfers](../adr/0033-private-transfers.md) | `casm-fold` |
| `product` | [Products with a small constant](../adr/0024-narrow-product.md) | `casm-product` |
| `loop` | Self calls at the end as jumps, on Sierra (O1) | `o1-loop` |
| `o2` | Frames of hot loops ([design note, history](07-optimiser.o2-addendum.md)) | `casm-o2` |
| `power` | Several steps of an affine loop at once | `casm-power` |
| `unroll` | Loops around hash builtins | `casm-unroll` |
| `superopt` | [Shorter sequences in loops](../adr/0030-checked-superopt.md) | `casm-superopt` |
| `compact` | Joined stack reservations, also for [metered code](../adr/0042-metered-compaction.md) | `casm-superopt` |

`fold` and `product` end the sequence. `hc-opt rules` prints this list, `hc-opt offer RULE` the
sites in a program and `hc-opt make RULE` a candidate, all unchecked. `hc-opt` has one more rule,
`range`, which no checker covers. `hc optimize` never uses it.

`--rules` takes names from the table that fits the mode, or `none`.

`known` and `again` are patterns in [`library.rules`](../../rs/hc-cli/src/engine/library.rules).
`--pattern FILE` adds rules in the same language, before `refund`. They need the comparison of gas, so
they cannot be used with `--allow-dearer`. [The optimization lab](../optimization-lab.md) tests them.

### Calls on constants

`hc-opt known-calls OLD -o NEW` is a separate step and no rule of `hc optimize` yet. It reads Sierra and
writes Sierra. It follows constants through each function, up to where paths with different values meet. If a
call gets only constants and builtin cursors, it runs the callee on them. The callee may call other
functions. It must not take gas, ask the host, or use an operation that the module `HairyCairo.Opt.Known` does not know. The
call then becomes the constants that it returns.

Nothing trusts this step. Run it before `hc optimize`, and check the last class against the original one with
`hc certify NEW --original OLD` ([guide](../guide/optimize.md#calls-on-constants)). `hc verify` is not enough here,
because its original is the program after this step. `tools/check_known_calls.py` changes each new constant and
the variant of each result, and requires a refusal.

### Entry points as one tree

`hc-opt unfold OLD --signatures FILE --costs FILE -o NEW` is a separate step too
([ADR 0081](../adr/0081-unfold-entry-points.md)). It rewrites each entry point that no other function calls. The two files
come from `hc-oracle signatures` and `hc-oracle gas-costs`. It opens all calls, follows each path with what it knows
there, and writes the operations that are left. `--only` takes a list of function ids. A function stays as it is if it has a
loop, needs an operation that moves the stack by an unknown amount, or gets more than 6,000 operations.

Nothing trusts this step. `tools/unfold_class.py` runs it on a class file and keeps the functions that
`hc-check sierra-improves` accepts together. `tools/check_unfold.py` does that with the pinned ERC20 of OpenZeppelin, runs its
recorded calls with both classes, then changes the new program in one place at a time and requires a refusal.
[Section 25.7](25-improvement.md#257-what-is-left-in-a-token-call) has the measurements.

## 27.2 Search

[`search.rs`](../../rs/hc-cli/src/engine/search.rs) is the same for all rules. It starts from the
original program and tries all sites together. If the checker refuses, it splits the set, so one bad
site does not cost the others. A site can have several variants, tried from the best one. The
original stays the result if nothing is accepted.

Every limit is a number of candidates, such as 32 checks for `refund`. No limit is a time, so equal
inputs give equal results on a slow machine too. If a limit is reached, the sites that are left are
counted on standard error.

For contracts each candidate is compared with the *original* program, not with the last version. A
site that can cost more gas on some path is therefore refused, whatever other sites save.

## 27.3 Prices

A rule can be sound and still not help, so the engine keeps every version and picks one.

- For contracts, the pinned 2.22.0 compiler and its gas solver give the charges and the length of
  the CASM. The price is the sum of the solved charges, each times an estimate of how often it runs.
  Fewer words decide a tie. This is a rank and not a measurement. The report calls it `estimated_gas`.
  With `--allow-dearer` the last version is kept without a comparison.
- Off-chain, `--sample ARGS` runs each version on the official VM and takes the one with the fewest
  steps. All versions have to return the same values. Without a sample the last version is kept.

## 27.4 Certificate

A bundle holds the programs, one witness for each step and `optimization.cert.json` in the format
`hc-cert/optimization/v1`:

| Field | Content |
| --- | --- |
| `group` | `contract`, `offchain` or `metered` |
| `target` | The version of Cairo |
| `source` | `sierra` and `program` at the start |
| `steps` | `rule`, `checker`, `old`, `new`, `witness`, and `sierra` if the step rewrote it |
| `result` | The program at the end |

Each file is named with its SHA-256. `hc-check optimization CERT` requires that each step starts with
the output of the one before and runs the checker of each step. A step whose checker is
`comparison` has none of its own. It is accepted only for contracts and only with
`--costs OLD NEW`, which compares the last program with the first one.

`HairyCairoChecker.Optimization.check_improves` proves that such an acceptance contains an accepted
run of the improvement checker on these two programs, so
[the theorem of chapter 25](25-improvement.md) applies. It is stated only for the comparison. What
the other steps show is stated by their own checkers, some of which match a fixed shape and have no
semantic theorem. The lowering to CASM is not part of the certificate.

`hc-check` marks this in the second line of its output, which is JSON, and `hc optimize` copies it into
its report. Each entry of `steps` has these fields:

| Field | Content |
| --- | --- |
| `rule`, `checker` | As in the certificate |
| `theorem` | `null` for each step today: no theorem starts from the acceptance of a step |
| `core` | A theorem about the main check inside that checker, or `null`. The reader around it is trusted |

`core` is set for `o1-loop`, `casm-o2` (both `checkLoop_sound`) and `casm-power` (`power_sound`).
For contracts the report has `never_dearer` next to `steps`. It names the theorem for the whole chain, its
entry points and where the claim ends ([chapter 25](25-improvement.md)).

## 27.5 Refusals

`hc optimize` writes nothing if it fails. It fails, and does not fall back to the original, if
`hc-check` exits without a verdict about the file that it was asked about. `--require-rewrite` also
fails if nothing was accepted. `hc verify` refuses extra or missing files, another version of Cairo,
other prices, a rule outside `--rules`, and a bundle whose source differs from the trusted one.
[`check_engine.py`](../../tools/check_engine.py) tests these cases for both groups.
