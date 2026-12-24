# 19 Value ranges and recursion limits

The front end knows more about a program than Sierra types can say: how
large an index can get, that an array is empty, that a branch cannot run or
how often a loop can repeat. `--facts` writes what survives in the emitted
Sierra to a separate file, so that later passes need not search for it.

```sh
hc-hs compile-cairo program.cairo -o program.sierra.json --facts facts.json
hc-hs check-facts program.sierra.json facts.json
```

## 19.1 Trust

**The file is untrusted.** Nobody may rely on a claim because the file states
it. A consumer has two sound options:

* replay the claims it uses with a checker that has a soundness theorem;
* use a claim only as a hint for a proof that is checked independently.

`hc optimize SOURCE --contract` reads the recursion limits in the second way: they say how often a
loop runs in the estimate that ranks versions, and the improvement checker decides without them. No tool
reads the value ranges yet.

No Lean theorem covers `hc-hs check-facts`. The command and the compiler
share their operation rules, so its acceptance is a test and not evidence for
a certificate. The compiler runs the same check before publishing the file.

## 19.2 Format `hc-facts/v1`

| Field | Meaning |
|-------|---------|
| `format` | `hc-facts/v1` |
| `sierra_sha256` | digest of the exact bytes of the Sierra file |
| `entries` | function ids that code outside the program may call with any arguments of their types |
| `functions` | one object for each function that a call from an entry can reach |

A function without an object is claimed to be unreachable. A caller that
starts anywhere else, for example in an internal function, must not use the
file. Each function object holds:

| Field | Holds |
|-------|-------|
| `id` | the function id |
| `params` | one value per parameter, on every call |
| `returns` | one value per result, or `null` if the function never returns |
| `joins` | `{"at": statement, "values": [[variable, value], ...]}`, before each statement with several predecessors |
| `loop` | a limit for direct recursion, or `null` |

A *value* is one of the following. `null` always means that nothing beyond
the type is claimed.

| Form | Meaning |
|------|---------|
| `{"min": a, "max": b}` | an integer in `[a,b]`, with field elements read as `0 .. P-1`. For an array it is the length, for an `IntRange` the number of values left. `max` can be `null` |
| the same with `"from": {"param": i, "path": p, "offset": [l,h]}` | also, the value less the entry value of leaf `p` of parameter `i` lies in `[l,h]` |
| `{"fields": [...]}` | the members of a struct |
| `{"variants": [...]}` | the payload for each enum variant. `"never"` marks a variant that cannot occur |

Snapshots and boxes have the value of their content. A path selects struct
members from the outside in.

Everything else follows from these claims in one forward pass over the
statements, which is why other points of the program are left out.

## 19.3 Loops

Loops are recursive functions in Sierra. A `loop` object
`{"param": i, "path": p, "step": [l,h], "limit": n}` claims that each direct
self call passes a leaf that differs from the current one by between `l` and
`h`, where the interval excludes zero. If the leaf falls and has the lower
bound `a`, an activation that receives `v` has at most `(v-a)/(-h)` nested
self calls below it. The rising case is symmetric. `limit` bounds this number
for all values and is `null` without a finite range, as for the length of an
arbitrary array. Recursion through another function is outside the claim.

## 19.4 Checking

A checker visits the functions once each, in any order:

1. Entry parameters may claim no more than their types.
2. Starting from `params`, apply each operation to the known values. At a
   statement with several predecessors, each of them must establish the
   listed values, and the walk continues from the listed values only.
3. Each call must establish the `params` of its target and may then use its
   `returns`. A branch whose condition contradicts the known values cannot
   run. A call to a function that never returns ends its path.
4. Every reachable return must establish `returns`.
5. Every direct self call must move the leaf as `loop` claims.

These conditions make the claims an invariant of every run that starts in an
entry function. Operations without a rule produce unknown values. A jump
backwards within a function is refused.

`tools/check_front_passes.py` checks the file for every corpus program, alters
a claim and expects a refusal, and compares the values returned by `main`
with their claims.
