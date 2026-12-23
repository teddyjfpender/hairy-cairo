# Automatic construction and replay

Use `--prove-entry` when the claim must start at a source function and cover every field input. The checker reads the original unit, derives the function's meaning, constructs a finite family of machine executions and checks the return against that meaning. Adding another accepted program takes no Lean edits or hand-authored trace. This is a translation validator for a restricted fragment. The result is always `production: false`.

For both native compilers, use the [whole-unit workflow](product-proofs.md). It also checks proposed optimizations and changes to compiler binaries.

## Try a new function

Run from the repository root after `make setup lean hs rs`. The source entry and numerical Sierra ID are consumer inputs. For this single declaration the native ID is zero.

```sh
set -e
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)" HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
d=$(mktemp -d)
echo 'fn main(x: felt252, y: felt252) -> felt252 { if x == 0 { y * y } else { x - y } }' > "$d/example.cairo"
rs/target/release/hc compile-cairo "$d/example.cairo" --target-cairo 2.22.0 --frontend native \
  --no-gas --require-complete --require-typed -o "$d/s" --casm "$d/c" \
  --cert-v1 "$d/t" --receipt "$d/typed" --require-lir --lir "$d/l" \
  --lir-cert "$d/w" --lir-receipt "$d/placed" \
  --prove-entry main --proof-id 0 --proof-receipt "$d/proof"
"$HC_CHECK" source-prove 2.22.0 "$d/example.cairo" main 0 "$d/s" "$d/c" "$d/t" \
  --lir "$d/l" "$d/w" --no-gas --json | cmp "$d/proof" -
"$HC_CHECK" sierra-casm-prove 2.22.0 0 "$d/s" "$d/c" "$d/t" --no-gas --json
```

The first replay must reproduce the saved receipt byte for byte. The last command demonstrates the separate Sierra-only claim. For a reference lowering, use the reference Sierra, CASM and registry certificate and omit `--lir L W`. Supply the intended ID for that lowering. Debug names carry no authority. Two extensionally identical functions with the same type may satisfy the same specification. Acceptance proves the selected pair agrees, without asserting a unique compilation history.

## What is proved

* `source-prove` returns `all-source-field-inputs`. [FieldProgram.read](../../spec/HairyCairoSpec/Source/FieldProgram.lean) reads all UTF-8 bytes, resolves names and calls, and defines a source expression over the Cairo field. [Infer.derive](../../checker/HairyCairoChecker/Source/Derive.lean) produces a proof that this reader succeeded and that `Preserves` holds. Every valuation of the arguments is admitted, including zero. Branch facts are local to one continuation and absent at the root.
* `sierra-casm-prove` returns `all-admissible-sierra-inputs`. `Infer.sierra` proves `Total` by flattening an arbitrary well-typed input into a valuation and proving regrouping recovers the original values. No source or deployment claim follows.
* Both return `Realizes` for each input. Its construction supplies memory, offset, execution length, machine evidence and a restoring final RET. `Realizes.progress` covers every prefix on the constructed image. `Realizes.termination` obtains Sierra termination and machine correspondence from the existing deterministic semantic gate. `Realizes.sound` quantifies separately over every returning `Automatic.Run`, including other memories and relocations satisfying its premises. It identifies the stack result and restored frame. Arbitrary inconsistent partial memories need not make progress.

### How the rules compose

1. The [automatic registry](automatic-typing.md) checks specialization, argument and result domains, continuation environments and the supported ownership and verification obligations. The backend must be complete and kernel checked. `AllPaths` and `ExecutionTree` supply semantic path coverage and finite evaluation behind `Semantic.Accepted.progress`. They do not supply an assigned CASM memory.
2. [Infer.propose](../../checker/HairyCairoChecker/Source/Infer.lean) decodes CASM, follows AP/FP-relative operands, solves immutable assignments including reversed subtraction, constructs saved links and follows calls and returns. It forks at unresolved zero tests. Joins can be revisited in different branches. Search yields stacks, step counts and a binary cover. The checker accepts no assumed facts or step trace from the producer.
3. `checkCover` splits on an exhaustive field equality at every fork. [SymbolicTrace.verify](../../checker/HairyCairoChecker/Source/SymbolicTrace.lean) checks the actual dispatch, code, frame, range obligations, CPU steps and final return on every leaf. The source interpreter separately reduces the selected branch. Only proved algebraic identities or established equalities can reconcile it with the returned cell. Neither compiler serves as a semantic oracle.
4. The CLI recomputes digests from the captured inputs. Native runs with `--require-lir` also replay the supplied LIR-to-Sierra witness. The source-to-return argument compares meanings directly. There is no theorem about every internal compiler pass. The CLI withholds outputs until the complete receipt matches the selected profile, source, entry, ID, backend and optional LIR artifacts. Receipts are unsigned. Replay them with a trusted build. Lean checks the generic proof-producing definitions at build time and the executable evaluates them on the artifacts.

## Scope and refusal

* Cairo 2.22.0 (supported) and legacy 2.19.6 (outside the release gate, pending removal), one self-contained file, unmetered execution. Supported declarations use `fn`, optional `#[inline(never)]`, scalar `felt252` parameters, one `felt252` result, leading immutable `let` bindings and an expression. Expressions can use canonical unsigned decimal literals below the field modulus, parentheses, addition, subtraction, multiplication, direct calls to earlier helpers and field equality or inequality in `if x == y { a } else { b }` or `if x != y { a } else { b }`. Line comments are allowed. Helpers expand by positional substitution. Unsupported syntax, modules, shadowing and unresolved names fail closed.
* Search requires compatible typed lowering, supported Stone instructions, resolvable pointers, stack allocation and finite control flow. It permits 4,096 visited instructions across the tree. The proposed stack capacity is four times the code word count clamped to 16–16,384. The source token and expression expansion limits are 4,096. These are search limits. They never restrict the quantified inputs.
* Failure to prove a valid program is possible, for example when algebraic simplification is insufficient. The JSON refusal reports function, entry and obligation, with statement and PC when available. Unknown hints, dynamic heap allocation, dictionary protocols, external calls, panic and metered outcomes have no general source construction here. No fallback to sampled execution is permitted.
* [ERC20](token-preservation.md) has additional, separately scoped class and host proofs. These have different entry, memory, ABI, builtin and gas assumptions. No `source-prove` result authorizes deployment.

## Metered derived programs

`source-check-metered` first compares the source with each closed exact-source
file of the release. Only when none matches does it try the generic policy
`Kind.derived` (theorem `Metered.select_derived`: the derived arm never
shadows a closed file, and the selected program is the submitted bytes).

* Fragment (`derived-core/v1`): exactly the field fragment above, read by
  [FieldProgram.readAll](../../spec/HairyCairoSpec/Source/FieldProgram.lean)
  through [Core.read](../../spec/HairyCairoSpec/Source/Core/Program.lean).
  There is no `use` allow-list yet: any `use` line is refused with
  OBL-SRC-SCOPE. Every declaration is an entry, including a closed `main`.
  Declaration `j` must be the `j`-th Sierra function, with field parameters
  and one field result. A reordered, inlined or missing function is refused
  (OBL-SRC-TRANSLATION).
* Metering: the empty gas ledger. Any gas statement or nonempty metadata is
  refused (OBL-SRC-META). AP alignments are taken from the certificate, which
  the kernel checks.
* Proof: for each declaration the checker runs the deterministic cover
  search once and replays it with `Infer.checkExact`. The policy rebuilds the
  image of each input from the same search (`Cover.select`), so every input
  runs through the outer RET on exactly that image with the source result.
  `Derived.Bound` collects this per artifact; `Metered.evidence`,
  `Metered.sound` and `Invocations.sound` apply unchanged.
* Calls: `Derived.calls` searches small argument lists for a caller input
  that reaches each direct call and reads the child arguments at the call.
  This is untrusted. `Invocations.verify` checks every site with
  `DirectCall.verify` against the caller's real execution, and
  `Derived.samples` exercises every declared function.
* Scope: `Kind.required (.derived .felt _) = []`. The felt fragment has no range
  checks and no gas reads, so a backend report with any proof scope fails
  OBL-SRC-SCOPE.
* Controls: `tools/check_derived_source.py` proves the probes in
  `conformance/probes/derived` on both 2.22.0 routes and runs the refusal
  controls. For derived units the closed-kind "source plus newline" control
  is replaced: a whitespace edit is accepted by the checker, but the receipt
  binds the edited digest, so a gate expecting the registered bytes rejects
  it.

No corpus program is in this fragment, so this path does not change any
release row by itself.

## Integer-core programs

When the felt reader refuses a unit, `Metered.select` tries the integer reader
(`Core.Int.read`), and the unit becomes `Kind.derived .int` with source model
`derived-int/v1`. Closed files still come first (`select_derived`).

* Fragment: `felt252`, `i8` to `i128`, `u8` to `u128`, `bool`, tuples and
  `Option`; typed literals; `<`, `<=`, `==` and `!=` on words of one type;
  `if`/`else`, `if let Some(..)`/`else` and exhaustive `match` on an option;
  `overflowing_add`, `overflowing_sub`, `wide_mul`, `into` (to felt252) and
  `try_into` (from felt252); felt252 addition; calls of earlier declarations;
  `let` with a name or a tuple pattern; a felt252 local declared `let mut`, and
  updates `x += e;` of it in the same block, alone or in both branches of an
  `if` or `if let` statement. Every other assignment is refused. A method needs
  its trait imported from `core::num::traits`. A method outside this table, a width
  mismatch or a literal outside its type is refused with OBL-SRC-SCOPE.
* Coverage: `IntDerived.classify` depends on the resolved declaration only. A
  declaration with parameters is covered through `IntPaths`, which has one case
  per operation: signed comparisons, checked sums and differences, `wide_mul`,
  `into`, `try_into` of a felt252 parameter, felt252 addition, literals, tuples,
  `let`, `if` and `match`. These may be composed and nested freely, with any
  literals, up to 256 paths. Any other declaration must be closed and
  straight-line with direct calls of covered declarations. The rest is read but
  refused with OBL-SRC-TRANSLATION. That includes unsigned words, calls inside a
  declaration with parameters, and declarations without a range check.
* Frames: `IntFrames.frame` finds the machine frame of each path by symbolic
  execution of the decoded code. It is untrusted. `IntFrames.recheck` and
  `SymbolicTrace.verify` recheck its conditions, results, instructions and range
  cells.
* Closed caller: `Composite` walks its code and inserts each callee frame, and
  `SymbolicTrace.verify` replays the whole plan. The call plan
  (`IntDerived.sites`) is untrusted and every site is rechecked by
  `Invocations.verify` and `tools/check_direct_calls.lean`.
* Scope: `Kind.required` is computed for each route's Sierra by
  `IntDerived.required`. Theorem `justified_exact` states that these are
  exactly the statements whose libfunc an operation of the declaration names. The
  receipt must equal it. The range evidence itself is the replay.
* Metering: the empty gas ledger, with AP alignments taken from the
  kernel-checked certificate. `ProgramRunner` lists every aligned statement
  whose coordinated change the solver cannot refuse, and
  `tools/check_automatic_coverage.py` requires the installed checker to refuse
  that change at each one, on both routes.
* Controls: `tools/check_int_derived.lean` replays edge inputs of any such
  program. `tools/check_derived_source.py` proves `int_compose`, `int_paths`,
  `int_sums`, `i128_ops` and `sint_ops` on both routes and refuses changed literals, flipped
  comparisons, methods outside the table and width mismatches. `tools/check_int_semantics.lean`
  compares the evaluator with compiled Sierra, including the unsigned
  operations, and checks the reader's refusals.

[The integer source core](source-integer-core.md) lists each refusal with its reason,
and what a larger fragment needs from typing and ownership.

`i128_ops` and `sint_ops` are registered on 2.22.0 only. In `sint_ops` the four
comparison entries have 27 paths each at i8 to i64, `conv` has 16 paths, and `main` is a closed caller of 14 calls.

## Panic and u256 programs: not yet provable

No source proof covers a panicking or u256 program. A paired proof needs the
whole-program Sierra typing first. `Automatic.outputDomains` describes
`PanicResult` in its success form only, and has no domain for the
`(Panic, Array<felt252>)` result of a panic helper. The panic outcome layouts in
[automatic typing](automatic-typing.md) give an `exact-family` receipt,
which leaves the program `conditional`, not `typed`.
`tools/check_derived.py` checks that two panic forms are refused with
`OBL-AUTO-TYPE ... callee return type` on both routes of 2.22.0 (and of
2.19.6 under `--legacy`):
`panic_with_felt252` in the entry, and `assert` in a non-inlined callee.
Each refusal records a missing rule. Neither counts as a proof.

On 2.22.0 all six corpus programs below are refused with `OBL-SRC-SCOPE` by
`hc-check source-check-metered`. Each is also blocked by another category,
so none is registered:

| Program | Blockers outside this category (2.22.0 gate lines) |
|---|---|
| panic_path | incomplete typing; allocation and array ownership of the panic data |
| div_rem | incomplete typing; allocation and array ownership |
| u32_math, u64_math | incomplete typing; allocation and array ownership |
| tuple_struct | incomplete typing; allocation and array ownership |
| u512_divmod | deferred guarantees on both routes; allocation and array ownership on native |

Each also has uncovered invocations. A paired proof clears only the
`function_call` sites, so the other operation IDs still need rules.

The u256 laws (`U128GuaranteeMul`, `U512DivRem`, `U256IsZero`) are not
written. A law is useful only once the checker applies it to an artifact,
and the gate cannot apply them while these blockers remain.

## Reproduce the tests

```sh
make audit-axioms
make test-assurance
make assurance-coverage
make production-preflight
```

The last command evaluates only the 2.22.0 release profile and should block until the outstanding release requirements are proved. No new coverage categories are enabled by these commands. To run an independent held-out seed after building the binaries, use

```sh
python3 -I tools/check_derived.py --hs "$(cd hs && cabal list-bin --offline hc-hs)" --rust rs/target/release/hc --checker checker/.lake/build/bin/hc-check --legacy rs/oracle-219/target/release/hc-oracle-219 --current rs/target/release/hc-oracle --seed 60181 --report build/conform/held-out.json
```

The generator freezes the checker digest before choosing fresh identifiers and constants for four program shapes. They exercise nested calls, stack allocation, branching on a computed difference and branches within branches. Each is compiled on both routes and both versions. With multiplication withheld all four must report the missing rule and a PC. Restoring that one synthesis rule must suffice without changing the programs. Two panic units, one with a panic arm in the entry and one with `assert` in a non-inlined callee, must each be refused at a specific Sierra statement on both routes of each checked profile. These controls record a missing typing rule. It does not count as a proof of panic behavior. The replay tests inject malformed covers, bad entry selection, changed source with stale output, changed branch words and hints. Separate assurance tests cover Cairo #10394, gas mutations, dictionary histories, aliasing and ordered effects.

`build/conform/derived.json` contains the default run's source receipts and resource measurements. `generation_ns` times search. `verification_ns` times automatic typing and cover replay in an already loaded Lean process. `elapsed_ns` and `peak_bytes` measure the separate source checker process via the OS. They exclude compilation. These measurements characterize the generated cases only.

## Migrating fixed-layout proofs

[Construct.run](../../checker/HairyCairoChecker/Source/Construct.lean) generates a sufficient condition for a fixed-length execution in a symbolic memory. The `derive_casm` tactic uses the instruction table to compute addresses and successors, then checks the fetch, decode, liveness and assertions against memory. `derive_ret` checks a restoring step. The field mix, gas reads and retained scalar product use these rules. Their independent arithmetic laws, exact layouts and metered caller arguments remain in place. For scalar constants and narrowing conversions, `derive_assertions` computes the intermediate states and leaves only arithmetic obligations. Both outcomes of each narrowing check and the final stack writes are replayed on the same memory.

Unsigned addition on both layouts, both open address conversions and the four-limb split also use generated instruction obligations. The split shares one verifier rule across four range-check lanes. Explicit block boundaries keep reduction local. Independent range, carry, frame and memory obligations remain checked.

[Invert.expand](../../checker/HairyCairoChecker/Source/Invert.lean) handles the separate question of what **any** returning execution must satisfy. The decimals proof now reduces both word layouts to common constraints using this rule. Stopping expansion preserves the unresolved execution as a premise. It cannot discharge the premise by exhausting fuel.

[Example receipts and timings](automatic-proofs-run.json) record seed 60181. Rebuilding may change the executable digest and timings. The report is evidence for review and is never read by the verifier.
