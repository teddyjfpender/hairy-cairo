# What a direct call means

No local rule covers a `function_call`. The release gate accepts one in two cases only: the whole
program has a paired source proof ([call-ready-programs.md](call-ready-programs.md)), or the callee is
[proved to return](#calls-that-count). This page defines the two general statements about a call of an
accepted artifact and compares them with the claim of a covered local operation.

| Claim | It holds for | Does the gate count it? |
| --- | --- | --- |
| `hc-call/returned/v1`: IF the call returns, the caller has the callee's own results | Every direct call of an accepted artifact | No. An extra view, off by default, shows it. |
| `hc-call/terminating/v1`: every Sierra execution of the callee ends in a return, and none is ill-typed | The calls of a program that a typing policy accepts | Yes, by default |

A counted call never says that the program matches its Cairo source. The line `missing paired source
proof` of its program stays open.

| Module | Contents |
| --- | --- |
| [Refine/CallSite](../../spec/HairyCairoSpec/Refine/CallSite.lean) | The statement and its proof for any valid annotation |
| [SierraCasm/CallSites](../../checker/HairyCairoChecker/SierraCasm/CallSites.lean) | The same for an artifact that `check` accepts, and the replay of an observed call |
| [SierraCasm/CallReceipt](../../checker/HairyCairoChecker/SierraCasm/CallReceipt.lean) | The receipt field, with evidence for each listed call |
| [SierraCasm/CallCounted](../../checker/HairyCairoChecker/SierraCasm/CallCounted.lean) | The stronger claim for calls that are proved to return, and its receipt field |
| [SierraCasm/CallControls](../../checker/HairyCairoChecker/SierraCasm/CallControls.lean) | A program for which every premise holds, and the counterexamples |

## The statement

A *window* (`Annot.Window`) is one executed call: the `call` step from the statement, the callee's run
with everything it calls, and the `ret` that the callee executes in its own frame.

> Take an accepted artifact and a `function_call` statement whose declaration names `f`. Take any memory
> that holds the code, and any state at that statement whose stack top holds cells of `f`'s parameter
> sizes. If a window starts there, then `f`'s own Sierra body returns some values on those cells, and
> the caller resumes with exactly these values. Or `f`'s body has an ill-typed execution on them.

This is `Evidence.returned`. `Annot.Answers` lists what the caller gets:

| Fact | Field |
| --- | --- |
| The callee starts at the entry of `f`, in a frame two cells above the caller's stack | `Linked.landed`, `Linked.opened` |
| Those two cells hold the caller's frame pointer and the return address | `Linked.saved` |
| The caller resumes at the next statement, in its own frame | `Linked.next`, `Linked.frame` |
| The results are the top cells of the stack, in order, with the kernel's cell counts | `Delivered.shape`, `Delivered.cells` |
| `ap` is at least two cells higher, and higher by the claimed amount if one is claimed | `Delivered.above`, `Delivered.exactAp` |
| Every caller variable that the compiler still tracks keeps its value, and the results are bound | `Delivered.resume` |

The control facts (`Linked`) hold in both alternatives. The `Delivered` facts hold in the first only.
The caller's other cells and the code cannot change, because one memory serves the whole run.

`Evidence.received` starts from the caller's variables: if the tracked references are right at the call,
they supply the arguments. `Annot.Delivered.compose` joins the call with any continuation into a Sierra
execution of the caller.

## Premises

| Premise | Where it is discharged |
| --- | --- |
| The checker accepted the artifact with a complete certificate | `Evidence.accepted` |
| The gas amounts are the solver's | The caller of `check`. Another amount is another Sierra meaning. |
| The code is in memory, below `2^64`, and memory is total | Loading |
| `ap` stays below `2^64` in the callee's run | `Annot.Bounds.ap` |
| The caller's frame pointer is below `2^64` | `Annot.Window.frame`, the published premise `caller-frame-below-2^64` |
| The range-check cells that the callee reads were checked by the builtin | `Annot.Bounds.rc`. This is the existing `range_check` obligation, limited to the callee's run. |
| The callee returns, and its run stays in the code until then | The window itself |
| No ill-typed execution | Only a typing policy excludes it (`Evidence.typed`) |

The relations of the operations inside the callee are those of the registry. An operation with an indexed
obligation, such as a syscall or a dictionary, has its usual meaning inside the callee, and the obligation
stays open at its own statement. No new assumption is added.

## Compared with a covered local operation

| | Covered local row | This statement for a call |
| --- | --- | --- |
| Subject | One declaration at one statement | One statement, its callee and everything the callee calls |
| Meaning | A reviewed reading of the operation, independent of the compiler | The Sierra body of the callee. Nothing outside the program says what it should compute. |
| Existence | An execution is constructed for every admissible input | **None.** A call without a return satisfies the statement. |
| Place | A standalone frame. Composition is a separate goal. | Any state at this statement in the real code |
| Typing | The domain is part of the rule | Open unless a typing policy accepts the program |

The third row is the reason for a separate name, `hc-call/returned/v1`. This claim alone never counts.

`Row.covered` promises an execution, and no static check gives one for a call in general:
`endless_valid` is a valid annotation whose call never returns.

## Cases

**Recursion and mutual recursion.** The callee may be the caller, or reach it through others. A window is
a finite run and nested calls are shorter runs inside it, so the proof is by the length of the run. It
needs no order of the functions and no bound on the depth. A recursive function usually has an unknown
`ap` change. Then `exactAp` is empty and only references without `ap` survive, as in the compiler.

**A call that never returns.** The statement says nothing about it. `endless_noWindow` proves for
`f() { f() }` and for a pair of functions that call each other that no window exists on any memory.
`endless_runs` proves that the first one really runs for any number of steps.

**A call that panics.** A Cairo panic is an ordinary return with the panic variant of `PanicResult`. The
statement covers it, and `Evidence.typed` gives the typed outcome, which is a panic or a value. An empty
gas counter is a panic too: `withdraw_gas` takes its other branch. An `unsafe_panic` never returns, so
there is no window.

**Refused types.** If no typing policy accepts the program, the second alternative remains. It cannot be
dropped: `refused_claim` is a valid annotation with a returned call where the callee has no Sierra result.

**Source.** Nothing here relates the call to Cairo source. A front end that calls the wrong function
produces a program for which every statement on this page holds.

**Other call operations.** `coupon_call` and `dummy_function_call` have the same code, and
`Annot.ValidC.callSite` holds for them. `Evidence` admits `function_call` only.

## Calls that count

On 2026-12-22 the owner decided that a direct call may count only where a typing failure is ruled out. The
implementation is stricter: the callee must also be proved to return. `CallCounted.Evidence` has three
parts, which the checker decides for each call:

| Part | Meaning |
| --- | --- |
| `policy` | `Semantic.check` accepts the whole program, by `unique-raw` or `exact-family` |
| `plain` | The strict Sierra semantics reads the statement as this call |
| `arity` | The typed outcomes have one value for each result variable of the call |

These theorems follow:

| Theorem | Statement |
| --- | --- |
| `Evidence.sound` | Legal arguments exist. On all of them, in every context, no execution of the callee is stuck, ill-typed or endless, a return exists, and the returns are exactly the forms of one typed outcome. |
| `Evidence.reached` | The same for each call that an execution of any declared function reaches from legal arguments, without a premise about the values passed. The caller continues after the call with executions that end too. |
| `Evidence.machine` | A CASM run of the call that returns delivers this outcome to the caller. |

**What it still does not say.**

- **No machine run is constructed.** A covered local operation has a CASM execution in a standalone frame. A
  counted call has a Sierra execution. That its CASM run exists and returns stays a premise.
- **The outcome can leave an address free.** Under `exact-family`, the address of a panic payload is not
  determined. Only the typing line of the program reports this, and it stays open by default.
- **No relation to the Cairo source.** A front end that calls the wrong function passes. This is the
  paired source proof, which stays open for every such program.
- **Open obligations inside the callee stay open** at their own statements.

**What does not count.** A program that both typing policies refuse, also when it has the weakest level
`safe-typed-returns`: that level rules out a typing failure but does not prove a return. A call of a paired
program is not counted a second time. No option of the gate changes which calls count, and counting uses no
trusted contract.

The gate prints the counted calls in every run, one line for each program route, with the number of calls
that stay open. The summary file has them under `direct_calls`.

## The receipt fields

The operation report of `hc-check sierra-casm-math-report` has a field `returned_calls`, for reference and
native artifacts alike:

| Key | Content |
| --- | --- |
| `claim`, `theorem` | `hc-call/returned/v1` and `CallReceipt.Receipt.returned` |
| `sites` | `[statement, entry of the callee]` for each call with evidence |
| `unresolved` | Direct calls without evidence. `Receipt.complete` proves that no call is missing from both lists. |
| `premises` | What a user of the claim must establish about the run. The gas amounts are those of the bound metadata. |
| `ill_typed`, `typing`, `typed_theorem` | `possible`, or excluded for admissible arguments by the named typing policy |
| `termination`, `machine_existence`, `source_preservation` | Always `false` |

The second field, `counted_calls`, is separate:

| Key | Content |
| --- | --- |
| `claim`, `status` | `hc-call/terminating/v1`, and `proved-to-return` or `open` |
| `sites` | The listed calls with `CallCounted.Evidence`. Empty without a typing policy. |
| `typing` | The policy that accepts the program: `unique-raw`, `exact-family` or none |
| `theorem`, `reached_theorem`, `machine_theorem` | `Evidence.sound`, `Evidence.reached`, `Evidence.machine`, or none |
| `premises` | Arguments of the declared types and the gas amounts of the bound metadata |
| `machine_premises` | What the statement about a CASM run needs in addition. The first one is that the run returns. |
| `termination` | `every-sierra-execution-of-the-callee`, or none |
| `machine_existence`, `source_preservation` | Always `false` |

The rows of the report do not change: a `function_call` still has no rule there. The coverage tools derive
the calls again from the Sierra bytes and refuse a field that differs in any key, with or without the view.
The typing policy of both fields must equal the one in the semantic receipt of the same artifact, which
comes from a separate run of the checker. `COUNTED_CALLS` in
[tools/check_automatic_coverage.py](../../tools/check_automatic_coverage.py) pins the number of counted
calls for each program and route, so a lost or a new one needs a review.

## The view

```
python3 -I tools/check_release_coverage.py <coverage.json> <hc-check> --show-returned-calls
python3 -I tools/call_ready.py <coverage.json> <hc-check> --output <file> --show-returned-calls
```

The view covers the calls that the gate does not count. [tools/returned_calls.py](../../tools/returned_calls.py)
computes it from the gate's own lines. The gate prints it before its verdict. The open lines and the exit
status are the same with and without the option, and no other option turns it on. The second command adds the ranking of the remaining blockers. In this view the
blockers are the same, because the missing source proof of each program stays, and only their order changes.
`tools/obligation_frontier.py` takes the same option. It removes the listed calls from its own structured
gaps, requires the resulting lines to equal the open lines of the view, and prints the new ranking apart
from the default one.

## Controls

`CallControls` also separates the two claims. `good_ends` proves the stronger claim for the call of the
example. `endless_not_ends` refutes it for calls that satisfy the weaker claim and never return, and
`refused_not_ends` for a call whose callee has no Sierra return although the machine returns.

The program in `CallControls` passes an argument, keeps a value across the call and uses the result.
`good_claim` shows that all premises hold together on real encoded instructions. Each variant below has a
returned call on the machine and violates the conclusion (`variants_invalid`: none has a valid annotation).

| Variant | What goes wrong | Theorem |
| --- | --- | --- |
| The Sierra call names another function | The caller holds 7, the named function returns 8 | `wrongCallee_fails` |
| The callee's code expects one more argument cell | It computes with the caller's return address | `wrongFrame_fails` |
| The callee claims to grow the stack by two cells and grows it by one | `ap` differs from the claim | `wrongGrowth_fails` |
| The result is looked up one cell too low | The caller reads the call's return address | `wrongResult_fails` |

`tools/check_call_sites.py` applies the statement to compiled programs. It resolves the evidence at every
`function_call`, then replays executions of `recursion_fib`, `mutual_recursion` and `u32_math` with nested
calls and an exhausted gas counter. For each replayed call Lean constructs every premise
(`Evidence.seen`). These instances are evaluated by Lean's interpreter and are not kernel-checked, because
the kernel cannot compute the hash maps of the backend checker. The controls change the call target, the
result reference and the claimed `ap` change in the artifact, and the step count, registers and saved
cells in the run. Each change is refused. With `--all`, the evidence resolves at all 993
`function_call` statements of the 100 reference programs for 2.22.0. That says each call has a declared
callee in an accepted artifact. It does not say that any of them returns.

With `--checker`, `--hs` and `--rust`, the same tool runs the installed checker on both routes of these three
programs. For every call it changes the target word, the implementation, the `ap` change and the result
cells, and where possible the named callee. The checker refuses each changed artifact and prints no report.
All 31 calls of these programs must count on each route, and none of the 22 calls of `generics_traits`,
which no typing policy accepts. In the full coverage run of 2.22.0, 504 calls on 54 program routes count, 82
belong to paired programs and 1,394 stay open.
`tools/test_returned_calls.py` forges both fields and checks that the view never changes the verdict.
`tools/test_release_coverage.py` runs the gate on forged counts (no typing, only the weakest typing level,
another policy, a statement that is no call, an unresolved call, a source claim) and requires a refusal.
`tools/check_math_mutations.py` changes 29 parts of the statements and the receipts, and each change breaks
the named proof. In the full coverage run, the field lists all 993 reference and 987 native calls of 2.22.0 and
the same numbers for 2.19.6.
