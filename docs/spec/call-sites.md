# What a direct call means

The release gate accepts a `function_call` only through the paired source proof of its whole program
([call-ready-programs.md](call-ready-programs.md)). This page defines a weaker, general statement
about each call of an accepted artifact, and compares it with the claim of a covered local operation.

**Status.** The theorems are proved, and `hc-check` prints them in a separate receipt field for each
accepted artifact. The release gate does not count them. An extra view, off by default, shows what
counting them would change. Whether the gate may ever count them is
[a decision for the owner](#decision-for-the-owner).

| Module | Contents |
| --- | --- |
| [Refine/CallSite](../../spec/HairyCairoSpec/Refine/CallSite.lean) | The statement and its proof for any valid annotation |
| [SierraCasm/CallSites](../../checker/HairyCairoChecker/SierraCasm/CallSites.lean) | The same for an artifact that `check` accepts, and the replay of an observed call |
| [SierraCasm/CallReceipt](../../checker/HairyCairoChecker/SierraCasm/CallReceipt.lean) | The receipt field, with evidence for each listed call |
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

The third row is the reason for a separate name. A call row must not be counted as a covered operation.
The version string is `hc-call/returned/v1`.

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

## Decision for the owner

**The question.** May the release gate count a returned call as covered, although the evidence is weaker
than for every other operation?

**What we have now.** For each call in an accepted program we can prove this: *if* the called function
comes back, the caller has exactly what that function's compiled Sierra body computes, and the caller's own
state is intact. The step from Sierra to machine code cannot have linked the wrong function, misplaced a
result or damaged the caller.

**What we do not have.**

- We do not prove that the called function comes back. A function that loops forever satisfies the claim.
- We do not prove that the function does what the Cairo source says. That needs a source proof.
- For programs without a typing proof, one more outcome stays open: the called function may apply an
  operation to a value of the wrong type. Then the claim says nothing about the results.

**What counting it would change**, measured on Cairo 2.22.0 over 100 programs, each compiled by the
reference compiler and by ours (200 rows):

| | Default gate | If returned calls counted |
| --- | ---: | ---: |
| Open lines | 1,283 | 1,129 |
| Programs without an uncovered invocation | 10 | 87 |
| Rows without any open line | 20 | 20 |

154 lines would disappear and 26 would get shorter. **No row would become clean.** Each affected program
also lacks a paired source proof, and that line stays. These figures cover 1,940 calls, 973 in the
reference artifacts and 967 in the native ones. The wrong-type outcome is excluded for 272 of them (for
arguments of the declared types) and stays open for 1,668. The other 40 calls are in programs whose source
proof already covers them.

**The options.**

1. **Keep it as information only.** This is the current state. The default verdict and counts stay as they are.
2. **Add an opt-in policy** that lets a run of the gate count these calls and says so in its result. This
   needs a new flag and its own review. The switches for trusted contracts must not enable it.
3. **Count it by default.** A covered operation would then no longer mean that an execution exists.

**Recommendation: option 1.** Counting the calls would make the report look much better, 10 to 87 programs,
without making any row releasable. The view is useful for planning, because it shows which programs
have only calls left at the operation level. Reconsider option 2 when a program has a typing proof and a proof
that its calls return. The claim would then be close to that of a covered operation. Option 3 is not advised.

## The receipt field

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

The rows of the report do not change: a `function_call` still has no rule there. The coverage tools derive
the calls again from the Sierra bytes and refuse a field that differs in any key, with or without the view.
The typing policy must equal the one in the semantic receipt of the same artifact.

## The view

```
python3 -I tools/check_release_coverage.py <coverage.json> <hc-check> --show-returned-calls
python3 -I tools/call_ready.py <coverage.json> <hc-check> --output <file> --show-returned-calls
```

[tools/returned_calls.py](../../tools/returned_calls.py) computes it from the gate's own lines. The gate
prints it before its verdict. The open lines and the exit status are the same with and without the option,
and no other option turns it on. The second command adds the ranking of the remaining blockers. In this view the
blockers are the same, because the missing source proof of each program stays, and only their order changes.
`tools/obligation_frontier.py` takes the same option. It removes the listed calls from its own structured
gaps, requires the resulting lines to equal the open lines of the view, and prints the new ranking apart
from the default one.

## Controls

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
`tools/test_returned_calls.py` forges the field itself and checks that the view never changes the verdict.
`tools/check_math_mutations.py` changes 17 parts of the statements and the receipt, and each change breaks the
named proof. In the full coverage run, the field lists all 993 reference and 987 native calls of 2.22.0 and
the same numbers for 2.19.6.
