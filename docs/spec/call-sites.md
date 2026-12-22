# What a direct call means

The release gate accepts a `function_call` only through the paired source proof of its whole program
([call-ready-programs.md](call-ready-programs.md)). This page defines a weaker, general statement
about each call of an accepted artifact, and compares it with the claim of a covered local operation.

**Status.** The theorems are proved. No receipt contains them, no gate reads them and no count uses
them. Whether the gate may ever report this evidence, in a separate opt-in view, is a decision for
the owner.

| Module | Contents |
| --- | --- |
| [Refine/CallSite](../../spec/HairyCairoSpec/Refine/CallSite.lean) | The statement and its proof for any valid annotation |
| [SierraCasm/CallSites](../../checker/HairyCairoChecker/SierraCasm/CallSites.lean) | The same for an artifact that `check` accepts, and the replay of an observed call |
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

## If the owner approves a report

The evidence would get its own receipt field with the version string above, the call statements and the
premises. The gate would keep printing these calls as uncovered, in the default view and under every
assumed contract. A separate view, named explicitly and off by default, would list them as returned calls
only, and would print whether the ill-typed alternative is excluded for the program.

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
