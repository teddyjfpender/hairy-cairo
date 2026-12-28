# Work on the proofs

This page is for people who change Lean code in `spec/` or `checker/`. It shows how to build one part, how an operation of Sierra gets
its proof, which lemmas exist already, which files need more care, and what to run before a pull request.
[The map of the Lean code](lean-map.md) says where things are. [The coding standards](../spec/12-coding-standards.md) have the rules.

## Build only what you changed

Run `lake` in the folder of the package, with the name of the module:

```
cd spec && lake build --wfail HairyCairoSpec.Refine.Libfuncs.Boolean
```

Lake builds this module and what it imports, and nothing that imports it. `--wfail` makes a warning an error, as in the gate. Every
public definition needs a doc comment, or the linter warns.

To look at one goal, put `trace_state` in the proof and build again. To try something without a build, use a file of your own:

```
cd checker && lake env lean ../build/try.lean
```

`make lean` builds both packages. The first time took us 71 minutes, with 3 threads on a Mac with much other work, and 2 GB of disk.
A change near the bottom, for example in `Refine/Exec.lean`, makes Lake build almost
everything again. So finish the proof in the small module first.

## Add a rule for one operation

The example is `bool_not_impl`, the negation of a Boolean. It is done already, so you can compare each step with the code.
Try a new operation with [the workbench](../operation-workbench.md) first. It finds a wrong idea before you prove anything.

**1. Say what the operation means**, in
[Sierra/Libfuncs/Boolean.lean](../../spec/HairyCairoSpec/Sierra/Libfuncs/Boolean.lean). `pre` is what the types promise about the inputs. `rel`
says which outputs are allowed in which branch. This is a definition that others have to trust, so write it from the documentation of the
operation and not from its code:

```lean
def boolNot : LibfuncSem where
  branches := 1
  pre vs := ∃ x, vs = [[bit x]]
  rel br vs ws := br = 0 ∧ ∃ x, vs = [[bit x]] ∧ ws = [[bit (!x)]]
```

**2. Write the code and prove it**, in
[Refine/Libfuncs/Boolean.lean](../../spec/HairyCairoSpec/Refine/Libfuncs/Boolean.lean). The builder makes the same instructions as the
official compiler. The theorem says that every run of them does what the meaning says, with any hint values:

```lean
def boolNotImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra] => do
    let a ← ra.asDeref
    linear [⟨tmp 0, .imm 1, true⟩] [[.binOp .sub (tmp 0) (.deref a)]]
  | _ => none

theorem boolNotImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : boolNotImpl ins = some c) : c.Implements boolNot ins := by
  unfold_impl boolNotImpl at h with ⟨a, ha, h⟩
  apply linear_sound (sem := fun _ => boolNot) h
  intro mem s vs e holds
  obtain ⟨v, vs, hv, _, rfl⟩ := inputCell ha e.inputs
  obtain ⟨x, ⟨⟩⟩ := e.typed
  refine ⟨[[Felt.ofInt 1 - bit x]], ?_, rfl, x, rfl, ?_⟩
  · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, read_imm holds.1, hv]
  · cases x <;> decide
```

The steps are the same for every operation without a branch:

- `unfold_impl` opens the builder. `a` is the input cell.
- `linear_sound` turns the run into `holds`: the equations of the instructions, all read at the entry.
- `inputCell` gives the value of an input, and `e.typed` is `pre`.
- What is left are two goals. The references have these values, and the values are the ones that `rel` allows.

**3. Register it.** Four files in the checker have to name the operation. The files in the first two rows have no default case, so Lean reports
a missing line. Build the three modules of the second and third row before the rest:

| File | Line |
| --- | --- |
| [Registry.lean](../../checker/HairyCairoChecker/Registry.lean) | The constructor `boolNot` of `Impl`, its meaning in `Impl.sem`, and `directLower "bool_not_impl" (fun _ => boolNotImpl) via boolNotImpl_sound` |
| [Obligations.lean](../../checker/HairyCairoChecker/SierraCasm/Obligations.lean) and [OwnershipSites.lean](../../checker/HairyCairoChecker/SierraCasm/OwnershipSites.lean) | Which assumptions the operation needs. Here none |
| [SierraCasm/Sierra.lean](../../checker/HairyCairoChecker/SierraCasm/Sierra.lean) | `("bool_not_impl", .fixed .boolNot)`: the name in a Sierra file. Without it the checker says that it does not know the operation |

**4. Tell the compilers.** They write the certificate, and it cites your theorem by name. Add the two rows to
[claim_table.rs](../../rs/hc-core/src/claim_table.rs). Then `HC_BLESS=1 cargo test -p hc-core --test claim_table`, run in `rs/`, writes the table for Haskell.

**5. Describe it.** Add the operation to [operations.sierra-ops](../../libfuncs/operations.sierra-ops), run `make described-goals`, and
prove the new goal in [DescribedRules.lean](../../checker/HairyCairoChecker/SierraCasm/DescribedRules.lean). Set `status` and `lean_module` in
`libfuncs/bool_not_impl/libfunc.toml`.

**6. Test it.** Build the checker and certify a program that uses the operation. Then change one instruction or one hint in the
result, and see that the checker refuses it.

After this the operation counts for `sierra-to-casm`. Other claims need a rule each, and refuse a program with the operation until they
have one:

| For | Add a rule in |
| --- | --- |
| `typed`, `typed-family` | [AutomaticRules.lean](../../spec/HairyCairoSpec/Refine/AutomaticRules.lean) and [AutomaticRegistry.lean](../../checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean) |
| `source-to-sierra` | [Rule.lean](../../checker/HairyCairoChecker/SourceSierra/Rule.lean) and [Table.lean](../../checker/HairyCairoChecker/SourceSierra/Table.lean) |
| `source-to-casm` with a run for each call | [DutyFlow.lean](../../spec/HairyCairoSpec/Target/DutyFlow.lean) and [Advise.lean](../../checker/HairyCairoChecker/Target/Advise.lean) |
| `optimized-to-original` | [Typing.lean](../../checker/HairyCairoChecker/Improve/Typing.lean), [Join.lean](../../checker/HairyCairoChecker/Improve/Join.lean) and [JoinCases.lean](../../checker/HairyCairoChecker/Improve/JoinCases.lean) |

**How long it takes.** We followed steps 1 to 3 on 28 December 2026 for a copy of this operation under another name, with 3 threads on a
Mac with much other work. We did not time steps 4 to 6.

| Build after | Time |
| --- | --- |
| Steps 1 and 2: `HairyCairoSpec.Refine.Libfuncs.Boolean` | 8 seconds |
| Step 3: `HairyCairoChecker.SierraCasm.Obligations`, `HairyCairoChecker.SierraCasm.OwnershipSites` and `HairyCairoChecker.SierraCasm.Sierra` | 2 minutes. Lean named the missing lines |
| The rest of the checker, once | 44 minutes, without another error |

## Lemmas that exist already

Look here before you prove a small fact again. The first lines of each file say more.

| You need | File | Start with |
| --- | --- | --- |
| Operations without a branch | [Refine/Paths.lean](../../spec/HairyCairoSpec/Refine/Paths.lean), [Refine/Exec.lean](../../spec/HairyCairoSpec/Refine/Exec.lean) | `linear_sound`, `unfold_impl`, `inputCell` |
| The value of a cell after an instruction | [Refine/Equations.lean](../../spec/HairyCairoSpec/Refine/Equations.lean) | `read_plus`, `read_times`, `read_diff`, `read_imm` |
| Operations with branches or unusual code | [Refine/Follow.lean](../../spec/HairyCairoSpec/Refine/Follow.lean) | `Follow.implements` |
| To show that a run exists | [Refine/Construct.lean](../../spec/HairyCairoSpec/Refine/Construct.lean) | `Choice.canRun`, `ThreeWay.canRun` |
| Variables of a Sierra program after a step | [Refine/EnvReads.lean](../../spec/HairyCairoSpec/Refine/EnvReads.lean) | `get_index`, `get_setAll_drop` |
| Lists where each element can fail | [Refine/PartialMap.lean](../../spec/HairyCairoSpec/Refine/PartialMap.lean) | `mapM_iff`, `mapM_cons_some` |
| Numbers and field elements | [Opt/Embed.lean](../../spec/HairyCairoSpec/Opt/Embed.lean) | `ofNat'_add`, `ofInt_val`, `add_offset` |
| The first step of a Sierra execution | [Refine/Inversion.lean](../../spec/HairyCairoSpec/Refine/Inversion.lean) | `returns_invoke`, `returns_call` |
| That a run stays inside the code | [Target/Contain.lean](../../checker/HairyCairoChecker/Target/Contain.lean) | `first_return`, `Contained.backend` |

`omega` proves linear facts about numbers. `decide` proves a finite fact, and is fine for the two values of a Boolean. `native_decide` is not allowed.

## Files with a recorded text

Some files have the SHA-256 of their whole text in a record. **A changed comment changes it too.** Before you edit a file, look:

```
git grep -l "$(shasum -a 256 spec/HairyCairoSpec/Casm/Step.lean | cut -d ' ' -f 1)"
```

No output means that nobody recorded this text. These are the records:

| Record | What it pins | After a change |
| --- | --- | --- |
| [trust-policy.json](../../tools/trust-policy.json) | The files that say what an assumption means, with `Registry.lean`, `Obligations.lean` and `SierraCasm/Sierra.lean` | Check that every assumption still means the same. Then write the new digest under `modules` by hand, and say so in the pull request |
| [falcon-rounds.json](../../bench/contracts/falcon-rounds.json) | Six files of `Verify` | Do not edit them for style. The measurement belongs to this text |
| [contract-getter.json](../../conformance/contract-getter.json) and [contract-minimal.json](../../conformance/contract-minimal.json) | The tools `tools/Metered*.lean` | Run the tests of that record again |
| [trusted-base.json](../milestones/trusted-base.json) | An old state, for comparison | Nothing. Do not update it |

So step 3 above always touches `trust-policy.json`. That is intended: a new operation is a reason to look at the assumptions.

A new file in `spec/` or `checker/` needs a row in [trusted-sources.txt](../../tools/trusted-sources.txt). If it has definitions that people
must trust, add a comment that names them.

## Before a pull request

| Run | It finds |
| --- | --- |
| `make lean` | A broken proof, a warning, a missing doc comment |
| `python3 -I tools/check_trusted_base.py` | A new file without a row. It needs no build |
| `make audit-axioms` | `sorry`, a new axiom, a module that nobody imports |
| `make test-lean` | A certificate that is now refused, a forgery that is now accepted, a wrong name in the map |
| `make check-descriptions` | A description that does not fit the rule |
| `make lint-structure` | A forbidden import, a broken link |
| `make check` | Everything. Run it last, and name the commit in the pull request |

`make quick` picks the short ones for the files that you changed.
