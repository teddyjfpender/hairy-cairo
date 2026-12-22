# Decision record: the main contract for programs that allocate

**Status:** proposed, for issue 58. The direction survived an attempt to refute it. The earlier exact statement did not, and is replaced below. The security claims need human review before anyone relies on them or publishes them.

## Decision

Adopt **exact contents** as the main contract. In plain words:

> For every declared input, every accepted run returns cells that, read through that run's memory at the **declared Sierra types**, equal the result of the address-free program. From every permitted starting state, an accepted run exists.

- The two halves are reported separately. Only both together may count.
- "Accepted run" means a run of `Casm.Step` that meets the printed premises. It does **not** yet mean every proof the AIR accepts.
- The address-free program is derived from **Sierra**, not from Cairo source. Source to Sierra is a separate pass.
- Address maps (the second design) stay a proof tool for future optimiser passes. They never appear in the published claim.

## Comparison

| Candidate | What it misses | Verdict |
|---|---|---|
| `deterministic` | False when a fresh address is returned, or when a result depends on array or box contents. Says nothing about whether a machine run exists. | Keep for pointer-free results |
| `typed-family` | Leaves panic words open. Also false when results depend on array or box contents. | Retire as a counting policy |
| `safe-typed-returns` | No value, no existence | Progress only |
| "Relate what pointers point to" | Was not precise | Becomes exact contents |
| Read back through memory | Cannot state sharing. Needs premises on memory. | **Main contract** |
| Named blocks and address maps | Every pass carries a map | Proof tool, later |

**Why**
- `3f2f1439` reports that 11 corpus programs can have neither existing level. The refutation theorem is proved. The search that finds the programs is executable, and I did not re-run it.
- Dishonest provers may overlap allocations, so an injective address map is not available. Overlap does not change array values, because memory is one fixed function (`Holds.unique`, `Holds.aliased`).
- Published work points the same way:
  - A ZKP compiler's witness inversion need not be unique [1].
  - Requiring exactly one witness is "too strong a requirement in practice" [2].
  - A canonical form must be proved injective [3].

## What was wrong with the earlier statement

All rows marked "proved" are in `refute/Refute.lean` (Lean 4.37.1, core only, no `sorry`, standard axioms).

| Defect | Evidence |
|---|---|
| **It could be empty.** With an empty input domain it held for every artifact and every result. | Proved: `vacuous_domain` |
| **An address could pass as a number.** The types were not tied to the declarations, so a function returning a `Box` could be certified at type `felt` with no statement about its contents. | Proved: `address_as_number`, `number_hides_contents` |
| **Gas constants were not fixed.** `Priced` was missing. Without it an artifact can choose the constants its own source returns. | Chapter 21, section 21.3 |
| **Existence was too weak to compose.** The prover could choose the argument addresses. In a real call the caller chooses them. | Reading of the statement |
| **Builtin premises were missing.** Total, field-indexed memory leaves a Pedersen output free, so no correct rule exists. | Proved: `pedersen_no_rule` |
| **Dictionaries are not one more rule.** `felt252_dict_get` has no local rule under those premises. | Proved: `dict_get_no_rule` |
| **The type language was too small.** It cannot express unit or `bool`. It also lacks enums with three or more variants and recursive types. | Proved for unit and one-cell types: `no_unit`, `one_cell`. The rest by reading. |

## Corrected statement

This type-checks. No program has been proved to meet it.

```lean
/-- Declared argument and result types, computed from the Sierra declarations only. -/
abbrev Reader := V1.Sierra → SFunc → Option (List Ty × List Ty)

/-- Fixed before the run, by the caller: raw arguments, placement, and the cells
that already hold the argument contents. -/
structure Start (p : V1.Sierra) where
  i : Input p
  l : Layout
  m : Memory

def Admitted (m : Memory) : Prop := (∀ a, (m a).isSome) ∧ FieldMemory m

structure ExactContents' (cap : Nat) (types : Reader) (p : V1.Sierra)
    (hold : Input p → RunContext → Prop) (table : Gas.Costs) (A : Artifact) (F : SFunc)
    (dom : List AVal → Prop) (spec : List AVal → List AVal) (fits : Start p → Prop) : Prop where
  priced : Priced p table A
  typed : ∃ ins outs, types p F = some (ins, outs) ∧
    ∀ xs, dom xs → xs.map (·.1) = ins ∧ (spec xs).map (·.1) = outs
  real : (∃ xs, dom xs) ∧ ∀ xs, dom xs → ∃ s, fits s ∧ s.i.f = F ∧ Shown cap s.m s.i.args xs
  sound : ∀ (i : Input p) l e m n z xs, i.f = F → dom xs → (abi p).entry A i e →
    Target.Accepts (abi p) A i l e m n z → Admitted m →
    hold i ⟨m, l.base + A.casm.bytecode.toList.length⟩ → Shown cap m i.args xs →
    ∃ ys, (stackRef ys.flatten.length).eval m z = some ys.flatten ∧ Shown cap m ys (spec xs)
  provable : ∀ s xs, fits s → s.i.f = F → dom xs → Shown cap s.m s.i.args xs →
    ∃ e m n z, s.m.Le m ∧ (abi p).entry A s.i e ∧ Target.Accepts (abi p) A s.i s.l e m n z ∧
      Admitted m ∧ hold s.i ⟨m, s.l.base + A.casm.bytecode.toList.length⟩
```

`Shown cap m vs xs` says that each cell group in `vs` has the size of its type and decodes through `m` to the matching value in `xs`. `cap` bounds the cells of one array.

- **Proved refusals:** an empty domain (`empty_refused`), a box declared but claimed as a number (`number_refused`), and contradictory memory premises (`contradiction_refused`).
- **The verifier owns `types`, `hold`, `fits` and `dom`, never the compiler.** A wrong `types` or a narrow `dom` still gives a true but misleading claim. Receipts must print them.
- **`spec` must be computed from Sierra and the cost table,** not from the artifact's own metadata.

## What is proved today

I re-ran `decision/Contract.lean` and it passes.

| Theorem | Content |
|---|---|
| `of_matches` | One rule per libfunc gives the Sierra half, including loops, calls and any number of allocations. The address-free program must evaluate on each input. |
| `sound_of` | The Sierra half, a `Contained` artifact and correct argument sizes give the old `sound` conclusion. No allocator contract is used. |
| `run_recorded` | States the ill-typed alternative over the recorded meaning, which array reads need |
| `panic_contents` | The panic helper meets the Sierra half with its exact word |

- These cover the **old** statement. `simulate`, `of_matches` and `sound_of` must be redone with `hold`.
- Only five libfunc rules exist: constant, `array_new`, `array_append`, `into_box` and `unbox`.
- The compiled modules came from a worktree in mid-merge, so re-check on a commit.

## Does it scale without manual proofs?

**Partly.** One rule per libfunc is reusable. Four costs remain.

| Cost | Detail |
|---|---|
| Termination | `of_matches` needs the address-free program to evaluate on every input. Loops need a generic argument from gas. An executable evaluator with fuel helps only if the domain it covers is printed. |
| Control flow | On 21 December, 56 of 100 corpus programs passed `contained`. The other 44 fail before contents matter. |
| Global rules | Dictionaries and elliptic-curve states need facts about the whole run (below) |
| Evaluation | Class membership is run by Lean's interpreter. There is no kernel-checked instance for a compiled program. |

## How it composes

| Concern | Rule |
|---|---|
| Dishonest prover | `sound` covers every memory that meets the printed premises. `alloc.*` contracts may support `provable` only. |
| Builtins | `hold` must include the `air.*` contracts that the program uses |
| Dictionaries | Before the squash, a value read is only a prover claim. Use a whole-run history fact, `arena.validated`. A function that returns an unsquashed dictionary has no local exact-contents claim. |
| Elliptic curve | The state contains a prover-chosen point. Showing that results do not depend on it needs the group law, but `air.ec_op` treats the operation as uninterpreted. Leave these programs out for now. |
| System calls | `spec` cannot be a plain function of the arguments. Use the host interface and event trace of chapter 19. |
| Gas | Part of the returned value, compared exactly. Needs `Priced` and the price-table contract. |
| Builtin pointers | Report counts from entry, not addresses |
| Argument contents | The end-to-end platform must place them in `cells`. Otherwise the prover chooses the input. |

**End-to-end theorem.** `Preserves.trans` and `EndToEnd.compose` can stay as they are. The instances around them cannot:

- `Platform.read` already receives memory. `Target.View` does not, so `Target.casm` must be changed or bypassed.
- The present Sierra instance counts a heap without a return as a failure. With recorded stores most heaps are like that (`echo_not_exact`).
- **Use the address-free program as the middle layer,** in place of heap-level Sierra. It has one result and no heap.
- Inputs must be contents, not raw argument cells.

## What may count towards a release

| Label | Counts? |
|---|---|
| `exact-contents` (both halves, premises printed) | Yes, once the premises are approved. Off by default until then. |
| `exact-contents/sound-only` | No. Shown as progress. Align the name with the existing `SoundOnly`. |
| `deterministic`, no pointer in the result | Yes, for the typing row only, as now. It is not an end-to-end claim. |
| `UpToPanicData`, `exact-up-to-allocation`, `safe-typed-returns` | No |

**Premises to print**
1. Memory is total, fixed and indexed by field elements.
2. The range-check rule, and each builtin contract used. Whether a release may rely on `air.range_check` is still an open owner decision (chapter 19, section 19.11).
3. The trace bound, the array bound `cap`, the input domain and the permitted starts.
4. The price table, and the arena check where dictionaries occur.
5. `Casm.Step` covers fewer runs than the AIR: wrapped addresses and malformed instructions are open (section 19.7).
6. No allocation at address 0.

**Address 0.** `intoBox` allows a non-empty box at 0, and `match_nullable` is modelled as a zero test, so such a box would read as null. S-two's address table starts at 1, and its source says "0 address is reserved" [4]. The published S-two theorem does not state this exclusion in its conclusion. Keep it as an explicit premise and have it reviewed.

## Issue 58, point by point

1. **Contract meaning.** Not the right main contract. The ownership receipt does not repair it: it describes honest runs and does not fix panic words. The useful combination is `ArrayContents.outcome_sound` (`d30b1316`), which joins the family outcome with array contents, under its own array bound. Record this as the "documented reason why not".
2. **Receipt field.** Accept. The label is derived from the proof, and `Exact.not_deterministic` separates the levels. The gate code compares label and theorem and generates altered receipts. I read parts of it and did not run it.
3. **Signature refusals.** Confirmed by reading `Accepted.signatures`: it covers every declared function.
4. **Nominal identity.** Documented, and the trust document says no proof reads the name. The "harmless while it only refuses" argument is out of date, because `Semantic.check` now accepts programs through this layout. Base the new reader on declared structure.
5. **Several allocations.** Do not build the N-pointer runner. `of_matches` does not depend on the number of allocations.
6. **Relational typing.** Keep it as a base layer and a diagnostic. Restate it over the recorded meaning before using it for array reads.
7. **Stricter default gate.** Confirm in principle: a result that is exact only up to allocation should not count as deterministic. I did not re-run the 88 and 71 counts.

**To close the issue:** record this in `docs/spec/02-trust-base.md`, and leave `typed-family` off until it is removed.

## Migration

| Stage | Work | Exit test |
|---|---|---|
| 1 | Merge the typing, ownership and target branches. Add `run_recorded`. Adopt the corrected statement. | Refused: empty domain, address as number, wrong gas constant, wrong panic word, missing store |
| 2 | Build the reader from declarations: unit, `bool`, n-variant enums, structs, recursive types. Redo the induction with `hold`. Add array, enum, struct and box rules. | First corpus programs reach `sound-only`. Aliased arrays are accepted. |
| 3 | Add the address-free layer to the end-to-end chain, the executable matcher and the receipt field. Then builtins and the price table. | For supported libfuncs, a new program needs a check, not a proof |
| 4 | Prove `provable` generically: caller-chosen starts, honest layout, termination from gas. | First program counts as `exact-contents` |
| 5 | Dictionaries through whole-run history. System calls through the host interface. Elliptic curve last. | Swapped dictionaries are refused |
| 6 | Remove `typed-family`. Add maps only when an optimiser needs them. | No row depends on the old policy |

An earlier study estimated 4,300 to 7,300 lines of Lean for its stages 1 to 3. I could not verify that figure, and the corrections above add work. Treat stages 4 and 5 as unestimated.

## What would change this decision

- The proof system does not enforce one fixed, field-indexed memory. The contract would then fail.
- A libfunc exposes a raw address as a number. Its rule would not be provable.
- A generic honest layout proves impossible. We would then publish sound-only claims, still uncounted.
- A consumer needs to know whether results share memory. That needs the ownership receipt too.
- Optimisers often change live allocations. Maps would then move earlier.

## Sources

**Opened in this session (relevant passages)**
- [1] Ozdemir et al., Definition 1 and Theorems 1–2. Theorem 2 is stated informally there: http://theory.stanford.edu/~barrett/pubs/OWB+25.pdf
- [2] Stephens et al., on strong safety and consistency: https://www.cs.utexas.edu/~isil/zequal.pdf
- [3] ZEBRA, injectivity of canonicalisers: https://www.cs.columbia.edu/~junfeng/papers/zebra-ccs26.pdf
- [4] S-two book: https://docs.starknet.io/learn/S-two-book/cairo-air/main-components/index, and source, opened as the raw file: https://raw.githubusercontent.com/starkware-libs/stwo-cairo/2b1fb4ded5496fb2db4e8261cd5ee5ef6b710839/crates/cairo-air/src/components/memory_address_to_id.rs
- Avigad et al., S-two AIR. Total memory function, distinct table addresses as a hypothesis, at most 2^29 steps, soundness only: https://arxiv.org/pdf/2606.04311
- Avigad et al., `ensures` over every halting trace: https://arxiv.org/pdf/2501.15002
- CompCertO, Theorem 4.3, for Clight, RTL and Asm: https://flint.cs.yale.edu/flint/publications/compcerto.pdf
- CertiCoq-Wasm, linear memory values are not overwritten: https://womeier.de/files/certicoqwasm-cpp25-paper.pdf
- Issue 58: https://github.com/teddyjfpender/hairy-cairo/issues/58, and the repository at `eac0fe63`, `d30b1316`, `fb37f8cc` and `3f2f1439`

---

# What I changed

1. **Replaced the exact statement.** Added `Priced`, declared types, a non-empty domain, explicit memory premises and caller-chosen starts.
2. **Narrowed "every memory a prover can use"** to accepted `Casm.Step` runs that meet the printed premises. The old record did not mention the gap to the AIR.
3. **Added missing premises:** builtin contracts, the price table, the domain and the permitted starts.
4. **Moved dictionaries out of the ordinary rules,** and listed elliptic-curve programs and system calls as separate problems.
5. **Corrected the composition claim.** The composition theorems can stay, but the Sierra and CASM instances cannot. The address-free program becomes the middle layer.
6. **Corrected the scaling claim** with the termination cost and the 56 of 100 containment figure.
7. **Extended the type language** in the plan, starting with unit and `bool`.
8. **Fixed the `deterministic` row,** which left out returned addresses.
9. **Stated that exact contents starts from Sierra,** not Cairo source.
10. **Citations:** all nine external links opened and support the use made of them. I added that Theorem 2 in [1] is informal there, and that the published S-two theorem does not exclude address 0.

# What stays uncertain

- **No program meets the corrected contract yet,** and existence is unproved for any program under it.
- **Whether `hold` can carry the dictionary history fact cleanly.** I showed the local rule fails. I did not build the replacement.
- **The elliptic-curve point is my reading of the definitions,** not a proved impossibility. A text search of the specification docs and the Sierra and refinement modules found no group law.
- **Deployment.** The S-two file is from a commit dated 13 August 2026. I did not establish that it, or the 2^29 step limit, matches the deployed system.
- **Novelty.** I ran no new literature search. The earlier record found no published theorem combining contents, prover-chosen memory and exact gas, and I cannot confirm that.
- **Not run:** the project's gates, the heap-choice search and the class measurements. The counts are the repository's own.
- **Not audited:** whether every libfunc hides addresses, or how many of the 88 open rows this clears.
- **Not re-checked:** the Lean file for the address-map design.

---

The Lean files here are prototypes. No build target compiles them, no receipt uses them, and they need the merged typing, ownership and target branches. This record needs human review.
