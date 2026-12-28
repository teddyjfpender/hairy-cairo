# 04 Certificates: addendum for the O1 pilot (`hc-cert/sierra-opt/v0`)

> **History.** This was the proposal for the first optimizer pilot. Today `hc optimize` keeps a loop rewrite only if
> `hc-check o1-loop` accepts it. No checker covers the rule for ranges, and `hc optimize` does not use it. [Chapter 27](27-optimizer.md) describes the present certificate and what each check covers.

Status: proposed addendum to [04-certificates](04-certificates.md), written on branch
`o1/pilot` for the O1 parity pilot (`bench/o1/`, `hs/hc-opt`). It coordinates the certificate
obligations of the two path-S rule families the pilot implements from
[07-optimiser.addendum](07-optimiser.addendum.md): loops (A.6, path S) and range facts (A.2, A.4).
It does not change chapter 04.

**Nothing in this addendum is checked.** `hc-check` has no `sierra-opt` entry, no Lean statement
exists for these obligations, and every certificate `hc-opt` writes says `"status": "UNCHECKED"`.
Programs produced by `hc-opt` are **not certified**. They are tested: `bench/o1/run.py` compares
their outputs with the unoptimised program on every workload and differential input. That is
evidence, not proof.

## O1.1 What is being certified

`hc-opt` maps a Sierra program `P` (upstream 2.22.0 output for a Cairo source) to a Sierra
program `P'`. `P'` is then lowered by the **unmodified** upstream Sierra->CASM compiler, the
oracle (ADR 0002). That lowering is either re-certified by `hc-cert/sierra-casm/v1` (§4.2) or, in
the pilot, trusted as upstream's output. ADR 0010 calls this "path S". The new obligation is the
Sierra->Sierra step only:

> For every input of every entry point, `P'` and `P` have the same observable outcome: the
> same status (success or panic, with the same panic data) and the same return values, and on
> metered programs gas related as the certificate's `gas_relation` says.

Upstream re-checks a large part of `P'` independently before the obligations are reached. Its
program registry type-checks every libfunc signature, including the `BoundedInt` range arithmetic
that carries the range facts (O1.4). Its annotation checker re-checks every merge, including the
loop headers (O1.3). If it rejects `P'`, nothing runs. The obligations below cover what upstream
does not check: that `P'` computes what `P` computes.

## O1.2 Format

```json
{
  "format": "hc-cert/sierra-opt/v0",
  "status": "UNCHECKED",
  "checker": "none: hc-check has no sierra-opt entry yet",
  "inputs": {"source": "<path of P>", "optimised": "<path of P'>"},
  "gas_relation": {"relation": "unmetered | gas-monotone | gas-excess",
                   "entry_store_temps_per_loop_entry": 2, "bound": "none: ..."},
  "assumptions": ["..."],
  "obligations": [
    {"id": "OBL-O1-LOOP | OBL-O1-RANGE", "rule": "<rule>", "function": "<debug name>",
     "status": "UNCHECKED", "witness": {"...": "..."}}
  ]
}
```

There is one obligation per applied rewrite, so a checker can re-derive `P'` from `P` rewrite by
rewrite. Statement indices in witnesses are local to the function: in `P` for `source_*` and
`tail_sites`, in `P'` for `header`. Variables are Sierra variable ids.

## O1.3 `OBL-O1-LOOP`: self tail calls become backward jumps

Rule `O1-LOOP/entry-stores` or `O1-LOOP/entry-peel`. Applies to a function `F` whose first
statement is `disable_ap_tracking`, whose every self call is in tail position
(`function_call<F>(a..) -> (r..); return(r..)`, results passed through unchanged), and that uses
no `alloc_local`, `finalize_locals`, `store_local`, `enable_ap_tracking`, `revoke_ap_tracking`
or gas-observing libfunc. Interior merges (`jump`) are allowed. Upstream re-checks them on the
rewritten layout (07 addendum A.6, path S).

| Witness field | Meaning | What a checker must establish |
|---|---|---|
| `function_id`, `source_entry` | `F` and its entry statement in `P`. | `F`'s signature is unchanged in `P'`. |
| `tail_sites` | Statements of `P` holding the self `function_call`s. | Each is followed by `return` of exactly its results. |
| `invariant_params` | Parameter positions passed back unchanged at every tail site. | On every path from entry to a tail site, the parameter is redefined only by `dup`, and the tail argument is that same value. It then stays in its caller-frame cell. |
| `removed_stores` | Statements of `P` (the `store_temp`s of invariant arguments) not copied to `P'`. | Each stores only an invariant argument. |
| `entry_stores` | Parameters `store_temp`d once before the header (entry-stores mode). | They are the non-invariant parameters in argument order, so the header's stack layout equals what every back edge leaves. |
| `header` | First statement of the loop body in `P'`. | `body[1..]` of `F` in `P` equals the region from `header` in `P'`, up to the rewrite of each tail site. |
| `moves` | Per tail site, the parallel move (argument -> parameter) as `rename`s, sequentialised with fresh variables for cycles. | The renames implement the parallel move (tested by property in `hs/hc-opt/test`). Each tail site ends in `jump header`. |

**Semantic argument (to be proved, UNCHECKED).** A self tail call with results returned
unchanged is equivalent to re-entering `F`'s body with the arguments as parameters
(tail-call elimination). The frame `F` re-enters is the frame it already has. No locals exist,
and the invariant parameters' caller-frame cells still hold the same values, because Cairo memory
is write-once and they were never reassigned. The proof is an induction on the number of
iterations, over a whole-program Sierra semantics that `spec/HairyCairoSpec/Sierra` does not have
yet (O1.6).

**Peel mode.** `entry-peel` emits one copy of `body[1..]` in which the tail sites jump to the
header, followed by the header copy. It adds no store steps on entry, at a cost in bytecode. Its
witness has `entry_stores: []` and the same other fields.

## O1.4 `OBL-O1-RANGE`: checks removed on proven bounds

Facts are intervals over the integers, computed forward per function. Parameter facts come from
the join over all call sites in the program (`parameter-invariant`). Entry points are excluded, so
`main`'s inputs stay opaque (ADR 0009 decision 3). A fact is carried in `P'` as a Sierra
`BoundedInt<lo, hi>` type, so upstream's type checker re-checks every narrowed operation's
signature. What it does not check is that each **removed** check could never fail. That is the
obligation.

| Rule | Rewrite | Witness `fact` | Side condition to prove |
|---|---|---|---|
| `O1-RANGE/parameter-invariant` | Parameter `j` of a non-entry function retyped to `BoundedInt<lo, hi>`. | `param`, `range`, `call_sites_join` | Every call site's argument lies in `[lo, hi]` (inductive across recursive calls). |
| `O1-RANGE/downcast-in-range` | `downcast<From, To>` -> `rename` (the failure branch is dropped). | `target_range` | Operand range ⊆ `To`'s range. |
| `O1-RANGE/u{N}_overflowing_add-cannot-wrap`, `…_sub-…` | -> `bounded_int_add/sub` + `store_temp` (no range check; the overflow branch is dropped). | `result_range`, `type_range` | `[la + lb, ha + hb]` (add) or `[la - hb, ha - lb]` (sub) ⊆ `[0, 2^N - 1]`. |
| `O1-RANGE/u128-mul-high-limb-zero` | `u128_guarantee_mul; u128_mul_guarantee_verify; u128_to_felt252; felt252_is_zero` -> `bounded_int_mul` + `store_temp` (the overflow branch is dropped). | `product_range`, `limit` | `ha * hb ≤ 2^128 - 1`, so the high limb is 0. |

Every obligation's witness also lists `statement` (in `P`) and the `operands` with their ranges,
so a checker re-derives each operand range with the same transfer functions and does not take it
from the witness. Rewrites with no removed check (retyped constants, `upcast` -> `rename`,
`uN_wide_mul` -> `bounded_int_mul`, small `uN_safe_divmod` -> `bounded_int_div_rem`) change no
behaviour on any input. They are re-checked by upstream's type checker and carry no separate
obligation.

**Panics.** A removed check's failure branch can never be taken under the fact, so no panic
path is lost. A dropped branch was unreachable, not merged.

## O1.5 Gas relation (ADR 0009 decision 8; 07 addendum A.7)

- `unmetered`: the program was compiled without gas (off-chain executable mode). Gas is not
  observable. This is the pilot's scoreboard mode.
- `gas-monotone`: metered. On every path `P'` charges at most what `P` charges. Claimed for
  `entry-peel` combined with range rewrites. The claim rests on two things: (i) upstream re-costs
  `P'` with its own solver, and (ii) every rewrite removes or replaces work by work whose
  upstream table cost is not higher. The claim is UNCHECKED. OBL-GLUE-GAS (§4.3) is the
  obligation that would check it.
- `gas-excess`: metered. `P'` may charge *more* than `P`, by an amount hc-opt does not bound,
  so a budget that suffices for `P` may run out for `P'`. Claimed for `entry-stores`.
  `entry_store_temps_per_loop_entry` is informational, not a bound. It replaces
  `gas-bounded-excess` (at most that many `store_temp`s per loop entry), which measurement
  falsified on 4 of 7 pilot workloads: hc-opt does not lower, so it cannot cost what upstream's
  gas solver adds (review 2, finding 8).
- **Lowering.** With `--lower-with <hc-oracle>`, hc-opt lowers its output with upstream and
  refuses (exit 3, nothing written) if upstream rejects it (review 2, finding 7).
- **Refused.** A program that declares any gas-observing libfunc (`get_available_gas`,
  `get_unspent_gas`, `gas_reserve_create`, `gas_reserve_utilize`, `withdraw_gas_all`) is refused
  as a whole, whatever its loops are, since a rewrite that changes charges would change what it
  observes. A metered program (it declares `GasBuiltin` or `withdraw_gas`) is refused unless
  `--allow-metered` is given. The list is the pilot's and has not been audited against every
  corelib libfunc that exposes gas (**NEEDS-VERIFICATION**).
- **Not implemented.** Gas *batching* (A.7 trip-count or chunked withdrawal). The loop rule keeps
  upstream's one `withdraw_gas` per iteration in metered programs, inside the loop body, where
  upstream's solver requires it on the cycle.

Measured, not proved: on all seven pilot workloads at their scoreboard input, the metered `P'`
consumed less gas than `P` in both modes (`bench/o1/README.md`). That is a single input per
workload, not a per-path bound.

## O1.6 What a checker entry needs (open)

1. A whole-program Sierra semantics with `function_call` frames and `BoundedInt` libfuncs in
   `spec/HairyCairoSpec/Sierra`. Today it has the program syntax (`Program.lean`) and per-libfunc
   relations (`jump` is there as a no-value libfunc), but no execution of a program with calls.
2. `hc-check sierra-opt <P> <P'> <cert>`: re-derive `P'` from `P` and the witnesses
   (syntactically, rewrite by rewrite), recompute every interval, and reject on any mismatch
   with the obligation id.
3. Lean lemmas: tail-call elimination (O1.3); one lemma per O1-RANGE rule (interval transfer
   soundness plus "branch unreachable").
4. A forgery corpus for these obligations in `conformance/forgeries` (09 §9.3): a wrong
   invariant parameter, a wrong move order, a range one too wide, a dropped reachable branch.

Until 1 to 3 exist, no output of `hc-opt` may be described as certified.

## O1.7 Protocol notes

Whether Starknet accepts Sierra with backward `jump`s in declared contract classes, and whether
the sequencer's Sierra->CASM produces the same CASM as upstream 2.22.0 for such programs, is
**NEEDS-VERIFICATION**. The pilot only runs off-chain (`SierraCasmRunner`), where upstream
accepts both. Whether `BoundedInt` libfuncs used this way are in the allowed libfunc list of a
given Starknet version is also **NEEDS-VERIFICATION**.
