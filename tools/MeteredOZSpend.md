# Check spending on the original OpenZeppelin ERC20

Use this consumer to check which payments a metered VM execution can commit. It covers three external methods of the original OpenZeppelin ERC20Upgradeable 4.0.1 release compiled by Cairo 2.22.0. The proof applies to **every accepted execution** with the stated typed calldata. It does not require a trusted hint producer. It does not establish that every valid input has an execution or that a well-funded operation always succeeds.

## Run the check

Use the same artifacts and setup as the [getter consumer](MeteredOZ.md). Set `VM_ROOT` to the [matching Cairo VM Lean checkout](https://github.com/starknet-innovation/cairo-vm-lean/commit/b593422b1ea40b77bf76edc5851f33b8a2499483) or an identical pinned dependency closure with its packages already built. See [metered calls](../docs/spec/metered-calls.md). Set `CLASS` to `openzeppelin_presets_ERC20Upgradeable.contract_class.json` from [the original release](https://github.com/OpenZeppelin/cairo-contracts/tree/bba6a71b15b2cd9b9a215b145aa49af8a6043a45) and `CASM` to the corresponding compiled class. The [reviewed pins](../conformance/host/erc20-cells.json) cover the entire files, including unused code, metadata and formatting.

| File | SHA-256 |
| --- | --- |
| Sierra class | `d47967231299940aa582bddb4b1af1891f09abe3428e53a7c4386f112a1f523b` |
| Metered compiled class | `1890d6660ec89195dbad571d8965c517f3674673955937eb9ab759028259ebec` |

Start in the HC root. If you only have the Sierra class, choose a new path for `CASM` and use `rs/target/release/hc-oracle class-casm "$CLASS" -o "$CASM"`. The following example approves six units, spends four, and asks for the same four again.

```sh
work=$(mktemp -d)
ORACLE="$PWD/rs/target/release/hc-oracle"
cat >"$work/history.json" <<'JSON'
{
  "address":"777",
  "cells":[[["balance","101"],"9"]],
  "events":[],
  "calls":[
    {"entry":"approve","caller":"101","calldata":["303","6","0"],"budget":"1000000","step_limit":4096},
    {"entry":"transfer_from","caller":"303","calldata":["101","202","4","0"],"budget":"1000000","step_limit":4096},
    {"entry":"transfer_from","caller":"303","calldata":["101","202","4","0"],"budget":"1000000","step_limit":4096}
  ]
}
JSON
python3 -I -B tools/test_metered_oz_spend.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" --history "$work/history.json" \
  --controls --json >"$work/receipt.json"
```

Check the process exit code before reading the report. Omit `--history` to run only the proofs and built-in examples. The command rebuilds the selected VM, ABI and proof modules in a private directory. For an existing consumer with a private `prepare` and `build_abi` environment, call [`test_metered_oz_spend.prove(args, lean, env, work)`](test_metered_oz_spend.py) immediately afterwards. Set `args.source`, `args.casm` and `args.oracle` to absolute paths. Optional fields are `args.history` and `args.controls`.

```sh
python3 -I - "$work/receipt.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    receipt = json.load(f)
assert receipt["status"] == "proved_for_metered_spending"
rows = receipt["history"]["rows"]
assert [r["panic"] for r in rows] == [False, False, True]
assert [r["committed_events"] for r in rows] == [1, 2, 0]
assert rows[2]["economic_checks"] is False
assert all(r["supply_disjoint"] for r in rows)
assert all(name in receipt["axioms"] for name in receipt["theorems"])
PY
```

The third call has two units of allowance left. It fails with the actual panic status. The proof also covers a failed transfer after a tentative allowance debit and Approval event. Both effects roll back. The separate built-in case at index 6 exercises this path. A panic can also happen when the amount is affordable, as shown by the underfunded example at index 9.

## Public history

A history fixes a single token address and between one and sixteen calls. The size bound is for this replay client. The history theorem covers all finite lengths. Every key in the example is required. Numeric values are canonical unsigned decimal **strings**, except `step_limit`, an integer between 1 and 65536. A leading zero is allowed only in `"0"`. Addresses and callers are below 2^251. The budget is below 2^64. Below the testing runner's 10000 entry charge there is no VM call. Unsupported inputs, exhausted step limits and invalid witnesses cause a nonzero exit. They do not count as a verified panic.

| Entry | PC | Calldata in order |
| --- | ---: | --- |
| `transfer` | 1091 | recipient, amount low, amount high |
| `approve` | 1857 | spender, amount low, amount high |
| `transfer_from` | 1431 | payer, recipient, amount low, amount high |

The low and high words are each below 2^128. Each `cells` item is a key and a value. A decimal key is a raw storage address below 2^251, with a felt value. A path such as `["balance","101"]`, `["allowance","101","303"]` or `["supply"]` takes a u256 value and expands to two physical cells. The low limb is at the base key, and the high limb is at its successor. The first occurrence of a physical key is live. Missing cells read zero. Each event is a pair of arrays of felt words for its keys and data. These are supplied testing worlds, without authentication against a chain root or a claim that a constructor can reach them.

`history.before` and `history.after` give every raw binding, newest first, and event, oldest first. `rows` records each observed panic bit, returned words, step count, remaining gas, attempted writes and events, committed event count, the independent spending decision and whether the two supply slots lie outside the call footprint. The history input digest covers the supplied bytes. `--controls` also damages the audit, input files, public widths, entry code, dispatch, calldata, private range checks, trace length, gas, caller, event data and poststate. The checks include an original witness reused after a read value changed.

### Distinguish a syscall attempt from a committed effect

`attempted_writes` includes every storage write request, even a failed write of zero. A failed read contributes nothing. `attempted_events` includes every event request, even when the event syscall runs out of gas. In Lean, `Op.key` and `Op.publication` identify only the successful tentative writes and emissions. A panic rolls back even those successful operations. `committed_events` counts the increase in the actual event log. Keep the full world for checking rollback.

The command above with `--controls` checks a separate history on the original class. It starts with payer 11 holding ten units and a grant of five to spender 33. Each call requests one unit and has a step limit of 1,024. The initial event and storage survive every call. Each economic check passes, each call panics and no event commits.

| Method and first failed request | Budget | Attempted writes | Tentative writes | Attempted events |
| --- | ---: | ---: | ---: | ---: |
| Transfer, first balance read | 159770 | 0 | 0 | 0 |
| Approve, low grant write | 65440 | 1 | 0 | 0 |
| Approve, high grant write | 70440 | 2 | 1 | 0 |
| Approve, event after both grant writes | 75440 | 2 | 2 | 1 |

To see these four rows in the public report, generate the same history in the trusted checkout and rerun the spending command with `--history "$work/attempts.json"`.

```sh
python3 -I -B - >"$work/attempts.json" <<'PYTHON'
from pathlib import Path
import sys
sys.path.insert(0, str(Path("tools").resolve()))
from test_metered_oz_spend import attempt_controls, canonical
sys.stdout.buffer.write(canonical(attempt_controls()))
PYTHON
```

**Receipt compatibility.** Earlier spending reports counted only successful syscalls in the attempt fields. Replay affected histories before comparing these fields. The JSON layout and proof statements stay the same. The spending `driver_sha256` changes, including its use as `spend_driver_sha256` in other reports. The [mixed history client](MeteredOZMixed.md) also changes `mixed_driver_sha256` because it now shares the classifier. Pin both reviewed driver revisions when consuming that report. The low-limb and full-width payment plans have no failed syscall variant, so their attempt counts already equal their tentative effects.

## What the proofs establish

Import [`MeteredOZSpendHistory`](MeteredOZSpendHistory.lean) in the same environment and open `MeteredOZ.Spend`.

* `target table cls` checks the wrapper ABI, exact selected entries and the CPU obligations for the three bodies. [The scanner](MeteredOZSpendFlow.lean) handles branches and saved return addresses. Its search bound limits which programs it recognizes. It does not bound an adversary's choices in the theorem. A positive result checks the required properties of the image. Exact release identity, including code outside the three paths, comes separately from the artifact and projection pins.
* [`all_witnesses`](MeteredOZSpend.lean) requires this target, the exact public arguments and `MeteredABI.accepts` on the same class, entry and receipt. Any accepted panic has a genuine tag in checked memory, a replayable attempted journal and the entire old world. Every accepted success returns `[1]` and produces exactly the [executable decision](MeteredOZSpendState.lean). `denied` rules out success when this decision returns `none`. `agreement` identifies the outcome and world of any two successes of the same request. It does not identify their gas, trace or memory.
* [`transfer_journal` and `approve_journal`](MeteredOZSpendEntries.lean) and [`transfer_from_journal`](MeteredOZSpendDelegated.lean) recover the exact successful operation sequence. The checked caller is the payer for direct transfers and approvals. Delegated spending uses the payer's grant to the caller. A finite allowance is reduced and the remainder emitted in Approval before Transfer, even for zero. A grant of 2^256−1 skips the allowance writes and Approval. The recipient balance is read after the payer debit.
* [`spend_ledger`, `send_balances` and `send_self`](MeteredOZSpendBounds.lean) relate the resulting balances and allowance to their previous values. Separate debit and credit require disjoint physical balance pairs. A self-transfer preserves the shared balance. Independent allowance accounting also requires its two slots to be disjoint from the balance pairs. There is no hypothesis that two different map arguments yield different keys. Ordered world equality and the `isolated` frame theorem apply without separation.
* `history` gives the exact final world of a successful `MeteredHistory.run` from its typed calls and observed statuses. `supply_preserved` requires the two supply cells outside all touched pairs. `budget` sums committed finite charges until reapproval. The period may contain failed calls or successful calls outside the allowance footprint. The theorem gives no replay protection for zero transfers, an unlimited approval, or a grant large enough to pay twice.

For example, a developer may demonstrate that a short allowance forces rollback even without knowing how far a producer got before failing.

```lean
import MeteredOZSpendHistory
open CairoVM.Contracts.Metered MeteredOZ.Spend

example {table : Table} {q : Request} {r : Receipt} {w : Witness}
    {a b : Account} {n : Amount}
    (image : target table q.cls)
    (args : q.args = dataFrom a.val b.val n)
    (checked : MeteredABI.accepts table q spendEntry r w)
    (short : amountAt q.before (grant a.val q.ctx.caller) < n.value) :
    r.outcome.panic = true ∧ r.after = q.before := by
  have refusal := denied (c := .transferFrom a b n) image args checked
  have no : spendDecision q.before a.val b.val q.ctx.caller n = none := by
    cases step : spendDecision q.before a.val b.val q.ctx.caller n with
    | none => rfl
    | some t =>
      obtain ⟨_,charged,_⟩ := Option.bind_eq_some_iff.mp step
      exact False.elim (Nat.not_le_of_gt short (charge_ok charged).2.1)
  exact ⟨(refusal no).1,(refusal no).2.1⟩
```

## Evidence boundary

The receipt format is `hc-metered-oz-spend/v1`. It lists the raw file digests, VM closure, compiler oracle, checked projection, selected entry metadata, theorem names, claims and transitive Lean axioms. `driver_sha256` hashes the concatenated lines `<sha256>  tools/<filename>\n`, sorted by filename, for `test_metered_oz_spend.py` and the `MeteredOZSpend` Lean modules listed by the driver including its check file. This digest identifies the feature sources. Use the reviewed HC checkout for shared tooling and proof dependencies. A saved report on its own does not check a new class or a new witness.

The release check uses the compiler reader and `hc-oracle` to lower the pinned Sierra again and compares the result to the supplied compiled class. The class projection covers all 8604 words, 19 entries and 40 System sites. The Lean proofs use the existing metered testing profile with Pedersen and range-check builtin semantics. The checker audits the named theorems for transitive dependencies within `propext`, `Classical.choice` and `Quot.sound`. Reproduction relies on the reviewed tools, projection and file checks, Lean installation and dependency pins.

The remaining gaps include universal progress, exact panic reasons and costs, source-to-Sierra and Sierra-to-CASM correctness, optimizations, other entry points such as `transferFrom`, owner authorization external to the caller field, deployment and mainnet transaction semantics. The example receipts and negative checks are finite observations. None enters the proof of the universal spending law.
