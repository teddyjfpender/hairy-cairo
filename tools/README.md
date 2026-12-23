# tools

Python 3 (standard library only). Always run isolated: `python3 -I tools/<script>.py`.

| Script | Purpose |
|--------|---------|
| `lint_structure.py` | `make lint-structure`: rules LAYOUT, DEP-1 to DEP-10, MANIFEST, FORGERIES, COST-TABLE, PYTHON (docs/spec/11 §11.3), and REQ-SND-1 (README states the trust base is a target while `check_sound` is unproved) |
| `lean-allowlist.txt` | reviewed exceptions to the Lean trust rule (empty) |
| `axiom_audit.lean` | `make audit-axioms`: every theorem and definition in spec/ and checker/ depends only on `propext`, `Classical.choice`, `Quot.sound`; no `opaque` constants |
| `run_checker_tests.py` | `hc-check` accepts `checker/test/accept`, rejects `checker/test/reject` |
| `measure_rc_plan.py` | diagnostic only: run `hc-check sierra-casm-rc-plan` on every corpus case (reference and native) and split the release `range_check` rows into stage B, stage A only and neither, and count the rows whose program passes the proved check `rcValidB` (`checked`) with the statements that fail it, and the rows whose program passes the kernel's full segment check (`segment`, `Report.rcSegment`, consumed by `V1.check_rc`). Decodes the emitted bytecode independently and requires each path of a path-dependent site to use exactly the cells the plan counts, none past the pointer it hands on. Discharges nothing |
| `check_lean_vm.py` | [Cross-check closed and open execution](../docs/spec/cairo-vm-lean.md) with the separate Lean Cairo VM and optionally OCaml |
| `lean_execution.py` | produce an untrusted closed execution witness from a prepared cairo-vm-lean checkout and a hint-free CASM file |
| `check_contracts.py` | `make contract-qualification`: run every 2.22.0 corpus execution once, check the [opt-in contracts](../docs/spec/02-trust-base.md) on it and write `contract-qualification.json`; evidence for the tested runs, not a proof for all runs |
| `cairo_vm_lean_contracts.lean` | the separately pinned cairo-vm-lean judging the same builtin segments and hint-free images for `check_contracts.py` |
| `test_contract_report.py` | refuse forged segment tables and memories, and reports that do not match their coverage file |
| `check_matching.py`, `check_matching.lean` | [Relocation witnesses](../docs/spec/22-simulation.md#229-lowered-blocks-against-sierra) for native Lowered blocks: produce, check and forge them on the focused programs or the whole corpus, and certify those that the semantic gate accepts. Not part of `make check` |
| `check_gas.py` | compare metered registry claims and all gas amounts against the pinned oracle and Lean, add `--check-driver` for strict publication checks |
| `check_strict.py` | replay complete builds from both front ends and reject stale receipts, disagreement and overlapping outputs |
| `check_budgets.py` | locate witnessed gas transitions near the ordinary output for native and pinned Sierra, then compare both at identical budgets |
| `test_budgets.py` | exercise transition search and reject losses of individual gas or outcome matches |
| `check_scarb.py` | build a workspace from the 19 pinned Cairo examples and a local consumer through both backends, then verify and execute |
| `package_preview.py` | prepare and independently inspect an unsigned host package, then exercise relocated tools during creation |
| `test_package.py` | reject altered, absent, repeated, linked and unexpected archive members |
| `check_target.lean`, `check_target.py` | `make test-target`: decide the [target classes](../docs/spec/21-target-progress.md) for the corpus and the artifacts on which the reference prover completes, refuse changed artifacts and plans, replay honest and dishonest memories, run the reference prover against the 2.22.0 runner, compile every program of a class again under another name and with one more function, and classify programs of one line on every integer type. `make test-target` compares the result with `target_classes.json` |
| `check_starknet_host.py`, `check_starknet_host.lean`, `starknet_host_script.py` | [the Starknet host](../docs/spec/24-starknet-host.md): replay recorded transactions of the 2.22.0 runner on the Lean host, and change that host in one place per trial (`make test-host`). With `--runner`, generate and record them again (`make test-runners`) |
| `check_contract_class.py`, `check_contract_class.lean` | [compiled contract classes](../docs/spec/24-starknet-host.md#248-compiled-contract-classes) (`make test-contract-class`): certify two contracts, replay finished runs and refuse changed classes. With `--class`, report on class files entry point by entry point; with `--erc20`, compare the pinned OpenZeppelin class with its expected answers |
| `check_type_sizes.py` | `make conform`: `hc-check type-sizes` equals `hc-oracle type-sizes` (upstream) on every corpus program |
| `gen_libfuncs.py` | (re)generates `libfuncs/<id>/` from the upstream libfunc id list |
| `fetch_corelib.py` | downloads and verifies the v2.19.6 corelib into `~/.cache/hairy-cairo/` and checks every cached file with `--verify-only` |
| `check_corelib.py` | extracts the pinned archive in a temporary directory and tests missing, altered, extra and linked files offline |
| `_common.py` | shared helpers |
