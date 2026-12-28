# tools

Python 3 (standard library only). Always run isolated: `python3 -I tools/<script>.py`.

| Script | Purpose |
|--------|---------|
| `lint_structure.py` | `make lint-structure`: rules LAYOUT, DEP-1 to DEP-10, MANIFEST, FORGERIES, COST-TABLE, PYTHON, TRACKED (docs/spec/11 §11.3), and REQ-SND-1 (README states the trust base is a target while `check_sound` is unproved), and PARTIAL (only `make quick` runs a part of a test) |
| `storage_layout.py` | [Export storage](../docs/reference/storage-layout.md) from one Scarb class and match selected paths to ordered stock VM effects |
| `oz_erc20.py` | Check that a file is the [pinned OpenZeppelin ERC20 class](../conformance/openzeppelin-erc20/README.md), or build that class again from its source |
| `check_openzeppelin.py`, `check_openzeppelin.lean` | `make test-openzeppelin` and `make conform`: check the premises of the [summaries of the OpenZeppelin ERC20](../docs/spec/25-improvement.md#complete-summaries-of-a-real-token) for the original and the optimized class, refuse three broken classes, and compare the summaries with recorded calls. The Lean file alone also checks [your own optimized class](../docs/guide/properties.md#what-you-get). `--write` replaces the Lean literal and `conformance/openzeppelin-erc20/summaries.json`, and with `--runner` also `recorded.json` |
| `test_calls.py` | `make test-lean`: the [format of a call](../docs/guide/properties.md) imports nothing and compiles with this Lean release and with 4.23.0-rc2, if that one is installed |
| `test_lean_project.py` | `make test-lean`: the [example of a Lean project](../docs/guide/lean-project.md) builds with this checkout and uses only the axioms of Lean |
| `check_lean_map.py` | `make lint` and `make test-lean`: the [map of the Lean code](../docs/reference/lean-map.md) names every folder, and its theorems exist |
| `oz_multisig.py`, `registry_history.py`, `test_oz_multisig.py` | [Check a signer rotation](../docs/reference/storage-layout.md#review-a-multisig-rotation) on one OpenZeppelin release and test altered observations |
| `quick.py` | `make quick`: build what changed, run the tests that fit and say what did not run. No gate |
| `test_quick.py` | the rules of `quick.py` name files and groups that exist, a failure is never lost, and a partial run says that it is one |
| `persona_loop/` | the script, personas and queue of the [persona loops](../docs/reference/persona-loops.md); nothing in the gate uses them |
| `test_lint_structure.py` | build output, a compiled program, a very large file and a private path are refused when git tracks them |
| `lean-allowlist.txt` | reviewed exceptions to the Lean trust rule (empty) |
| `axiom_audit.lean` | `make audit-axioms`: every theorem and definition in spec/ and checker/ depends only on `propext`, `Classical.choice`, `Quot.sound`; no `opaque` constants |
| `run_checker_tests.py` | `hc-check` accepts `checker/test/accept`, rejects `checker/test/reject`, and has no part of the Lean compiler in it |
| `measure_rc_plan.py` | diagnostic only: run `hc-check sierra-casm-rc-plan` on every corpus case (reference and native) and split the release `range_check` rows into stage B, stage A only and neither, and count the rows whose program passes the proved check `rcValidB` (`checked`) with the statements that fail it, and the rows whose program passes the kernel's full segment check (`segment`, `Report.rcSegment`, consumed by `V1.check_rc`). Decodes the emitted bytecode independently and requires each path of a path-dependent site to use exactly the cells the plan counts, none past the pointer it hands on. Discharges nothing |
| `check_lean_vm.py` | [Cross-check closed and open execution](../docs/spec/cairo-vm-lean.md) with the separate Lean Cairo VM and optionally OCaml |
| `check_vm_agreement.py` | `make test-vm-agreement`: compile our step model and cairo-vm-lean in one Lean build and check the [comparison](../docs/spec/23-machine-models.md) in `vm_agreement/` |
| `test_vm_agreement.py` | Check the two reviewed agreement source sets and reject a changed digest or module count before compilation |
| `lean_execution.py` | produce an untrusted closed execution witness from a prepared cairo-vm-lean checkout and a hint-free CASM file |
| `check_contracts.py` | `make contract-qualification`: run every 2.22.0 corpus execution once, check the [opt-in contracts](../docs/spec/02-trust-base.md) on it and write `contract-qualification.json`; evidence for the tested runs, not a proof for all runs |
| `cairo_vm_lean_contracts.lean` | the separately pinned cairo-vm-lean judging the same builtin segments and hint-free images for `check_contracts.py` |
| `test_contract_report.py` | refuse forged segment tables and memories, and reports that do not match their coverage file |
| `check_front_passes.py` | `make front-passes`: compare the [optional front-end passes](../docs/spec/15-front-end.md#optional-passes), alone and together, with the pinned compiler and the default output on results, panics, gas and budgets, and check the [facts](../docs/spec/19-facts.md) of every program |
| `check_matching.py`, `check_matching.lean` | [Relocation witnesses](../docs/spec/22-simulation.md#229-lowered-blocks-against-sierra) for native Lowered blocks: produce, check and forge them on the focused programs or the whole corpus, and certify those that the semantic gate accepts. Not part of `make check` |
| `check_gas.py` | compare metered registry claims and all gas amounts against the pinned oracle and Lean, add `--check-driver` for strict publication checks |
| `check_strict.py` | replay complete builds from both front ends and reject stale receipts, disagreement and overlapping outputs |
| `test_certify.py` | `make conform`: replace each tool of [`hc certify`](../docs/certify.md) by one that forges, truncates, crashes or hangs, and check that the report claims nothing more. It also gives the check of contract classes files that do not belong together |
| `test_public_interface.py` | `make conform`: pin the claims, formats, fields and receipts that other programs read from `hc version`, `hc certify` and `hc-check`, on one Cairo file and one contract class |
| `certify_coverage.py` | `make conform`: run `hc certify` on the corpus, on the pinned Starknet classes and on `conformance/official`, and compare the claims and refusals with `conformance/certify-coverage.json`. `--write` replaces the file |
| `cell_kinds.py` | Propose what each cell of a compiled program holds. Not trusted: `Cert.ok` checks it in Lean ([23.7](../docs/spec/23-machine-models.md#237-programs-with-calls-loops-and-arrays)) |
| `cell_kinds_coverage.py`, `check_cell_kinds.lean` | `make cell-kinds`: run this check on the corpus and the pinned Starknet classes, and compare the result with `conformance/cell-kinds.json` and the generated `CellsPrograms.lean`. `--write` replaces both |
| `source_frontier.py`, `_cairo_needs.py` | `make conform` and `make source-frontier`: list every reason why a program has no claim from Cairo source to CASM, [rank the missing pieces](../docs/spec/source-frontier.md), and compare with `conformance/source-frontier.json`. A plan, not evidence |
| `test_source_frontier.py` | the ranking, the record and its page, and one small text for each piece that the reader in Lean must refuse |
| `test_docs.py` | `make lint-structure`: check every link, the coverage numbers in the README and in [What verification covers](../docs/reference/coverage.md), and that the guide explains every word of a report. `make conform` and `make test-docs`: run the commands of the guide and compare what they print, also those of the path for a contract one page after another in one shell. `--write` replaces the numbers and the output |
| `test_gas.py` | `make conform`: run [`hc gas`](../docs/gas.md) on saved Starknet Foundry traces, compare the sums, and check that damaged traces and reports give the documented exit codes |
| `test_advise.py` | `make conform`: run [`hc advise`](../docs/advise.md) on saved traces, compare every patch and estimate with a recorded measurement, and check the places where an edit would be wrong |
| `test_bound.py` | `make conform`: compare the limits of [`hc bound`](../docs/bound.md) with calls that Starknet Foundry measured and with random calls on the Cairo runner, and check that `hc-check gas-limit` refuses limits that are too low. With class files it gives random calls to those |
| `check_review_command.py` | `make conform`: plant changes in a small project, and check that [`hc review`](../docs/guide/review-a-pull-request.md) shows each one with the right strength. A part that fails, an old class file and an accepted answer with new code must not look good |
| `gen_bound_fixture.py` | needs Starknet Foundry: write the classes and the gas report for `test_bound.py` |
| `gen_advice_fixture.py` | needs Starknet Foundry: write the saved traces and measurements for `test_advise.py` |
| `gen_core_pure.py` | write the list of core functions that cannot reach storage, for `hc advise`; `--check` compares |
| `gen_gas_fixture.py` | needs Starknet Foundry: write the saved traces for `test_gas.py` |
| `gen_gas_prices.py` | needs a network: write the Starknet price tables of `hc gas` from the published blockifier crates; `--check` compares |
| `check_budgets.py` | locate witnessed gas transitions near the ordinary output for native and pinned Sierra, then compare both at identical budgets |
| `test_budgets.py` | exercise transition search and reject losses of individual gas or outcome matches |
| `check_scarb.py` | build a workspace from the 19 pinned Cairo examples and a local consumer through both backends, then verify and execute |
| `install.py` | `make install` and `make doctor`: check the exact toolchain versions, then build and [install](../docs/guide/install.md) the tools a user needs, without test suites |
| `test_install.py` | with fake toolchains, check that missing and wrong versions are reported before any build |
| `dist.py` | `make dist`: build the archive of [the download page](../docs/guide/download.md) with all licences and digests, refuse paths of the build machine, and run `check_dist.py` |
| `check_dist.py` | check the files of such an archive, then follow the download page and the guide with an empty HOME and without toolchains, from the installation to the removal |
| `test_dist.py` | with small files, check that a private path, an unknown licence, a missing licence text and a changed archive are refused |
| `_notices.py` | collect the licences of the Rust crates, the Haskell packages and the Lean runtime in the programs |
| `dist_linux.sh` | `make dist` for Linux in containers. **Nobody has run it yet** |
| `package_preview.py` | prepare and independently inspect an unsigned host package, then exercise relocated tools during creation |
| `test_package.py` | reject altered, absent, repeated, linked and unexpected archive members |
| `check_target.lean`, `check_target.py` | `make test-target`: decide the [target classes](../docs/spec/21-target-progress.md) for the corpus and the artifacts on which the reference prover completes, refuse changed artifacts and plans, replay honest and dishonest memories, run the reference prover against the 2.22.0 runner, compile every program of a class again under another name and with one more function, classify programs of one line on every integer type, and refuse wrong, missing, additional and exchanged panic words in code and in accepted memories. `make test-target` compares the result with `target_classes.json` |
| `test_operation_workbench.py` | `make check-operations`: `hc op` on its samples and proofs, and on seeded mistakes that must fail at the right line |
| `check_starknet_host.py`, `check_starknet_host.lean`, `starknet_host_script.py` | [the Starknet host](../docs/spec/26-starknet-host.md): replay recorded transactions of the 2.22.0 runner on the Lean host, and change that host in one place per trial (`make test-host`). With `--runner`, generate and record them again (`make test-runners`) |
| `check_contract_class.py`, `check_contract_class.lean` | [compiled contract classes](../docs/spec/26-starknet-host.md#268-compiled-contract-classes) (`make test-contract-class`): certify two contracts, replay finished runs and refuse changed classes. With `--class`, report on class files entry point by entry point; with `--erc20`, compare the pinned OpenZeppelin class with its expected answers |
| `check_contract_source.py`, `check_contract_source.lean` | [entry points of contracts](../docs/spec/24-source-to-sierra.md#248-entry-points-of-contracts) (`make test-contract-source`): compare contracts, as written in Cairo, with their classes, refuse changed ones, and compare sequences of calls with the official runner |
| `check_source_calls.py` | Part of `make test-openzeppelin`: compare the source of the OpenZeppelin ERC20 with its optimized class and with the original in one command, refuse other classes, sources and entry points, and find all premises of the [theorem](../docs/spec/24-source-to-sierra.md#2485-from-the-source-to-optimized-casm) for finished runs |
| `cross_check_contract.py` | Compare a class with its Cairo source, and cross-check our reading with the class that the official compiler makes from the same files ([decision 0079](../docs/adr/0079-components-from-source.md)) |
| `check_type_sizes.py` | `make conform`: `hc-check type-sizes` equals `hc-oracle type-sizes` (upstream) on every corpus program |
| `gen_libfuncs.py` | (re)generates `libfuncs/<id>/` from the upstream libfunc id list |
| `fetch_corelib.py` | downloads and verifies the v2.22.0 corelib into `~/.cache/hairy-cairo/` and checks every cached file with `--verify-only` |
| `check_corelib.py` | extracts the pinned archive in a temporary directory and tests missing, altered, extra and linked files offline |
| `_common.py` | shared helpers |
| `_groups.py` | the groups of a slow test script: `--list`, `--only`, and several at the same time (`HC_CHECK_JOBS`) |
| `_stand_in.py` | the program that takes the place of a tool in `test_certify.py` and changes its answer |
