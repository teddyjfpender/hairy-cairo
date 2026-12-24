# hairy-cairo: one entry point for every build, lint, test, conformance and benchmark step.
#
#   make install  check the prerequisites, then build and install the tools a user needs
#   make doctor   check the prerequisites only
#   make setup    once: verify corelib and prepare locked Rust, Haskell and Lean dependencies
#   make check    lint + every build + axiom audit + every test + conformance  (the gate)
#   make ci       check and qualify a relocatable host preview in a clean checkout
#   make package  build and validate the local preview only
#   make bench    scoreboard in bench/results/
#   make forge    regenerate the 2.22.0 Sierra->CASM forgery recipes (review the diff)
#   make legacy-2.19.6  opt-in checks of the legacy Cairo 2.19.6 profile (not part of check)
#
# Cairo 2.22.0 is the only supported target. 2.19.6 is legacy, outside the release
# gate and pending removal; every 2.19.6 step lives in legacy-2.19.6, the only
# target that builds or runs the legacy oracle (rs-legacy).
#
# Python always runs isolated (-I); tools/lint_structure.py enforces it.

SHELL := /bin/bash
.SHELLFLAGS := -euo pipefail -c
.DEFAULT_GOAL := help
.DELETE_ON_ERROR:

PYTHON  := python3 -I
CARGO   := cargo
CARGO_OFFLINE ?= --offline
CABAL   := cabal
LAKE    := lake

# make -j1 check HC_CHECK_JOBS=1 limits inner pools as well as Make.
ifneq ($(strip $(HC_CHECK_JOBS)),)
export HC_CHECK_JOBS
export CARGO_BUILD_JOBS ?= $(HC_CHECK_JOBS)
export RUST_TEST_THREADS ?= $(HC_CHECK_JOBS)
export RAYON_NUM_THREADS ?= $(HC_CHECK_JOBS)
export LEAN_NUM_THREADS ?= $(HC_CHECK_JOBS)
CABAL_JOBS := -j$(HC_CHECK_JOBS)
endif

# GHC 9.6.6's rts points at the Command Line Tools SDK, whose stubs the Xcode linker cannot read
# on this machine; link Haskell with the Command Line Tools instead (see hs/README.md).
HS_ENV :=
ifeq ($(shell uname -s),Darwin)
ifneq ($(wildcard /Library/Developer/CommandLineTools/usr/bin/ld),)
HS_ENV := DEVELOPER_DIR=/Library/Developer/CommandLineTools
endif
endif

RS_BIN     := rs/target/release
HC_ORACLE  := $(RS_BIN)/hc-oracle
LEGACY_BIN := rs/oracle-219/target/release
HC_LEGACY  := $(LEGACY_BIN)/hc-oracle-219
HC_CONFORM := $(RS_BIN)/hc-conform
HC_BENCH   := $(RS_BIN)/hc-bench
HC         := $(RS_BIN)/hc
HC_CHECK   := checker/.lake/build/bin/hc-check
HC_HS       = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-hs)

HC_SYNTAX   = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-syntax)
HC_OPT      = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-opt:exe:hc-opt)
HC_O2       = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-o2)
HC_POWER    = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-power)
HC_UNROLL   = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-unroll)
HC_PRODUCT  = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-product)
HC_SUPEROPT = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-superopt)
HC_FOLD     = $(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline hc-fold)

# The programs that make install installs. The commands in the guide use only these.
USER_TOOLS  = $(HC) $(HC_CHECK) $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_HS) $(HC_OPT) $(HC_O2) $(HC_POWER) \
              $(HC_UNROLL) $(HC_FOLD) $(HC_PRODUCT) $(HC_SUPEROPT)

LEGACY_CORPUS := conformance/corpus
CORPUS     := build/targets/2.22.0/corpus
PROFILE    := conformance/profiles/2.22.0
FORGERIES  := conformance/forgeries
COST_TABLE := bench/cost-tables/stwo-cairo-v0.json
SCOREBOARD := bench/results/baseline-upstream-2.19.6.json
RECIPES    := $(FORGERIES)/sierra-casm
LEGACY_RECIPES := $(FORGERIES)/sierra-casm-2.19.6
SCRATCH    := build/conform
CERTS      := $(SCRATCH)/certs

.PHONY: help install doctor need-python setup check-corelib lean audit-axioms hs rs lint lint-rs lint-hs lint-structure test test-rs \
        test-hs test-lean test-runners test-source test-products test-assurance test-ocaml test-cairo-vm-lean test-vm-agreement test-host test-publication test-docs write-docs assurance-coverage \
        test-target obligation-frontier corpus conform bench check ci readiness proof-gaps call-ready package libfuncs pin-corpus forge clean runners fuzz-o2 \
        legacy-2.19.6 setup-legacy rs-legacy forge-legacy

help:
	@echo "targets: install doctor setup lean audit-axioms hs rs lint test test-runners test-source test-products test-assurance test-ocaml test-cairo-vm-lean test-vm-agreement test-host test-publication test-docs write-docs assurance-coverage contract-qualification obligation-frontier conform bench check ci readiness call-ready package libfuncs pin-corpus forge clean runners fuzz-o2 legacy-2.19.6 setup-legacy rs-legacy forge-legacy"

## install: check the prerequisites, then build and install the tools in PREFIX/bin (default build/bin).
## No test suite is built. JOBS=N limits parallel work, OFFLINE=1 forbids downloads (docs/guide/install.md).
install: need-python
	@$(PYTHON) tools/install.py $(if $(PREFIX),--prefix "$(PREFIX)") $(if $(JOBS),--jobs $(JOBS)) $(if $(OFFLINE),--offline)

need-python:
	@command -v $(firstword $(PYTHON)) >/dev/null || { echo "error: Python is missing. Install version 3.12 or newer from https://www.python.org/downloads/" >&2; exit 1; }

## doctor: report missing or wrong prerequisites, and how to get them. Builds nothing.
doctor: need-python
	@$(PYTHON) tools/install.py --check-only

## setup: warm the caches for the offline gate. Resolve the 2.22.0 compiler under
## rs/rust-toolchain.toml, including the independent VM runners. setup-legacy also
## resolves the legacy 2.19.6 oracle for legacy-2.19.6 (optional).
setup:
	$(PYTHON) tools/fetch_corelib.py --all
	$(PYTHON) tools/fetch_scarb.py
	cd rs && $(CARGO) fetch --locked
	cd rs && $(CARGO) fetch --locked --manifest-path ../bench/o1/runner/Cargo.toml
	cd rs && $(CARGO) fetch --locked --manifest-path ../bench/o2/runner/Cargo.toml
	cd spec && $(LAKE) --version
	cd hs && ( $(HS_ENV) $(CABAL) build $(CABAL_JOBS) --offline --only-dependencies all || \
	  { $(HS_ENV) $(CABAL) update && $(HS_ENV) $(CABAL) build $(CABAL_JOBS) --only-dependencies all; } )
	@command -v hlint >/dev/null || echo "note: hlint not installed (optional)"
	@command -v ormolu >/dev/null || echo "note: ormolu not installed (optional)"

setup-legacy:
	cd rs && $(CARGO) fetch --locked --manifest-path oracle-219/Cargo.toml

check-corelib:
	$(PYTHON) tools/fetch_corelib.py --verify-only --all
	$(PYTHON) tools/check_corelib.py --all

## lean: build spec and checker with warnings as errors
lean:
	cd spec && $(LAKE) build --wfail
	cd checker && $(LAKE) build --wfail hc-check HairyCairoChecker.SierraCasm.Terminal

## audit-axioms: every theorem in spec/ and checker/ uses only propext, Classical.choice, Quot.sound
audit-axioms: lean
	$(PYTHON) tools/check_trusted_base.py
	cd checker && $(LAKE) env lean -DwarningAsError=true ../tools/axiom_audit.lean

## hs: build every Haskell package (-Wall -Werror lives in each .cabal)
hs:
	cd hs && $(HS_ENV) $(CABAL) build $(CABAL_JOBS) --offline all

## rs: build the Rust workspace (release binaries are what conform and bench run)
rs:
	cd rs && $(CARGO) build $(CARGO_OFFLINE) --locked --release --workspace

## rs-legacy: the legacy 2.19.6 oracle workspace, used only by legacy-2.19.6
rs-legacy:
	cd rs && $(CARGO) build $(CARGO_OFFLINE) --locked --release --workspace --manifest-path oracle-219/Cargo.toml

## lint: structure rules, formatting, clippy, GHC warnings, optional Haskell linters
lint: lint-structure lint-rs lint-hs

lint-structure:
	$(PYTHON) tools/lint_structure.py
	$(PYTHON) tools/test_package.py
	$(PYTHON) tools/test_install.py
	$(PYTHON) tools/test_lean_policy.py
	$(PYTHON) tools/test_docs.py

lint-rs:
	cd rs && $(CARGO) fmt --all -- --check
	cd rs && $(CARGO) clippy $(CARGO_OFFLINE) --locked --workspace --all-targets -- -D warnings

lint-hs: hs
	@if command -v hlint >/dev/null; then hlint hs; else echo "hlint not installed; skipped"; fi
	@if command -v ormolu >/dev/null; then \
	  find hs -name '*.hs' -not -path '*/dist-newstyle/*' -print0 | xargs -0 ormolu --mode check; \
	else echo "ormolu not installed; skipped"; fi

## test: every test-suite
test: test-rs test-hs test-lean test-runners test-assurance

# The registry tests execute the release oracle. A parallel build must finish
# replacing it first, or the tests can compare against stale certificates.
test-rs: rs check-corelib
	cd rs && $(CARGO) test $(CARGO_OFFLINE) --locked --workspace

test-runners: rs runners
	cd rs && CARGO_TARGET_DIR=$(abspath $(RUNNERS)) $(CARGO) test $(CARGO_OFFLINE) --locked --release --manifest-path ../bench/o2/runner/Cargo.toml

# Cabal build and test share dist-newstyle, including GHC temporary files.
test-hs: hs rs lean check-corelib
	cd hs && $(HS_ENV) HC_CHECK=$(abspath $(HC_CHECK)) $(CABAL) test $(CABAL_JOBS) --offline all

test-lean: lean
	cd checker && $(LAKE) env lean -DwarningAsError=true ../tools/check_source_contract.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true ../tools/check_rc_plan.lean
	cd checker && lake env lean --run ../tools/check_vm_operations.lean
	$(PYTHON) tools/run_checker_tests.py $(HC_CHECK)
	$(PYTHON) $(FORGERIES)/review/forge.py --check $(HC_CHECK)

## corpus: regenerate and validate the current profile against the committed artifact hashes.
corpus: rs check-corelib
	$(PYTHON) tools/release_corpus.py --conform $(HC_CONFORM)

# The reference version determines the historical observation, never the native value.
# The gate checks the 2.22.0 release profile only; legacy-2.19.6 checks the legacy one.
test-source: hs rs lean check-corelib
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_source_contract.lean \
	  2.22.0 "$(abspath $(HC_ORACLE))" "$(abspath $(HC_HS))" "$(abspath $(HC))"

## test-assurance: independent semantics, actual translations, mutants and recorded model traces.
## Trusted inputs come from this checkout. No external VM, Node or network is needed by default.
CLOSED_TOOLS = --checker $(abspath $(HC_CHECK)) --hs "$(abspath $(HC_HS))" --rust $(abspath $(HC)) \
  --current $(abspath $(HC_ORACLE))
LEGACY_CLOSED_TOOLS = $(CLOSED_TOOLS) --legacy $(abspath $(HC_LEGACY))
## test-products: check Haskell and Rust releases against the same independent source.
test-products: hs rs lean check-corelib
	$(PYTHON) tools/check_products.py --checker $(HC_CHECK) --hs "$(HC_HS)" --rust $(HC) \
	  --report $(SCRATCH)/products.json

test-assurance: test-source test-products test-host test-publication
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_forwarding.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true ../tools/check_resources.lean
	$(PYTHON) tools/check_gas_model.py
	$(PYTHON) tools/check_dictionary_model.py
	$(PYTHON) tools/check_control_flow.py
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_range_prefix.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_allocator_sites.lean
	$(PYTHON) tools/check_dishonest_memory.py --oracle $(HC_ORACLE) --hc $(HC)
	$(PYTHON) tools/check_arena_validation.py --oracle $(HC_ORACLE)
	$(PYTHON) tools/check_array_contents.py --oracle $(HC_ORACLE) --corpus $(CORPUS)
	cd checker && $(LAKE) env lean -DwarningAsError=true ../tools/check_trust_policy.lean
	$(PYTHON) tools/check_open_add.py "$(HC_HS)" $(HC_CHECK) $(HC) --oracle $(HC_ORACLE)
	$(PYTHON) tools/check_end_to_end.py $(HC_ORACLE)
	$(PYTHON) tools/check_air_coverage.py $(HC_ORACLE) $(CORPUS)
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_signed_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_boolean_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_bounded_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_bounded_arithmetic.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_store_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_store_result.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_struct_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_structural_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_scalar_constants.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_step_rules.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_automatic_book.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_automatic_safe.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_pair_constants.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_enumeration_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_type_info.lean $(abspath $(CORPUS))
	$(PYTHON) tools/test_generic_ops.py
	HC_ORACLE=$(abspath $(HC_ORACLE)) $(PYTHON) tools/test_generic_packets.py
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_jump_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_cast_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_word_witness.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_tracking_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_frame_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_array_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_linear.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_local_store_math.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_store_cursor.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_operation_coverage.lean
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_gas_composition.lean
	$(PYTHON) tools/check_call_sites.py $(HC_ORACLE) --corpus $(CORPUS) --checker $(HC_CHECK) \
	  --hs "$(HC_HS)" --rust $(HC)
	$(PYTHON) tools/test_returned_calls.py
	$(PYTHON) tools/check_math_coverage.py
	$(PYTHON) tools/check_math_mutations.py
	$(PYTHON) tools/check_source_mutations.py
	$(PYTHON) tools/test_qualification.py
	$(PYTHON) tools/test_release_coverage.py
	$(PYTHON) tools/test_obligation_frontier.py
	$(PYTHON) tools/test_call_ready.py
	$(PYTHON) tools/test_contract_qualify.py $(HC_CHECK)
	$(PYTHON) tools/test_contract_report.py
	$(PYTHON) tools/check_lean_policy.py $(HC_ORACLE) $(HC) "$(HC_HS)" $(HC_CHECK)
	$(PYTHON) tools/check_automatic.py "$(HC_HS)" $(HC_CHECK) $(HC)
	$(PYTHON) tools/check_derived.py $(CLOSED_TOOLS) --report $(SCRATCH)/derived.json
	$(PYTHON) tools/check_derived_source.py --checker $(abspath $(HC_CHECK)) --oracle $(abspath $(HC_ORACLE)) \
	  --hs "$(abspath $(HC_HS))" --rust $(abspath $(HC)) --report $(SCRATCH)/derived-source.json
	$(PYTHON) tools/check_token_components.py
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_typed_option.lean
	$(PYTHON) tools/test_automatic_coverage.py
	$(PYTHON) tools/test_semantic_coverage.py
	$(PYTHON) tools/test_safe_coverage.py
	$(PYTHON) tools/test_typed_runs.py
	$(PYTHON) tools/test_native_outcomes.py
	$(PYTHON) tools/test_entry_coverage.py
	$(PYTHON) tools/test_funded_coverage.py
	$(PYTHON) tools/test_cursor_coverage.py
	$(PYTHON) tools/check_closed.py $(CLOSED_TOOLS)

test-host: lean
	$(PYTHON) tools/check_token_mutations.py
	$(PYTHON) tools/check_token.py $(TOKEN_ASSURANCE_ARGS)
	$(PYTHON) tools/check_token_storage.py $(TOKEN_STORAGE_ARGS)
	$(PYTHON) tools/check_host.py --mutate-spec $(HOST_ASSURANCE_ARGS)

test-publication: hs rs lean check-corelib
	$(PYTHON) tools/check_publication.py --hc $(HC) --checker $(HC_CHECK) --hs "$(HC_HS)" \
	  --oracle $(HC_ORACLE) $(PUBLICATION_ARGS)

## test-ocaml: run independently, including the shared incorrect translations.
test-ocaml: hs rs lean check-corelib
	@test -x "$(HC_OCAML_VM)" || { echo "Set HC_OCAML_VM to the OCaml Cairo VM executable" >&2; exit 2; }
	$(PYTHON) tools/check_control_flow.py --ocaml "$(HC_OCAML_VM)"
	$(PYTHON) tools/check_closed.py $(CLOSED_TOOLS) --ocaml "$(HC_OCAML_VM)"

## test-cairo-vm-lean: replay in an isolated, separately pinned Lean VM.
## HC_OCAML_VM also compares every instruction in the plain VM runs.
test-cairo-vm-lean: hs rs lean check-corelib corpus
	@test -d "$(HC_CAIRO_VM_LEAN)" || { echo "Set HC_CAIRO_VM_LEAN to the prepared VM checkout" >&2; exit 2; }
	$(PYTHON) tools/check_lean_vm.py --vm-root "$(HC_CAIRO_VM_LEAN)" $(CLOSED_TOOLS) \
	  $(if $(strip $(HC_OCAML_VM)),--ocaml "$(HC_OCAML_VM)")

## test-vm-agreement: compile our step model and cairo-vm-lean in one Lean build and compare them.
test-vm-agreement:
	@test -d "$(HC_CAIRO_VM_LEAN)" || { echo "Set HC_CAIRO_VM_LEAN to the prepared VM checkout" >&2; exit 2; }
	$(PYTHON) tools/check_vm_agreement.py "$(HC_CAIRO_VM_LEAN)"

## assurance-coverage: receiving a complete backend receipt alone never counts as typed.
## metered-coverage.json is the 2.22.0 release report that production-preflight evaluates.
assurance-coverage: hs lean corpus
	mkdir -p $(SCRATCH)
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_signed.lean ../$(CORPUS)
	$(PYTHON) tools/check_vm_contracts.py --oracle $(HC_ORACLE) --hc $(HC) --hs "$(HC_HS)"
	$(PYTHON) tools/check_dictionary_runs.py --oracle $(HC_ORACLE) --hc $(HC) --hs "$(HC_HS)"
	$(PYTHON) tools/check_automatic_coverage.py --current $(CORPUS) --hs "$(HC_HS)" --rust $(HC) \
	  --report $(SCRATCH)/metered-coverage.json
	$(PYTHON) tools/check_class_binding.py --oracle $(HC_ORACLE) --checker $(HC_CHECK) \
	  --report $(SCRATCH)/class-binding.json

## conform: oracle byte-equality; the checker's type sizes against upstream's; differential (each implementation's CASM against the oracle's,
## its v1 certificate against the oracle's byte for byte, and through hc-check); M0 envelopes;
## forgeries (every claimed one must be rejected); the fixed review counterexamples (review 2-4;
## review 4 needs the bench runners, D re-measures when C0_PYTHON is set). Stages an implementation lacks are PENDING and
## programs outside its subset UNSUPPORTED, both reported, not failed (conformance/README.md).
conform: rs hs lean runners check-corelib corpus
	$(PYTHON) tools/check_type_sizes.py $(HC_CHECK) $(HC_ORACLE)
	$(PYTHON) tools/check_sierra.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK)
	$(PYTHON) tools/test_proof_gaps.py
	$(PYTHON) tools/test_external_proofs.py
	$(PYTHON) bench/ecosystem/test_ecosystem.py
	$(PYTHON) bench/backend/test_run.py
	$(PYTHON) tools/test_readiness.py
	$(PYTHON) tools/check_gas.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) --check-driver --report $(SCRATCH)/proof-gaps.json
	$(PYTHON) tools/check_strict.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK)
	$(PYTHON) tools/test_certify.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK)
	$(PYTHON) tools/certify_coverage.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK)
	$(PYTHON) tools/test_docs.py --run $(USER_TOOLS)
	$(PYTHON) tools/check_lir.py --hs $(HC_HS) --checker $(HC_CHECK) --oracle $(HC_ORACLE) --target-cairo 2.22.0 --suite corpus
	$(PYTHON) tools/check_lir_chain.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) --report $(SCRATCH)/lir-chain.json
	$(PYTHON) tools/check_proof_scopes.py $(HC_ORACLE) $(HC_CHECK) $(HC) $(HC_HS)
	$(PYTHON) tools/check_cert_schema.py $(HC_ORACLE) $(HC_CHECK) --report $(SCRATCH)/cert-schema.json
	$(PYTHON) tools/check_registry_forgeries.py $(HC_ORACLE) $(HC_CHECK) --report $(SCRATCH)/registry-forgeries.json
	$(PYTHON) tools/check_syntax.py $(RS_BIN)/hc-parse-dump $(HC_SYNTAX) --corpus $(CORPUS)
	set -euo pipefail; tmp=$$(mktemp -d "$(SCRATCH)/corelib.XXXXXXXX"); \
	  trap 'rm -f "$$tmp/report.json"; rmdir "$$tmp"' EXIT; \
	  $(PYTHON) tools/check_corelib_api.py $(HC_SYNTAX) --check conformance/corelib-api.json \
	    --hs $(HC_HS) --rust $(HC) --oracle $(HC_ORACLE) \
	    --jobs $(or $(HC_CHECK_JOBS),4) --report "$$tmp/report.json" && \
	  mv "$$tmp/report.json" "$(SCRATCH)/corelib-api.json"
	$(PYTHON) tools/check_starknet.py $(HC_SYNTAX) --hs $(HC_HS) --oracle $(HC_ORACLE)
	$(PYTHON) tools/check_entry_costs.py --oracle $(HC_ORACLE) --hs $(HC_HS) --rust $(HC)
	$(PYTHON) tools/check_profiles.py --current $(HC_ORACLE) --rust $(HC) --hs $(HC_HS) --checker $(HC_CHECK)
	$(PYTHON) tools/check_point_constants.py --oracle $(HC_ORACLE) --hs $(HC_HS) --rust $(HC) --checker $(HC_CHECK)
	$(PYTHON) tools/check_enum_v2.py --oracle $(HC_ORACLE) --hs $(HC_HS) --rust $(HC) --checker $(HC_CHECK)
	$(RS_BIN)/hc-backend-bench --rounds 1 $(CORPUS)/*/program.sierra.json > $(SCRATCH)/backend.jsonl
	$(PYTHON) tools/check_release_classes.py --current $(HC_ORACLE) \
	  --hs $(HC_HS) --rust $(HC) --checker $(HC_CHECK) --reports $(SCRATCH)
	$(PYTHON) tools/check_cairo.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK)
	$(PYTHON) tools/check_ir.py $(HC) $(HC_HS) $(RUNNERS)/release/o2-run
	$(PYTHON) tools/test_native_floor.py
	$(PYTHON) tools/check_native.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) $(RUNNERS)/release/o2-run \
	  --strict --floor conformance/native-floor.json --require-gas-parity \
	  --work $(SCRATCH)/native-programs --report $(SCRATCH)/native.json
	$(PYTHON) tools/check_compare.py $(HC_ORACLE) $(HC) $(HC_HS) $(SCRATCH)/native.json $(SCRATCH)/native-programs
	$(PYTHON) bench/portfolio/gas.py $(SCRATCH)/native.json --floor $(PROFILE)/gas.json \
	  --out $(SCRATCH)/gas.json
	$(PYTHON) tools/check_budgets.py $(RUNNERS)/release/o2-run $(SCRATCH)/native.json \
	  $(SCRATCH)/native-programs --floor $(PROFILE)/transitions.json --out $(SCRATCH)/transitions.json
	$(PYTHON) tools/test_budgets.py
	$(PYTHON) tools/check_native_generated.py --oracle $(HC_ORACLE) --hs $(HC_HS) --rust $(HC) --jobs $(or $(HC_CHECK_JOBS),4)
	$(PYTHON) tools/check_projects.py $(HC_ORACLE) $(HC_HS) --jobs $(or $(HC_CHECK_JOBS),3)
	$(PYTHON) tools/fetch_scarb.py --verify-only
	$(PYTHON) tools/check_scarb.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) --jobs $(or $(HC_CHECK_JOBS),2)
	$(PYTHON) tools/check_power.py $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_CHECK) \
	  $(HC_OPT) $(HC_O2) $(HC_POWER) $(HC_UNROLL)
	HC_HS=$(HC_HS) HC_OPT=$(HC_OPT) HC_O2=$(HC_O2) HC_POWER=$(HC_POWER) HC_CHECK=$(HC_CHECK) \
	  O2_RUN=$(RUNNERS)/release/o2-run $(PYTHON) tools/check_algebra.py
	HC=$(HC) HC_HS=$(HC_HS) HC_OPT=$(HC_OPT) HC_O2=$(HC_O2) HC_POWER=$(HC_POWER) HC_CHECK=$(HC_CHECK) \
	  HC_UNROLL=$(HC_UNROLL) HC_SUPEROPT=$(HC_SUPEROPT) HC_FOLD=$(HC_FOLD) HC_PRODUCT=$(HC_PRODUCT) \
	  O2_RUN=$(RUNNERS)/release/o2-run $(PYTHON) tools/check_cyclic.py
	$(PYTHON) tools/check_product.py $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_CHECK) $(HC_PRODUCT)
	$(PYTHON) tools/check_fold.py $(HC) $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_CHECK) $(HC_FOLD)
	$(PYTHON) tools/check_sort.py $(HC) $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_CHECK) $(HC_FOLD)
	$(PYTHON) tools/check_ledger.py $(HC) $(HC_ORACLE) $(RUNNERS)/release/o2-run $(HC_CHECK) $(HC_FOLD)
	$(PYTHON) bench/portfolio/test_search.py
	$(PYTHON) bench/board/test_run.py
	$(PYTHON) bench/contracts/test_results.py
	$(PYTHON) tools/check_sierra_traces.py $(HC) $(HC_CHECK) --corpus $(CORPUS)
	$(PYTHON) tools/check_metered.py $(HC) $(HC_ORACLE) $(HC_CHECK) $(RUNNERS)/release/o2-run $(HC_SUPEROPT)
	$(PYTHON) tools/check_optimized.py $(HC) $(HC_ORACLE) $(HC_HS) $(HC_CHECK) $(RUNNERS)/release/o2-run \
	  $(HC_OPT) $(HC_O2) $(HC_POWER) $(HC_UNROLL) $(HC_FOLD) $(HC_PRODUCT) $(HC_SUPEROPT) --report $(SCRATCH)/optimized.json
	$(HC_CONFORM) differential --corpus $(CORPUS) --rust $(HC) --haskell $(HC_HS) \
	  --checker $(HC_CHECK) --scratch $(SCRATCH)/differential --expect conformance/expected-support.json
# Genuine precursor certificates of the 2.22.0 corpus must be accepted; their mutants, the
# hand-written envelopes and every 2.22.0 Sierra->CASM recipe (make forge) must be rejected.
	mkdir -p $(CERTS)
	find $(CERTS) -name '*.json' -delete
	for dir in $(CORPUS)/*/; do \
	  name=$$(basename $$dir); \
	  $(HC_HS) cert-casm $$dir/program.sierra.json $$dir/program.casm.json -o $(CERTS)/$$name.json --target-cairo 2.22.0; \
	done
	$(HC_CHECK) $(CERTS)/*.json
	$(HC_CONFORM) forgeries --checker $(HC_CHECK) --scratch $(SCRATCH)/forgeries \
	  --envelopes $(FORGERIES)/encoding --envelopes $(FORGERIES)/envelope \
	  $$(for cert in $(CERTS)/*.json; do printf -- '--genuine %s ' $$cert; done) \
	  --recipes $(RECIPES) --corpus $(CORPUS)
	O1_RUN="$(or $(O1_RUN),$(abspath $(RUNNERS))/release/o1-run)" $(PYTHON) $(FORGERIES)/review2/run.py
	O2_RUN="$(or $(O2_RUN),$(abspath $(RUNNERS))/release/o2-run)" $(PYTHON) $(FORGERIES)/review3/run.py
	$(PYTHON) $(FORGERIES)/review4/regress.py
	$(PYTHON) tools/check_readiness.py --work $(SCRATCH) --write --require gas

## test-docs: run the commands of the guide and compare what they print. Part of conform.
test-docs: rs hs lean runners check-corelib
	$(PYTHON) tools/fetch_scarb.py --verify-only
	$(PYTHON) tools/test_docs.py
	$(PYTHON) tools/test_docs.py --run $(USER_TOOLS)

## write-docs: measure the coverage again, and replace the table and the output in the documents.
write-docs: rs hs lean runners check-corelib
	$(PYTHON) tools/certify_coverage.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) --write
	$(PYTHON) tools/test_docs.py --write
	$(PYTHON) tools/test_docs.py --write --run $(USER_TOOLS)

## legacy-2.19.6: opt-in checks of the legacy Cairo 2.19.6 profile. Not part of check,
## test-assurance or production-preflight; 2.19.6 is pending removal. The legacy metered
## report is written apart from the release report and is never a release report.
LEGACY_SCRATCH := $(SCRATCH)/legacy-2.19.6
legacy-2.19.6: rs rs-legacy hs lean runners check-corelib corpus
	mkdir -p $(LEGACY_SCRATCH)
	$(LEGACY_BIN)/hc-conform-219 verify --corpus $(LEGACY_CORPUS)
	cd rs && $(CARGO) test $(CARGO_OFFLINE) --locked --release --manifest-path oracle-219/Cargo.toml -p o2-run-219
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_source_contract.lean \
	  2.19.6 "$(abspath $(HC_LEGACY))" "$(abspath $(HC_HS))" "$(abspath $(HC))"
	cd checker && $(LAKE) env lean -DwarningAsError=true --run ../tools/check_signed.lean ../$(LEGACY_CORPUS)
	$(PYTHON) tools/check_open_add.py "$(HC_HS)" $(HC_CHECK) $(HC) \
	  --oracle $(HC_ORACLE) --legacy-oracle $(HC_LEGACY)
	$(PYTHON) tools/check_class_binding.py --target-cairo 2.19.6 --oracle $(HC_LEGACY) --checker $(HC_CHECK) \
	  --report $(LEGACY_SCRATCH)/class-binding-219.json
	$(PYTHON) tools/check_automatic_coverage.py --legacy --current $(CORPUS) --hs "$(HC_HS)" --rust $(HC) \
	  --report $(LEGACY_SCRATCH)/metered-coverage.json
	$(PYTHON) tools/check_lir.py --hs $(HC_HS) --checker $(HC_CHECK) --oracle $(HC_LEGACY) --target-cairo 2.19.6 --suite corpus
	$(LEGACY_BIN)/hc-conform-219 differential --corpus $(LEGACY_CORPUS) --rust $(HC) --haskell $(HC_HS) \
	  --checker $(HC_CHECK) --scratch $(LEGACY_SCRATCH)/differential --expect conformance/expected-support.json
	mkdir -p $(LEGACY_SCRATCH)/certs
	find $(LEGACY_SCRATCH)/certs -name '*.json' -delete
	for dir in $(LEGACY_CORPUS)/*/; do \
	  name=$$(basename $$dir); \
	  $(HC_HS) cert-casm $$dir/program.sierra.json $$dir/program.casm.json -o $(LEGACY_SCRATCH)/certs/$$name.json --target-cairo 2.19.6; \
	done
	$(HC_CHECK) $(LEGACY_SCRATCH)/certs/*.json
	$(LEGACY_BIN)/hc-conform-219 forgeries --checker $(HC_CHECK) --scratch $(LEGACY_SCRATCH)/forgeries \
	  --envelopes $(FORGERIES)/encoding --envelopes $(FORGERIES)/envelope \
	  $$(for cert in $(LEGACY_SCRATCH)/certs/*.json; do printf -- '--genuine %s ' $$cert; done) \
	  --recipes $(LEGACY_RECIPES) --corpus $(LEGACY_CORPUS)
# The release-gate tools again, with the legacy oracle added (each also reruns 2.22.0).
	$(PYTHON) tools/check_lir_chain.py $(HC_ORACLE) $(HC) $(HC_HS) $(HC_CHECK) --legacy $(HC_LEGACY) \
	  --report $(LEGACY_SCRATCH)/lir-chain.json
	$(PYTHON) tools/check_proof_scopes.py $(HC_ORACLE) $(HC_CHECK) $(HC) $(HC_HS) --legacy $(HC_LEGACY)
	$(PYTHON) tools/check_cert_schema.py $(HC_ORACLE) $(HC_CHECK) --legacy $(HC_LEGACY) \
	  --report $(LEGACY_SCRATCH)/cert-schema.json
	$(PYTHON) tools/check_registry_forgeries.py $(HC_ORACLE) $(HC_CHECK) --legacy $(HC_LEGACY) \
	  --report $(LEGACY_SCRATCH)/registry-forgeries.json
	set -euo pipefail; tmp=$$(mktemp -d "$(LEGACY_SCRATCH)/corelib.XXXXXXXX"); \
	  trap 'rm -f "$$tmp/report.json"; rmdir "$$tmp"' EXIT; \
	  $(PYTHON) tools/check_corelib_api.py $(HC_SYNTAX) --check conformance/corelib-api.json \
	    --legacy --legacy-check conformance/corelib-api-2.19.6.json \
	    --hs $(HC_HS) --rust $(HC) --oracle $(HC_ORACLE) --legacy-oracle $(HC_LEGACY) \
	    --jobs $(or $(HC_CHECK_JOBS),4) --report "$$tmp/report.json" && \
	  mv "$$tmp/report.json" "$(LEGACY_SCRATCH)/corelib-api.json"
	$(PYTHON) tools/check_profiles.py --current $(HC_ORACLE) --legacy $(HC_LEGACY) --rust $(HC) --hs $(HC_HS) --checker $(HC_CHECK)
	$(PYTHON) tools/check_release_classes.py --current $(HC_ORACLE) --legacy $(HC_LEGACY) \
	  --hs $(HC_HS) --rust $(HC) --checker $(HC_CHECK) --reports $(LEGACY_SCRATCH)
	$(PYTHON) tools/check_derived.py $(LEGACY_CLOSED_TOOLS) --report $(LEGACY_SCRATCH)/derived.json
	$(PYTHON) tools/check_closed.py $(LEGACY_CLOSED_TOOLS)
	HC_HS=$(HC_HS) HC_OPT=$(HC_OPT) HC_O2=$(HC_O2) HC_POWER=$(HC_POWER) HC_CHECK=$(HC_CHECK) \
	  O2_RUN=$(RUNNERS)/release/o2-run $(PYTHON) tools/check_algebra.py --legacy
	HC=$(HC) HC_HS=$(HC_HS) HC_OPT=$(HC_OPT) HC_O2=$(HC_O2) HC_POWER=$(HC_POWER) HC_CHECK=$(HC_CHECK) \
	  HC_UNROLL=$(HC_UNROLL) HC_SUPEROPT=$(HC_SUPEROPT) HC_FOLD=$(HC_FOLD) HC_PRODUCT=$(HC_PRODUCT) \
	  O2_RUN=$(RUNNERS)/release/o2-run $(PYTHON) tools/check_cyclic.py --legacy
	$(PYTHON) tools/check_lean_policy.py $(HC_LEGACY) $(HC) "$(HC_HS)" $(HC_CHECK)
	@echo "make legacy-2.19.6: legacy checks green (not a release gate)"

## readiness: reconcile proof, native, gas and optimized evidence from the last conformance run
readiness:
	$(PYTHON) tools/check_readiness.py --work $(SCRATCH) --write

## bench: scoreboard of every benchmark and corpus program (compile times: median of 5 runs),
## and the Cairo 0 parity scoreboard (ADR 0009; hairy-cairo rows need hc-check, from make lean)
bench: rs lean check-corelib corpus
	$(HC_BENCH) --programs bench/programs --programs $(CORPUS) \
	  --cost-table $(COST_TABLE) --out $(SCOREBOARD) --repeat 5 \
	  --parity bench/parity --cairo0 bench/cairo0/results.json \
	  --parity-out bench/results/parity-cairo0.json --checker $(HC_CHECK)

## runners: the bench/o1 and bench/o2 upstream runners (o1-run, o2-run) under build/runners
RUNNERS := build/runners
runners:
	cd rs && CARGO_TARGET_DIR=$(abspath $(RUNNERS)) $(CARGO) build $(CARGO_OFFLINE) --locked --release --manifest-path ../bench/o1/runner/Cargo.toml
	cd rs && CARGO_TARGET_DIR=$(abspath $(RUNNERS)) $(CARGO) build $(CARGO_OFFLINE) --locked --release --manifest-path ../bench/o2/runner/Cargo.toml

.PHONY: bench-convolution
## bench-convolution: opt-in unmetered experiment. Results stay in build/.
bench-convolution: runners hs lean
	mkdir -p build/convolution
	HC_CONVOLUTION="$(shell cd hs && $(HS_ENV) $(CABAL) list-bin --offline exe:hc-convolution)" \
	  HC_HS=$(HC_HS) HC_CHECK=$(HC_CHECK) O2_RUN=$(RUNNERS)/release/o2-run \
	  $(PYTHON) bench/algebra/convolution/run.py >build/convolution/results.jsonl
	$(PYTHON) bench/algebra/convolution/survey.py >build/convolution/survey.json

## fuzz-o2: the long O1/O2 differential fuzz run over generated loops (make check replays the
## fixed-seed corpus in hc-opt-test); FUZZ_SEEDS=a:b, report in build/o2fuzz.json
FUZZ_SEEDS ?= 1000:1300
fuzz-o2: runners hs lean
	O2FUZZ_TARGET=$(abspath $(RUNNERS))/release HC_CHECK=$(abspath $(HC_CHECK)) \
	  $(PYTHON) hs/hc-opt/test/fuzz/o2fuzz.py --seeds $(FUZZ_SEEDS) --report build/o2fuzz.json

## test-target: whole-program classes and the reference prover (docs/spec/21-target-progress.md).
## Compares every program with tools/target_classes.json, and the claims from native Lowered blocks to
## CASM with tools/pass_chain.json. Add TARGET_ARGS=--update or CHAIN_ARGS=--update after a review.
test-target: conform
	$(PYTHON) tools/check_target.py --checker $(abspath $(HC_CHECK)) --oracle $(abspath $(HC_ORACLE)) \
	  --rust $(abspath $(HC)) --hs "$(HC_HS)" --json $(SCRATCH)/target.json $(TARGET_ARGS)
	$(PYTHON) tools/check_matching.py --suite chain --hs "$(HC_HS)" --rust $(abspath $(HC)) \
	  --oracle $(abspath $(HC_ORACLE)) $(CHAIN_ARGS)

## proof-gaps: explain uncovered positions in the pinned Sierra regression floor
proof-gaps: corpus
	$(PYTHON) tools/proof_gaps.py

## call-ready: list the programs where only paired source proofs leave operations uncovered.
## Needs the reports of make conform assurance-coverage from the current checker.
## CALL_READY_ARGS=--show-returned-calls adds the uncounted view of docs/spec/call-sites.md.
call-ready:
	$(PYTHON) tools/call_ready.py $(SCRATCH)/metered-coverage.json $(HC_CHECK) \
	  --output $(SCRATCH)/call-ready-programs.json $(CALL_READY_ARGS)

## check: the gate
check: lint lean audit-axioms hs rs test conform assurance-coverage test-target
	@echo "make check: all green"

## obligation-frontier: rank the blockers behind production-preflight from an
## existing report. Reads only; reuses the gate's gap functions and fails if its
## recounts differ. Add --checker $(HC_CHECK) to compare with the real gate.
## Example: make obligation-frontier OBLIGATION_FRONTIER_ARGS=--json
OBLIGATION_REPORT ?= $(SCRATCH)/metered-coverage.json
obligation-frontier:
	$(PYTHON) tools/obligation_frontier.py $(OBLIGATION_REPORT) $(OBLIGATION_FRONTIER_ARGS)

.PHONY: contract-qualification production-preflight
## contract-qualification: check the opt-in contracts on every 2.22.0 corpus run (docs/spec/02-trust-base.md).
## Evidence for those runs only. Needs the coverage report of make assurance-coverage. The air.* ids can
## qualify only when HC_CAIRO_VM_LEAN names the pinned checkout. HC_OCAML_VM adds another engine.
contract-qualification: lean runners corpus
	$(PYTHON) tools/check_contracts.py $(SCRATCH)/metered-coverage.json --o2-run $(RUNNERS)/release/o2-run \
	  --checker $(HC_CHECK) $(if $(strip $(HC_CAIRO_VM_LEAN)),--cairo-vm-lean "$(HC_CAIRO_VM_LEAN)") \
	  $(if $(strip $(HC_OCAML_VM)),--ocaml "$(HC_OCAML_VM)")

## HC_ASSUME=ID[,ID] opts in to declared trusted contracts (tools/trust-policy.json). Default off:
## contract-conditional rows (for example range_check under air.range_check) are reported but not counted.
HC_ASSUME ?=
# Or decide the exit status by a named view (off, qualified, production);
# test-host is informational and never qualifies a production release.
HC_VIEW ?=
## Necessary coverage gate only. No archive, certificate or deployment is produced.
## The named gas contracts are policy ids: STARKNET-SYSCALL-GAS-HOST is
## starknet_os.syscall_gas and SEGMENT-ARENA-VALIDATED is runtime.segment_arena_gas. Off by default.
## PREFLIGHT_ARGS=--show-returned-calls also prints an uncounted view. The verdict stays the same.
production-preflight: check
	$(MAKE) contract-qualification
	$(PYTHON) tools/check_release_coverage.py $(SCRATCH)/metered-coverage.json $(HC_CHECK) \
	  --o2-run $(RUNNERS)/release/o2-run \
	  $(if $(strip $(HC_ASSUME)),--assume $(HC_ASSUME)) $(if $(strip $(HC_VIEW)),--view $(HC_VIEW)) $(PREFLIGHT_ARGS)

## ci: require the complete test gate before creating an isolated preview.
ci: check
	$(MAKE) package

## package: local, unsigned host artifact. The oracle and VM only run during qualification.
package: hs rs lean runners check-corelib corpus
	$(PYTHON) tools/package_preview.py create --oracle $(HC_ORACLE) --runner $(RUNNERS)/release/o2-run \
	  $(HC) $(HC_CHECK) $(HC_HS) $(HC_OPT) $(HC_O2) $(HC_POWER) $(HC_UNROLL) $(HC_FOLD) $(HC_PRODUCT) $(HC_SUPEROPT)

## libfuncs: regenerate libfuncs/ from the upstream libfunc id list
libfuncs: rs
	mkdir -p build
	$(HC_ORACLE) libfuncs > build/libfunc-ids.json
	$(PYTHON) tools/gen_libfuncs.py --ids build/libfunc-ids.json

## pin-corpus: re-pin the corpus from the oracle (review the diff before committing)
pin-corpus: rs check-corelib
	$(PYTHON) tools/release_corpus.py --conform $(HC_CONFORM) --update

## forge: regenerate the Sierra->CASM forgery recipes from the 2.22.0 corpus (review the diff).
## forge-legacy regenerates the legacy 2.19.6 recipes that legacy-2.19.6 replays.
forge: rs check-corelib corpus
	$(HC_CONFORM) forge --corpus $(CORPUS) --out $(RECIPES)

forge-legacy: rs-legacy
	$(LEGACY_BIN)/hc-conform-219 forge --corpus $(LEGACY_CORPUS) --out $(LEGACY_RECIPES)

## clean: build outputs only (never sources); run `cargo clean`, `cabal clean`, `lake clean` per tree
clean:
	cd rs && $(CARGO) clean
	cd hs && $(CABAL) clean
	cd spec && $(LAKE) clean
	cd checker && $(LAKE) clean
	find build -type f -delete 2>/dev/null || true
	rm -rf tools/__pycache__
