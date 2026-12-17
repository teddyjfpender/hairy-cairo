# tools

Python 3 (standard library only). Always run isolated: `python3 -I tools/<script>.py`.

| Script | Purpose |
|--------|---------|
| `lint_structure.py` | layout, dependency rules, Lean trust hygiene, libfunc data, corpus manifest, cost-table provenance |
| `lean_allowlist.txt` | reviewed exceptions to the Lean trust rule (empty) |
| `run_checker_tests.py` | `hc-check` accepts `checker/test/accept`, rejects `checker/test/reject` |
| `gen_libfuncs.py` | (re)generates `libfuncs/<id>/` from the upstream libfunc id list |
| `fetch_corelib.py` | downloads and verifies the v2.19.6 corelib into `~/.cache/hairy-cairo/` (network, once) |
| `_common.py` | shared helpers |
