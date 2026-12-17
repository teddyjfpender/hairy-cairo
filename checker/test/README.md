# Checker self-tests

`accept/*.json` must be accepted by `hc-check` (exit 0) and `reject/*.json` must be rejected
(exit 1). `make lean` runs both sets through `tools/run_checker_tests.py`. Adversarial inputs that
model a cheating compiler belong in `conformance/forgeries/`, not here; these are format tests.
