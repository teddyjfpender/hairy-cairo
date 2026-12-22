# Integer-core source probes

Units in the integer core (`derived-int/v1`) that are not in the pinned corpus.
`tools/check_derived_source.py` proves each one on Cairo 2.22.0, on the
reference and native routes, through `Kind.derived` and runs the edits listed
for it in `INT_EDITS`. These files never count toward corpus rows.

`int_paths` guards against a law that fits only the corpus. Its bodies combine
the same operations in other arrangements, with nested branches, mixed
parameters, other literals and a word result.
