# Derived source probes

Units in the field fragment (`derived-core/v1`) that are not in the pinned
corpus. `tools/check_derived_source.py` compiles each one on Cairo 2.22.0 with
the reference oracle and the native route, proves it with
`hc-check source-check-metered` through the generic `Kind.derived` policy, and
runs the refusal controls listed in that script. These files never count
toward corpus rows.
