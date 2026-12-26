# 0065. Check named storage against one class and observed cells

- Status: Proposed
- Date: 2026-12-25

## Context

A VM trace records numeric storage keys. A user can give the wrong field a
key and still match every numeric write. Renaming a field can preserve the
external ABI while changing the key. The [storage tests](../../tools/test_storage_layout.py)
exercise both cases.

## Decision

Use a fresh build of one restricted package. Record the exact source,
toolchain and class identities. Match declared fields against both generated
storage traits. Resolve their default selectors and concrete address map
paths with the pinned compiler and field library. Refuse unmodeled layouts.

Offer a separate check of every ordered storage operation on chosen stock VM
calls. The user supplies typed values. The checker splits wide values itself.
Recompute a record before trusting it.

## Consequences

The [layout tool](../reference/storage-layout.md) can check a typed call plan
against one exact artifact pair. This adds a consumer of trusted compiler
metadata. It makes no new Lean assumption or compiler proof. Custom stores,
workspace builds, upgrades and unobserved calls remain outside its scope.
