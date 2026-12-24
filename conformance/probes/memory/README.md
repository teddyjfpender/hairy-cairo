# Memory and data probes

These files preserve exploratory inputs. The first three have corresponding
tests under `conformance/corpus/`. Only the pinned copies count towards
coverage. [Direct Sierra](../../sierra/README.md) tests the coupon operations.

The table is history: it was recorded with Cairo 2.19.6, which is no longer supported.
Cairo 2.22.0 runs `snapshots_bytes31.cairo` and refuses the other three files as written.

| Source | Upstream single-file oracle, Cairo 2.19.6 |
| --- | --- |
| `boxes_spans.cairo` | Runs with local boxes, spans, array consumption and an unspent gas query |
| `snapshots_bytes31.cairo` | Runs with enum snapshots, boxes, an array pop and a bytes31 constant |
| `boxed_enum_gas.cairo` | Runs with boxed enum matching and gas reservation |
| `coupons_draft.cairo` | Earlier draft. Tuple field syntax fails and the oracle disables coupons |

To reproduce a probe with the same entry-point name as the corpus, run these
commands from the repository root after `make rs`.

```sh
mkdir -p build/probes/snapshots_bytes31
cp conformance/probes/memory/snapshots_bytes31.cairo build/probes/snapshots_bytes31/program.cairo
rs/target/release/hc-conform pin --corpus build/probes
```
