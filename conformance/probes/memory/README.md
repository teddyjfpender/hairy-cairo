# Memory and data probes

These files preserve exploratory inputs. The first three have corresponding
tests under `conformance/corpus/`. Only the pinned copies count towards
coverage. [Direct Sierra](../../sierra/README.md) tests the coupon operations.

| Source | Upstream 2.19.6 single-file oracle |
| --- | --- |
| `boxes_spans.cairo` | Runs with local boxes, spans, array consumption and an unspent gas query |
| `snapshots_bytes31.cairo` | Runs with enum snapshots, boxes, an array pop and a bytes31 constant |
| `boxed_enum_gas.cairo` | Runs with boxed enum matching and gas reservation |
| `coupons_draft.cairo` | Earlier draft. Tuple field syntax fails and the oracle disables coupons |

To reproduce a probe with the same entry-point name as the corpus, run these
commands from the repository root after `make rs`.

```sh
mkdir -p build/probes/boxes_spans
cp conformance/probes/memory/boxes_spans.cairo build/probes/boxes_spans/program.cairo
rs/target/release/hc-conform pin --corpus build/probes
```
