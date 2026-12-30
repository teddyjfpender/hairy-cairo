# Rebuilding the classes from the December inventory

## What matched

We used the [Sierra and CASM inventories](os-class-identity.md) at block 20,217,928.
The [rebuild check](../../tools/os_class_rebuild.py) takes the original RPC ABI
text into the Sierra hash before parsing the ABI for compilation. It compiles
the Sierra with the upstream Starknet class wrapper in cairo-lang 2.22.0. It
compares bytecode, segment lengths, ordered selectors, offsets and ordered
builtin lists. The checks exclude hints and 11 legacy classes.

**150 of 154 Sierra classes passed.** The other four classes had matching body
words and different segment declarations. In the RPC response the lengths
were a singleton list containing the body length. In the rebuild the lengths
were absent. Both the Blake2s and Poseidon compiled hash candidates differed
when we ran `hc-oracle compiled-class-hash` on the two artifacts. The rule that
interprets an RPC `[0]` as no usable segmentation does not apply to a positive
length. The checker treats the differences as failures.

| Sierra class hash | RPC compiler | Words | RPC call nodes |
| --- | --- | ---: | ---: |
| `0x1c72693d81fbd5323401c0cd0200e973335766acebd207bc5a6b9199716f6c2` | 2.6.0 | 3,525 | 2 |
| `0x2286f9ed18df5560900eec530c414ce7ba9703790ad7dfb7a1a1ce656e95061` | 2.6.0 | 17,258 | 7 |
| `0x3a350cc2540d8c608feafe3d337291776a1f02a3a640fc3a4e4a6160a608a0e` | 2.6.0 | 20,395 | 14 |
| `0x4247b4b4eef40ec5d47741f5cc911239c1bbd6768b86c240f4304687f70f017` | 2.7.0 | 29,008 | 3 |

The [state proof comparison](os-class-state.md) resolves these four cases.
The unsegmented rebuild matches the Blake2s commitment under the same class
root at all 1,501 boundaries. The positive singleton vector fails in all four
cases. Check the loaded body independently at dispatch. A serialization
difference alone cannot establish a deployed failure.

## Strict compilation and finished calls

We tested the ten shortest Sierra programs by word count, breaking ties by
the hexadecimal class key. This sample exercises the conditional checks and
does not estimate a rate for other contracts. The stricter path uses the
[existing class harness](../../tools/check_contract_class.py) to obtain the
entry costs, require agreement of both Hairy Cairo backends, produce a
checked metered receipt, and compare the resulting words with upstream.
The last step asks `hc-check finished-calls` for each external entry and
constructor and checks the returned selectors, functions and offsets.
Any L1 handler prevents a whole-class result in this mode.

**Three of the ten classes passed every step conditionally.** The following identifiers
are unique prefixes of the full keys in the output.

| Class | Sierra words | Last result |
| --- | ---: | --- |
| `0x73afa7ea60` | 208 | 0/1. The timestamp at 45 lacks a `u64` bound |
| `0x1831f06682` | 319 | Incomplete evidence for three `u128_guarantee_mul` statements at 177, 183 and 191 |
| `0x1b2df6d886` | 658 | 0/2. The span length at 531 lacks a `u32` bound |
| `0x381a97d3d3` | 668 | 2/2 conditional entries |
| `0x17913e3921` | 721 | Both bodies have 1,366 words. Eight differ at offsets 3, 8, 47, 54, 138, 143, 194 and 201 |
| `0x2b2e247279` | 779 | 2/2 conditional entries |
| `0x47793a7bb1` | 818 | 5/5 conditional entries |
| `0x78555a54d8` | 966 | 0/2. Gas lacks a bound at 1477. The struct at 1371 receives two untyped cells |
| `0xd632f69c8e` | 1,000 | 1/6, constructor only. Gas at 944 or 1216 and EC state at 1393 |
| `0x23fa1a77f6` | 1,376 | 1/5, constructor only. Span length at 204, timestamp at 760 or 1617 and gas at 2175 |

Eight classes returned a table of reasons. Of 25 entries, seven external
entries and four constructors passed conditionally. The other 14 failed on
host typing. The locations above are Sierra statement indices except for
the eight bytecode offsets.

### What the checker establishes

[Equality on two single cells](../../checker/HairyCairoChecker/Starknet/Typing.lean)
accounts for four additional entries. A length obtained by subtracting pointers
can participate in an equality comparison. Neither branch gains a range fact.

[Price pointer tracking](../../checker/HairyCairoChecker/Starknet/PricePath.lean)
checks every incoming edge to a priced withdrawal. A marked pointer must
come from `get_builtin_costs` and survive the intervening stores. The proof
uses the existing table condition and separately checks the charge ceiling
and counter bound. For `0x1b2df6d886` the search advances past withdrawals
105 and 354 and reaches the same deserializer from both entries. The gas
metadata records one unit in the first builtin slot at each withdrawal.

In `0x47793a7bb1`, statements 747, 1009 and 1170 dispatch via `[ap - 5]` at
word offsets 1010, 1335 and 1501. The selectors 1, 5 and 3 are stored at
offsets 1004, 1327 and 1492 before four payload cells. The
[control-flow proof](../../checker/HairyCairoChecker/Starknet/Jump.lean)
checks the writes, AP shifts and incoming edges, including entries, calls and
return sites. The [class proof](../../checker/HairyCairoChecker/Starknet/Tail.lean)
supplies those selector values on every reachable prefix to the
[range-check walk](../../spec/HairyCairoSpec/Refine/RcJump.lean).
After the first jump the ordinary walk resumes. Every exit must still
preserve the carrier and cover the path's range-check window.
`sierra-casm-rc-plan` has no containment proof and continues to report these
three indirect jumps as unwalkable in the generic receipt.

The [policy](../../tools/trust-policy.json) pins the updated
[range-check proof](../../checker/HairyCairoChecker/SierraCasm/RcSound.lean).
The generic `check_rc` theorem retains its statement and uses an empty set
of jump tags. Its `RcAir` and `RcTail` premises are unchanged. The additional
`check_rc_with` theorem requires `RcTags.Hold`. The class proof derives that
fact for every reachable prefix from the checked code and run. No caller
can enable a tag through the policy or a generic receipt.

The [typing search](../../checker/HairyCairoChecker/Starknet/Typing.lean)
also checks whether a helper's refund can use gas previously withdrawn by
its caller. In `0x78555a54d8`, the helper at 895 withdraws 1,770 units at
896 and can refund 2,670 at 902. The caller must cover the 900-unit gap.
The retry only proposes signatures. Acceptance requires the checked
call rule at every call, including the recursive one. External entries cannot
demand prepaid gas.

The search advances past `withdraw_gas_all` at 119 and 602 but still
refuses both entries. These two withdrawals have no builtin token charge.
On the first path, gas from `call_contract_syscall` at 1023 passes through
the call at 1055 to the withdrawal at 1477. A prior charge cannot bound a
fresh reply.
On the second path, `array_get` at 1365 supplies the box opened at 1369.
At 1371 the checker needs evidence for two `u128` fields.
The two cells alone supply no such bounds. This is the first reported
refusal on that path. The nested call from 1353 through 1642 to 1515
also needs a bound on gas returned at 1347.

For `0xd632f69c8e`, the missing bounds include responses to deployment at
104 and execution-info requests at 631. The helper at 2174 in
`0x23fa1a77f6` can receive gas from a storage read at 1963 through the
call at 1993.

### Two classes stopped before entry checks

In `0x1831f06682`, the three product tokens pass through two stores each and
reach calls at 180, 186 and 194. Each call returns a range-check pointer and
an empty struct. Function 6 verifies the product at 333, constructs the empty
struct at 334, stores the pointer at 335 and returns both results at 336.
The [Lean checker](../../checker/HairyCairoChecker/SierraCasm/Glue.lean)
recognizes a three-statement verifier with only a pointer result.
Supporting this version requires proving transport through all four statements,
including freshness of the second result with respect to every pending token.
The [Rust compiler](../../rs/hc-compile/src/certificate.rs),
[oracle](../../rs/hc-oracle/src/certificate/v1.rs) and
[Haskell](../../hs/hc-cert/src/HairyCairo/Cert/SierraCasm.hs) certificate
producers must also agree on that shape.

In `0x17913e3921`, both entry costs are 10,000. `hc-oracle casm` with
`--entry-costs` matched all 1,366 Hairy Cairo words, and `hc-oracle gas-meta`
matched the four withdrawal amounts. The class wrapper in
`cairo-lang-starknet-classes` 2.22.0 enables the linear gas and AP solvers
starting at Sierra 1.4.0. This class declares Sierra 1.3.0. The
[standalone entry configuration](../../rs/hc-oracle/src/casm.rs) uses
the linear defaults. The observed immediate words put the same amount on
different statements.

| Entry statement | Withdrawal pair | Hairy Cairo and standalone CASM | Class CASM |
| ---: | --- | --- | --- |
| 0 | 1 and 36 | 0 and 38,890 | 38,890 and 0 |
| 117 | 118 and 163 | 0 and 48,090 | 48,090 and 0 |

Each row accounts for four differences, including the first withdrawal's
complement against `2^128`. Matching a total cannot justify the placement
of the charges across branches. The strict check still requires exact class
words. Supporting this earlier version needs a version-aware cost assignment
and a check of the resulting per-statement metadata.

To compare the two upstream paths on the same class, use the December
cache and compiler from the reproduction section.

```sh
key=0x17913e3921aac1eb817d3a9455b97a45220b2660bbb47c01c946f2401bff234
work=$(mktemp -d)
gzip -dc "$cache/sierra/$key.json.gz" > "$work/class.json"
"$oracle" class-casm "$work/class.json" -o "$work/wrapper.json"
"$oracle" class-inputs "$work/class.json" -o "$work/parts"
for mode in casm gas-meta
do
  "$oracle" "$mode" "$work/parts/input.sierra.json" \
    --entry-costs "$work/parts/input.entries.json" -o "$work/$mode.json"
done
```

### What remains open

The [entry theorem](../../checker/HairyCairoChecker/Starknet/Class.lean) allows
arbitrary calldata endpoints and host replies. A successful `array_slice` at
524 or 198 alone cannot establish a 32-bit bound on the original length.
The [typing controls](../../tools/StarknetTypingControls.lean) exhibit a
successful slice of a span of length `2^32` whose length cannot be used in
the following `u32_overflowing_sub`. They also exercise counter and timestamp
boundaries. Supply checked calldata and execution-info bounds wherever the
program needs them. For `ec_state_try_finalize_nz`, the [libfunc
semantics](../../spec/HairyCairoSpec/Sierra/Libfuncs/Curve.lean) require
both the accumulator and its saved point to be on the curve. The
`ec_state_add_mul` relation records output cells without asserting that
property. A proof needs the actual builtin contract and preservation of the
saved point. None of these results authenticates the Sierra
ABI or the OS frame of a deployed invocation. A finished-call theorem still
needs the premises in [the replay notes](os-replay.md).

## Historical replay comparison

The September [three-block sample](os-corpus.md#segmented-bytecode-and-a-september-regression)
has seven class keys. All seven original Sierra identifiers and upstream bytecode bodies
matched the historical inventory. Six classes also produced a strict dual-backend
metered receipt and the same words. The seventh, `0x1a736d6e…`, lacked
`declared_type_info` at specialization 0. Preserve that refusal.

The [recorded per-class counts](../../conformance/starknet-host/os-corpus-history.json)
come from the entry frames in a fresh secure replay. They associate **14 of 16 calls**
with the six classes whose bodies matched a strict receipt. This only identifies code.
It leaves the other premises of the finished-call theorem open for all 16 executions.
The affected two calls and the other 14 all belong to the older OS.

## Reproduction

Use the [two caches](os-class-identity.md#reproduction), the compiler and
the checker from this checkout. These two corpus commands return a nonzero
status on the measured inputs. Each writes one JSON line per class and a
summary. Treat a missing summary as an incomplete run.

```sh
(cd checker && lake env lean -DwarningAsError=true ../tools/StarknetTypingControls.lean)
(cd checker && lake env lean -DwarningAsError=true ../tools/StarknetJumpControls.lean)
python3 -I tools/test_os_class_rebuild.py
python3 -I tools/os_class_rebuild.py --oracle "$oracle" \
  --cache "$cache" --sierra "$cache/sierra"
python3 -I tools/os_class_rebuild.py --oracle "$oracle" \
  --cache "$cache" --sierra "$cache/sierra" --smallest 10 --require-finished \
  --hc rs/target/debug/hc --hs "$hc_hs" --checker checker/.lake/build/bin/hc-check
```

Set `hc_hs` to the built `hc-hs` executable. Use `--class-hash` instead
of `--smallest` to select individual full hashes. Use `--require-complete`
without `--require-finished` to stop after the strict receipt and word
comparisons. Use `--historical` with separate caches and `--starknet "$url"`
for the seven classes of the September [historical sample](os-corpus.md#segmented-bytecode-and-a-september-regression).
Keep those outcomes separate from December.
