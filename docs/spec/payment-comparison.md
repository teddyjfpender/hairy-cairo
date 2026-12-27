# Compare one Payment class in Rust and Lean

Use this driver when an application rule fails and another developer needs the original
trace. Build [Payment](../guide/examples/allowance/src/lib.cairo) with Scarb 2.22.0.
Prepare the VM and the two native runners as described in [metered calls](metered-calls.md).

```sh
payment() {
    python3 -I tools/payment_evidence.py --vm-root "$VM" \
      --oracle "$PWD/rs/target/release/hc-oracle" \
      --runner "$PWD/build/runners/release/o2-run" "$@"
}
class=docs/guide/examples/allowance/target/dev/allowance_Payment
payment --pair "$class.contract_class.json" "$class.compiled_contract_class.json" > observed.json
shasum -a 256 observed.json
```

Keep the digest independently. To repeat, supply the original class pair and add
`--check observed.json --expect-sha256 "$digest"`. The comparison recompiles the VM
source closure and runs both engines on new copies. Native executable digests are
reported for provenance. They can differ after a local rebuild. All observations,
class files, the Lean bridge, VM source identity and history must still match.
A second `--pair` runs another revision on the same inputs in that invocation.

The interface is restricted to the constructor, `transfer_from` and `balances`
in the example. The optional `--history` takes JSON. Use integers without rounding.

```json
{"spender":33,"balance":100,"grant":20,
 "transfers":[{"caller":33,"amount":5},{"caller":44,"amount":1},{"caller":33,"amount":16}]}
```

This is also the default. The address is 77, constructor caller 11, readback caller 9,
budget 2^40 and public step limit 4,096 per call. Each of 1 to 32 transfers is followed
by a balance query. The driver starts with empty storage. It requires representable u128
amounts and caller addresses below 2^251. Programs outside the supported host and
hint set are refused.

In `hc-payment-execution/v1` each execution carries the checked dispatch and inferred
storage layout. Each call has a request, the Rust result and the Lean result.
The Lean trace exports the initial registers and every successor, the assigned memory,
public inputs and outputs and the before and after worlds. Memory bindings pair a
segment and offset with a decimal felt string or a pointer pair. A missing binding is
unassigned. Storage is a list of writes, newest first. Events are chronological.
The attempted effects include operations in a panicking frame. Those operations do
not change the committed application state.

A successful comparison establishes agreement for these calls on the tested fields.
Read `spending_ok` on the transfer observations to see the independent monitor.
Agreement can include an incorrect transfer. The output grants no universal claims.
It excludes transaction fees, deployed code identity and source-level equivalence.

## Check a theorem while comparing releases

Add `--proof-output proofs.json` with a new output path. The driver uses the
same freshly compiled VM for both requests. It runs the accepted-transfer
proof once on the exact supported class and compiled image. The separate
`hc-payment-proofs/v1` document binds the output bytes of the execution report
and lists the result for each pair in order. Read the status of **each** pair.

* `proved_for_accepted_transfers` covers every accepted witness for that
  transfer entry in the stated domain, including rollback on a panic. Check
  the premises and limits in the result before using it.
* `unsupported_artifact` carries no theorems. The history is still available,
  so the altered guard can produce a counterexample. A zero process status
  alone does not establish a proof.

A failed proof attempt on the recognized image stops the comparison. A
different image cannot inherit the original proof through a shared ABI,
contract name or matching execution. The execution report itself continues
to carry no universal claims.

## Consume a shared case

To use a `starknet-verification-case/v1` Payment bundle from another checkout,
give the independently saved digest of `case.json` to the VM tool. It checks the
file set and recalculates the CPU and settlement projections. Then it passes a
copy of the two artifacts and the pinned `execution.json` to this driver. Choose
the HC and VM revisions used to create the case and supply trusted binaries.

```sh
python3 -I "$VM/scripts/verification_case.py" repeat --case "$bundle" \
  --expect-sha256 "$pin" --hc-root "$PWD" \
  --oracle "$PWD/rs/target/release/hc-oracle" \
  --runner "$PWD/build/runners/release/o2-run"
```

The command checks the compiled pair. It does not compile the supplied Cairo
source snapshot or trust any theorem names included in the bundle.
