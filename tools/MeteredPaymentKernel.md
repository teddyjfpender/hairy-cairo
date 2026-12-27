# Import the original Payment proof with its static checks discharged

A downstream application can use `MeteredPayment.Original.closed` without supplying the result of a static computation. It proves [the same interface](MeteredPaymentClass.lean) as `Original.verified` for the original [Payment class](MeteredPaymentClassImage.lean). The existing [class check](MeteredPaymentClass.md) remains available for a shorter run that evaluates its three static conditions externally.

## Build and audit

Use Scarb 2.22.0, the matching release `hc-oracle` and a checkout of the pinned cairo-vm-lean dependencies at `$VM_ROOT`. Run from the Hairy Cairo root in a trusted working directory. The additional Lean checks run serially and take several minutes. Omit `--keep` if only the report is needed.

```sh
work=$(mktemp -d)
mkdir "$work/src"
cp docs/guide/examples/allowance/Scarb.toml "$work/"
cp docs/guide/examples/allowance/src/lib.cairo "$work/src/"
(cd "$work" && scarb --offline build)
base="$work/target/dev/allowance_Payment"
python3 -I tools/test_metered_payment_kernel.py \
  --vm-root "$VM_ROOT" --oracle rs/target/release/hc-oracle \
  --class "$base.contract_class.json" --casm "$base.compiled_contract_class.json" \
  --keep "$work/proof" > "$work/report.json"
jq '{status, theorem, static_theorem, axioms, class: .profile.class_sha256}' "$work/report.json"
```

Require a successful exit. The standalone command checks both exact file hashes, recompiles Sierra with the oracle and compares all executable words, ordered dispatch, signatures, system sites and storage and event keys to the theorem's subject. Its `profile` object is the prior, conditional class report. The outer `hc-metered-payment-kernel/v1` report additionally proves `Original.checked` and applies it to that prior theorem. Only `propext`, `Classical.choice` and `Quot.sound` are permitted in the axiom audits.

## Import in an application

Use the same private environment and toolchain. Keep the files in place. The paths refer to local dependencies. Import only proof modules from a trusted build.

```sh
export LEAN_PATH="$(cat "$work/proof/lean-path.txt")"
export ELAN_TOOLCHAIN="$(cat "$work/proof/toolchain.txt")"
cat > "$work/Client.lean" <<'LEAN'
import MeteredPaymentKernel
open MeteredPayment.Original
example : checked := static_checks
example : Verified := closed
#check closed.authorization
#check closed.audit
#print axioms MeteredPayment.Original.static_checks
#print axioms MeteredPayment.Original.closed
LEAN
lean -j1 -DautoImplicit=false -DwarningAsError=true "$work/Client.lean"
```

The [example client](MeteredPaymentKernelClient.lean) derives conservation and bounds from an accepted history and proves funded wrong-spender denial including zero amounts. It also checks that the final word is nonzero, that the first transfer branch needs both successors and that a wrong first transition fails.

* For an actual receipt, provide a proof of `Message.accept` to `closed.safety`. A failed check gives no business outcome.
* For an installed history, prove `Deployment.check` returns the final state and apply `closed.audit`. The constructor succeeds from blank state, followed by interleaved reads and transfers.
* For progress, satisfy [the funding, width and health bounds](MeteredPaymentClass.md). A refusal has a checked panic and every accepted reply to it rolls back. Authorization implies existence of a success. The theorem leaves open whether another accepted trace can panic on an authorized call. It does not fix gas, steps or panic payloads of every witness.

The theorem covers the literal class, typed messages and closed calls under `cairoTesting222`. Importing it proves no particular execution. File decoding, hashing, compiler readback and the correspondence between files and the theorem's literal image remain external checks. Compiler correctness and network deployment are outside the claim.

## Proof structure

The [generator](metered_payment_kernel.py) takes numeric trees from two Lean programs and proposes small proof modules in the private directory. A balanced code index is proved equal to all 1,282 original words. Seven funded routes are partitioned into CPU segments whose boundaries must agree. At every symbolic branch the proof verifies the complete successor frontier against the original fuel-bounded `Flow.prove` for the three entries. A successful exit also requires the original facts at checked indices. The kernel verifies the assembled proof, including all cuts. No generator output is accepted as an axiom.

An existing consumer can call `test_metered_payment_kernel.verify_kernel(lean, env, work)` after `test_metered_payment_class.verify_class` in the same fresh, private directory with that directory first on `LEAN_PATH`. The function returns only the kernel report. It does not read the class files. The embedding application must enforce the file pins and obtain the authenticated compiler projection separately.
