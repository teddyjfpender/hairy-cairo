# Direct Sierra tests

These cases exercise the five pinned generic IDs absent from the 100-program
Cairo corpus. Run them with `make conform`. The gate assembles each program
with cairo-lang 2.22.0, compares the full CASM artifact except for the producer
name, compares the certificate bytes, and checks each certificate. Both back
ends must accept the text and JSON forms.

* `coupons` buys, refunds and spends a zero-cell coupon. The result is 14.
  `coupon_gas` observes gas before purchase, after buying two tickets and
  after returning one. It catches a reversal of the refund or a second charge.
* `estimation` and `estimate_signature` exercise the two AP modes of
  `dummy_function_call`. Both use compatible stubs so the examples can run.
  This is upstream's size-estimation facility. It carries an explicit signature
  and bypasses ordinary argument-stack validation.
* `limbs` checks all four supported widths of
  `u96_limbs_less_than_guarantee_verify_v2` with typed parameters.
  `tools/check_sierra.py` also substitutes this verifier for both destructors
  of the pinned inverse circuit. One program runs a successful inversion.
  In the other, a noninvertible input exercises the failing circuit and panic.

The run results come from the upstream VM. The independent evidence here is
matching compilation. The coverage counter follows actual invocation statements
through their concrete declarations. Execution can select only one branch at a
time. For proved coverage see the Lean registry and the per-ID status files.
