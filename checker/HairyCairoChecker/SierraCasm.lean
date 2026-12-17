import HairyCairoChecker.SierraCasm.Json
import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoChecker.SierraCasm.Casm
import HairyCairoChecker.SierraCasm.Cert
import HairyCairoChecker.SierraCasm.Glue
import HairyCairoChecker.SierraCasm.Kernel

/-! # `hc-cert/sierra-casm/v1`

Checks a Sierra→CASM certificate against the Sierra program (`VersionedProgram` JSON as
`cairo-lang 2.19.6` writes it) and the CASM program (`bytecode` and per-instruction `hints`).
The format and the obligations are in `docs/spec/04-certificates.md` §4.2–§4.4.

* `SierraCasm.Json`: JSON readers and reference expressions;
* `SierraCasm.Sierra`: the program, upstream's type sizes, and the registry implementation each
  libfunc declaration re-derives;
* `SierraCasm.Casm`: words and hints;
* `SierraCasm.Cert`: what the certificate says;
* `SierraCasm.Glue`: the checks that make the per-statement proofs compose.

The checker re-derives everything it can; what it takes from a `partial` certificate is listed
in `Glue` and reported in the summary.
-/
