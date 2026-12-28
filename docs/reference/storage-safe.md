# Check intermediate types with `storage-safe`

This page is for people who need the claim `storage-safe` for a contract class. Most users do not:
[Certify a contract](../guide/certify-a-contract.md) has the usual claims.

Run `hc certify "$CLASS" --casm "$COMPILED" --require storage-safe --json` on
the original metered pair. This claim is off by default and conflicts with
`--reject-external`. A class can omit debug names. The checker retains
numeric identifiers and checks type arguments and every reachable table row
for every function, including helper functions. Unsupported layouts or
operations can still block the check.

Look for `sierra-casm-storage-safe` and the `hc-check/storage-safe/v1` receipt.
Its `entries` list contains every function ID and entry statement. In
`units[].entry_points`, match the selector and kind to that pair. Check the
class digest in `sha256`, the compiled file digest in `compiled-class` and the
five digests in `backend`. The comparison covers the bytecode and selector,
offset and builtin lists, and the segment lengths. It rejects repeated selectors within a kind.
The ordinary comparison does not compare hints. The [metered call claims](../certify.md#the-claim-contract-class)
require a stronger comparison when you supply a compiled class.

The result uses `AutomaticSafe.soundUnder` and `AutomaticSafe.machineUnder`.
Every function has at least one admissible input. For any such input and a
heap meeting the gas condition below, no Sierra invocation is ill-typed and
every return has the checked shapes. Admissibility alone gives no execution.
An admissible input has the parameter shapes in `AutomaticSafe.Admissible`,
including an initial gas counter at most 2^127. Some shapes, including System
and array pointers, check cell count only. The check leaves pointed-to data
and the meaning of storage open.

* To discharge `external_storage_gas`, start at the function entry with the
  actual arguments. Follow every finite Sierra prefix, including calls into
  helpers and continuations after they return. At each StorageRead and
  StorageWrite, use the gas, System pointer and arguments at that invocation.
  For every address allowed by `SystemCall.Address`, every matching reply
  must return at most the request gas, including on failure. This covers
  field-pointer wraparound. A selector literal elsewhere in code imposes no
  condition by itself. A single host log may omit permitted paths.
* The CASM result assumes `Automatic.Run` for the same memory, code, entry,
  arguments, call frame and terminating trace, including the range-check
  records, address bounds and builtin conditions of the backend receipt.
  The checker compares metered metadata against its local charge solution.
  The ordinary allocation and external system conditions still apply.
* There is no claim that execution starts, terminates, is unique up to
  allocation or follows a source program. A successful comparison leaves
  network identity and the host's dispatch behavior open.

The `storage-safe` group of `tools/test_certify.py` builds the
[storage example](../../tools/test_storage_layout.py). Its constructor and
`read_size` are checked together with six helpers. Without the extra rule
the same program loses its gas bound at statement 121. The test also tries
a changed type, cost, entry offset, duplicated selector and missing
intermediate certificate output.

[The Lean example](../../tools/check_storage_gas.lean) establishes the
condition for the helper at statement 203 on a concrete heap. Its two
StorageRead replies reduce gas from 50000 to 49000 to 48000. After
`redeposit_gas`, `machineUnder` gives a typed return with 50080 gas and the
two stored limbs 4 and 1 on the stack. Changing the second reply to 49001
and updating the stack still gives a valid CASM trace. Lean proves that this
second heap violates the condition. These examples concern one helper with
specific arguments and supplied storage contents.
