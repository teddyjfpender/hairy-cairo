# 0064. Check intermediate types under a named condition on storage gas

Proposed

A contract class carries numeric Sierra identifiers. Its user types may have
no debug names. Keep their numeric identity and all structural checks. A rule
that needs a nominal name still has to establish it. Keep the separate
Lowered format's name requirement.

For `hc certify --require storage-safe`, require the paired compiled class,
both decoders, complete metered verification and an exact receipt for every
function. No source or Lowered input is available. Link the entry selectors to
the function IDs and statements. The class comparison is an executable check.
The theorem starts at the decoded functions.

A syscall response ordinarily gives only a number of cells. This loses the
upper bound on the gas counter. The caller may need that bound to refund gas
before it returns. Carry a predicate on the same run context throughout the
inductive safety proof. The existing rule set uses `True`. A separate opt-in
rule for StorageRead and StorageWrite uses `StorageGas`. It preserves the
distance from the activation's gas bound on both branches. Rules for storage
base constants and address offsets show the single cell consumed by the ABI.
They establish no range check on an arbitrary offset-derived address.

The condition applies to every matching frame in the heap, even one outside
a supplied host log. It is stronger than a check of observed gas counters.
See [the precise contract](../guide/certify-a-contract.md#check-intermediate-types).
The test checks that removing this premise from the very same metered program
leaves an unsolved intermediate obligation.
