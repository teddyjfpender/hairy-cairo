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
before it returns. Carry a predicate on the current operation, operands and
run context throughout the inductive safety proof. The existing rule set
uses `True`. A separate opt-in rule for StorageRead and StorageWrite uses
`StorageGas`. It preserves the distance from the activation's gas bound on
both branches. Rules for storage
base constants and address offsets show the single cell consumed by the ABI.
They establish no range check on an arbitrary offset-derived address.

Quantify over all finite Sierra prefixes from the actual entry and input in
the same heap. This includes callees and the caller after any allowed return.
At each reachable storage invocation, cover every matching request and reply
at every address allowed for the System pointer. A host log can omit such a
prefix. Scanning all memory also fails. The Sizes class contains a selector
literal followed by instructions that look like an error reply increasing
gas. The loaded code would rule out every machine witness under that policy.

See [the precise contract](../guide/certify-a-contract.md#check-intermediate-types).
The test constructs two machine runs of the same metered helper, retaining
those instruction words. The honest run meets the prefix condition and gives
the exact typed return on the stack. A one-unit overpayment in the second
read provably violates the condition. Disabling the rule still leaves an
unsolved intermediate obligation.
