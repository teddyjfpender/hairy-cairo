# December Sierra class identity

The [class checker](../../tools/os_class_identity.py) starts with the
[December corpus](os-corpus.md), verifies its inventory and uses the class hashes in
its RPC traces to request Sierra artifacts at Starknet block 20,217,928. All 154
Sierra hashes matched. The typed selector sets also agreed with the corresponding
cached CASM tables. The 11 Cairo 0 classes and their 194 reported invocation nodes
are outside this check.

The [rebuild comparison](os-class-rebuild.md) separately tests compiler
output, segmentation and finished-call coverage. Four segment declarations
differed even though the Sierra identifiers agreed.

| Entry type | In both class tables | Distinct entries in RPC traces |
| --- | ---: | ---: |
| External | 3,752 | 422 |
| Constructor | 135 | 12 |
| L1 handler | 6 | 0 |
| Total | 3,893 | 434 |

Distinct entries use the class hash, entry type and selector. The 434 observed
entries account for 34,788 reported invocation nodes. A declared L1 handler
does not demonstrate that the OS entered it. The two inventories contain
1,505,583 Sierra words and 3,316,037 CASM words.

## What the comparison establishes

* `starknet_getClass` supplies the original ABI **string** for each Sierra class.
  The [class hash implementation](../../rs/hc-oracle/src/class_hash.rs) uses its
  UTF-8 bytes, the ordered selector and function-index pairs, the version and the
  program words. Parsing and reformatting the ABI could change the hash. The
  checker rejects absent or structured ABIs and leaves the string intact.
* The comparison rejects duplicate selectors within an entry type and checks
  equality of all typed selector sets. It does not equate a Sierra function index
  with a CASM word offset or establish how the compiler selected the builtin list.
* The [compiled hash command](../../rs/hc-oracle/src/compiled_hash.rs) computes
  both Blake2s and Poseidon candidates for each RPC CASM, excluding hints.
  We saw 133 explicit segment vectors and 11 responses without lengths.
  Another 10 returned `[0]` for nonempty bodies. For these the checker removes
  that field and computes a single-body candidate, consistent with the corpus
  check's unsegmented interpretation. The report identifies those keys.
  The endpoint's representation may change. A candidate computed this way
  requires confirmation against the committed class.

The [oracle](../../rs/hc-oracle/src/bin/hc-oracle.rs) uses this repository's
Sierra hash implementation and cairo-lang 2.22.0 for compiled hashes.
The per-key report includes both candidates, the SHA-256 of the ABI text, word
counts and entry counts. The checker pins the SHA-256 of the sorted compact JSON
mapping returned by `canonical(results)`. This is a reproducibility check.

The observations do not authenticate the node's view of state, select the committed
compiled hash or prove a compilation relation. Further evidence needs to match the
relevant class commitment at the point of use, including any class changes,
and bind the actual loaded code and entry table to the execution. No VM execution,
proof acceptance or owner approval follows from a successful class lookup.

## Reproduction

Use the [existing cache](os-corpus.md#reproduce-the-inventory) for the block
and CASM data. Keep the Sierra cache and optional report outside the checkout.
Run from the repository root with a trusted `hc-oracle` from this checkout.

```sh
oracle=rs/target/debug/hc-oracle
python3 -I tools/test_os_class_identity.py --oracle "$oracle"
python3 -I tools/os_class_identity.py --oracle "$oracle" --cache "$cache" \
  --sierra "$cache/sierra" --starknet "$url" --report "$cache/class-identity.json"
```

Only missing Sierra records trigger requests. Omit `--starknet` to repeat offline
and omit `--report` or choose a new destination. Without `--oracle` the
[unit tests](../../tools/test_os_class_identity.py) run without the binary.
With it they additionally check that changing ABI whitespace changes the hash.
