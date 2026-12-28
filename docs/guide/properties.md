# State a property of a contract

This page is for people who prove in Lean what a contract does. You write the property about one call, as Starknet sees
it. You need no Sierra, no CASM and no gas. This is experimental, and [the format may change](../adr/0078-properties-of-calls.md).

A [`Call`](../../spec/HairyCairoSpec/Calls/Call.lean) has three parts:

| Part | What it is |
| --- | --- |
| `calldata` | the words that the caller gave |
| `exchanges` | each request to Starknet in order (`info`, `read`, `write`, `emit`, `other`), with its answer |
| `ending` | `returned` or `panicked`, with the words |

A property is a predicate on a call. Its first argument has the hash functions, because storage addresses are hashes:

```lean
import HairyCairoSpec.Calls.Erc20
open HairyCairoSpec.Calls

/-- A call that returns emits exactly one event. -/
def OneEvent : Property := fun _ c => c.Returns → c.events.length = 1
```

## Prove it

For `transfer`, `approve` and `transfer_from` of the [pinned OpenZeppelin ERC20](../../conformance/openzeppelin-erc20/README.md)
you start from a complete summary. [`Calls/Erc20.lean`](../../spec/HairyCairoSpec/Calls/Erc20.lean) says what each of them does, as a small
program: every check in its order, every storage cell, the event and the panic words. So you prove

```lean
∀ H c, c.WellFormed → Erc20.Follows Erc20.transfer H c → YourProperty H c
```

and need nothing from the compiler. The summary says what the contract asks and how it ends. It does not restrict the answers.
[`Call.WellFormed`](../../spec/HairyCairoSpec/Calls/Call.lean) says two more things: every word is a field element, and a successful
answer has the right form, such as one word for a read. Both are proved for the compiled code. Nothing says that the caller is a contract
address, which would be below `2^251`.

The end of `Calls/Erc20.lean` has examples. `transfer` writes nothing but balances, and `transfer_from` returns only if the allowance
is enough. [`Calls/Behaviour.lean`](../../spec/HairyCairoSpec/Calls/Behaviour.lean) has the lemmas for such proofs: `asks_require` and its
neighbours are for properties of every request, and `returned_require` and its neighbours for calls that return. The folder
`Calls` imports nothing else, so you can copy it into a project with another Lean release.

## An example that needs different cells

"`approve` never writes a balance" sounds true, but it does not follow from the summary. Addresses are hashes, and for a hash function
that is constant it is false. `Erc20.lean` has that counterexample. So the property has a premise, `Apart H people`: for the accounts in the list
`people`, no cell of a balance is a cell of an allowance. The caller and the spender have to be among them:

```lean
theorem approve_spares_balances {H : Hashes} {c : Call} {people : List Word} (h : Follows approve H c)
    (apart : Apart H people) (owner : ∀ who, c.caller = some who → who ∈ people)
    (spender : ∀ who rest, c.calldata = who :: rest → who ∈ people) :
    ∀ e ∈ c.exchanges, ∀ a v, e.request = .write a v → ∀ who ∈ people, a ≠ balanceCell H who ∧ a ≠ balanceCell H who + 1
```

Nobody has proved `Apart` for the real hash. For accounts that you know you can compute it. Do not assume it for all words
at once: there are far more pairs of accounts than addresses, so some cells are likely to be the same.

## What you get

`Optimized.Answers.mono` turns your proof into a statement about the compiled code: every run of the CASM from the entry point with
this selector is a well-formed call with your property, **if the run satisfies the premises below**. It holds for the original
class, and for each optimized class that passes two checks.

1. `hc certify NEW --original OLD` accepts it. Here `OLD` is the pinned class.
2. The theorem has two more premises, and `hc certify` does not check them. `reads` says that the pinned class has the statements
   that the proof is about. `leads` says that the selector leads to that function, and that the declared answers of the system calls have the
   form that a `Call` shows.

For your own optimized class, run this in a checkout after `make install lean`. `NEW` is the class file:

<!-- not run: it names a file of yours -->
```sh
export PATH="$PWD/build/bin:$PATH"
hc certify NEW --original conformance/openzeppelin-erc20/class.json \
  --require sierra-to-casm,optimized-to-original -o build/my-token
(cd checker && lake env lean --run ../tools/check_openzeppelin.lean premises "$PWD/../build/my-token")
```

The second command prints `"proved":true` for each of the four entry points, and ends with 0 only if all four are proved. Lean checks
the theorems with its kernel. It runs these checks of files as ordinary code.

### Start from the Cairo source instead

The same summaries are also proved from the Cairo source of these four entry points. `hc-check contract-source` compares the source with your class, and then your property holds for its CASM at each
entry point whose row is `accepted`. Exit code 0 means only that at least one entry point is accepted. So look at the row of yours, or add `--require NAME` for each entry point that you
need. For the OpenZeppelin summaries look at `summary` in the row. A missing `summary` means "not this source text", and not "wrong". The class can be an optimized one, and the proof does not use the original. This way has other premises about a run: it does not need `typed_caller` and `open_types`, but it needs the
[assumptions about Starknet](../assumptions.md#calls-of-a-contract), and it trusts our reader of Cairo. That reader is tested and not proved. This is experimental. [Section 24.8.5](../spec/24-source-to-sierra.md#2485-from-the-source-to-optimized-casm) has the
theorem and the command.

`hc certify` runs the comparison with [`--source`](../certify.md#compare-a-contract-with-its-cairo-source). This contract uses components from other packages, so each file
needs its module. From the root of the checkout:

```sh
export PATH="$PWD/build/bin:$PATH"
packages=conformance/contract-source/openzeppelin/packages
extra=()
for name in token access upgrades interfaces utils; do
  for file in $(cd "$packages/$name/src" && find . -name '*.cairo' | sort); do
    part="${file#./}"; part="${part%.cairo}"
    module="openzeppelin_$name"
    [ "$part" = lib ] || module="$module::${part//\//::}"
    extra+=(--source-module "$module=$packages/$name/src/${file#./}")
  done
done
hc certify conformance/openzeppelin-erc20/class.json --source "$packages/presets/src/erc20.cairo" \
  --source-at openzeppelin_presets::erc20 "${extra[@]}" \
  --source-entry transfer,approve,transfer_from,transferFrom --json > token.json
python3 - <<'PYTHON'
import json
with open('token.json') as f:
    report = json.load(f)
print(report['result'])
for entry in report['units'][0]['contract_source']['entries']:
    if entry['summary']:
        print(entry['name'], entry['accepted'], entry['summary'])
PYTHON
```

```text
certified
transfer True HairyCairoSpec.Calls.Erc20.transfer
transfer_from True HairyCairoSpec.Calls.Erc20.transferFrom
approve True HairyCairoSpec.Calls.Erc20.approve
transferFrom True HairyCairoSpec.Calls.Erc20.transferFrom
```

For an optimized class, add `--original` with the class from before the optimizer. The exit code is 1 if one of the named entry points is not accepted.

### The premises about a run

These are the premises of the first way, with `hc certify`.

If one of them is false for a run, the theorem says nothing about that run. The names are those of the [list of assumptions](../assumptions.md#original).

- **The run is an ordinary run.** The machine runs exactly this CASM, loaded at a low address. It starts at the function with the arguments in place, returns to
  its caller, and its stack stays below address `2^64`. Every cell of the memory has a value, and every address is a field element (`field_addresses`).
- **The caller is well behaved** (`typed_caller`). The arguments are values of their types, also in the memory that they point to. The caller gives less
  than `2^127` gas. The runner supplies a table of builtin prices, each below `2^32`.
- **The data about the call has its type** (`open_types`). Each of the four entry points asks once who called, with
  `get_execution_info_v3_syscall`. The checker does not prove that the answer points to data of the declared type. It is assumed. So it is also an assumption
  that the words of the caller, the contract and the selector are read from such data.
- **A system call gives back at most the gas that it got** (part of `same_network`).
- **The records of the builtins are right.** A Pedersen record holds the hash of its two inputs, and each cell that was range checked is below `2^128`.
- **The table of the types of the operations is right** (`operation_types`). It comes from `hc-oracle`.

The kernel checked that [one run of a very small program](../../checker/HairyCairoChecker/Improve/ReadingExample.lean) satisfies all these premises
together. For this token we have no such proof. The [chapter on improvements](../spec/25-improvement.md#complete-summaries-of-a-real-token) has
the theorems.

## What to watch for

- **A call that panics still lists its requests.** Starknet undoes the writes and events. The format does not.
- **The answers can be anything.** Nothing says that a read gives what was written before. That needs a model of storage, which
  is yours.
- **Out of gas.** A property must also hold for the calls that the original does not finish for lack of gas, because the optimized class
  may finish them. You cannot state how much gas a call uses.
- **Only calls that end by themselves.** If Starknet stops a call, there is no `Call`, and your property says nothing.
- **It is about one contract.** What a called contract does is an answer like any other.
- **A library call can write the storage of this contract.** It runs the code of another class on the same storage, and appears as one `other` request.
  `Call.writes` does not show what it writes. The four entry points here make no such call.
- **Two addresses can be the same.** Nothing here says that two storage cells are different. State it as a premise, as `Apart` above.

For another contract without loops, use `Improve/OpenZeppelin/Erc20.lean` of the checker as a pattern. To check the summaries again, run
`make test-openzeppelin`.

Next: [keep the property after the optimizer](keep-a-property.md).
