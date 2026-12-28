# Use the theorems in your own Lean project

You have a Lean project and want a theorem about a compiled contract. This page shows a complete small project that
gets one: "a `transfer` that returns emits exactly one `Transfer` event, from the caller, with the amount of the calldata",
for the CASM of an OpenZeppelin ERC20 or of an optimized version of it.

You should know Lean 4. [State a property of a contract](properties.md) explains the format of a call and how to choose a
property. This page is about the project around it.

## Start

The project is in [examples/lean-project](examples/lean-project/lakefile.toml). Copy the folder and build the first module.
You need [elan](https://github.com/leanprover/elan) and Git, and nothing else of hairy-cairo.

<!-- not run: tools/test_lean_project.py tests this project -->
```sh
cp -R docs/guide/examples/lean-project my-token
cd my-token
lake build MyToken.Property
```

`lakefile.toml` takes the checker of hairy-cairo at one fixed commit. The specification comes with it:

```toml
[[require]]
name = "HairyCairoChecker"
git = "https://github.com/teddyjfpender/hairy-cairo"
rev = "a55b5d063587a12b7b7b35b8268de7480d7b3ffe"
subDir = "checker"
```

Three things stop people here:

- `rev` has to be a commit with the theorems that you use. The releases v0.1.0 and v0.2.0 do not have them.
- `lean-toolchain` has to name the same Lean release as `checker/lean-toolchain` at that commit.
- The name of the package is `HairyCairoChecker`, and it is in the folder `checker`. Without `subDir` Lake finds no package.

## The files

| File | What is in it | What it imports |
| --- | --- | --- |
| [MyToken/Property.lean](examples/lean-project/MyToken/Property.lean) | The property, and its proof from the summary of `transfer` | The format of a call: three small files |
| [MyToken/Compiled.lean](examples/lean-project/MyToken/Compiled.lean) | The same property for the CASM of a class, in two ways | The checker |
| [Check.lean](examples/lean-project/Check.lean) | A program that finds out whether the theorem is about your class | The checker |

Keep your properties in files like the first one. They build in seconds, and you can work on them without the checker.

What it cost us on 28 December 2026, in an empty folder, on a Mac with 18 cores that had much other work, with `LEAN_NUM_THREADS=3`:

| Step | Time | Disk |
| --- | --- | --- |
| Download by Lake | 17 seconds | 108 MB |
| `lake build MyToken.Property` | 12 seconds | 3 MB more |
| `lake build`, which also builds the part of the checker that the theorems need | 29 minutes, and 20 minutes of processor time | 1.0 GB in all |

An idle machine with more threads is faster. The Lean release itself takes 3.3 GB more, if you do not have it.

## State the property

A property is about one finished call: its calldata, its requests to Starknet with their answers, and its ending.

```lean
def Announced : Property := fun _ c => c.Returns →
  ∃ sender recipient lo hi, c.caller = some sender ∧ c.calldata = [recipient, lo, hi] ∧
    c.events = [([transferName, sender, recipient], [lo, hi])]
```

Then prove it for every call that runs the summary. This proof knows nothing about compiled code:

```lean
theorem transfer_announced {H : Hashes} {c : Call} (h : Follows transfer H c) : Announced H c := by
```

The proof takes the summary apart from the front, with `returned_param`, `returned_require` and `returned_ask` from
[Behaviour.lean](../../spec/HairyCairoSpec/Calls/Behaviour.lean). Give each hypothesis a new name, as the file does. If you
use one name again, `rfl` can keep the old hypothesis under this name, and the next step fails with a type error.

## Get it for compiled code

There are two ways. Both need only one line on top of your proof.

**From the pinned class.** Use this for the class in
[conformance/openzeppelin-erc20](../../conformance/openzeppelin-erc20/README.md), or a class that `hc optimize --contract` made from it:

```lean
theorem announced_by_original {x : Optimized} {old new : V1.Sierra} {casm : V1.Casm} {cert : V1.Cert} {doors : Doors}
    (valid : x.Valid old new casm cert) (reads : x.join.reads transferCode = true)
    (leads : x.leads cert doors transferSelector transferCode.entry = true) :
    x.Answers casm cert doors transferSelector Announced :=
  (transfer_answers valid reads leads).mono fun _ _ _ runs => transfer_announced runs
```

**From the Cairo source.** Use this for another token with the same text of `transfer`. It is experimental, and it trusts our reader
of Cairo:

```lean
theorem announced_by_source (link : Link p costs b P e) (accepted : link.gap = none) (text : e.act = .ok transferAct) :
    Keeps p b e.make e.selector Announced :=
  (summarized link accepted text ⟨.transfer, fun _ => transfer_meets⟩).mono fun _ _ _ _ runs => transfer_announced runs
```

For a source that has no summary, `Link.carry` in [Calls.lean](../../checker/HairyCairoChecker/Contract/Calls.lean) gives the same
result from a proof about the source itself.

`Answers` and `Keeps` are about every run that satisfies [the premises about a run](properties.md#the-premises-about-a-run). Those
premises are assumptions. The theorem does not say that a call ends, that a run exists, or that the class does what you want.

## Is the theorem about my class?

`valid`, `reads` and `leads` are facts about your files. `Check.lean` decides them. First make the files with `hc certify`, in a
checkout of hairy-cairo where [the tools are built](install.md):

<!-- not run: it names a file of yours -->
```sh
hc certify NEW --original conformance/openzeppelin-erc20/class.json \
  --require sierra-to-casm,optimized-to-original -o EVIDENCE
```

Then run the program in your project:

<!-- not run: it names a file of yours -->
```sh
lake env lean --run Check.lean EVIDENCE
```

```text
MyToken.announced_by_original holds for transfer of this class
```

We ran it for the class in `conformance/openzeppelin-erc20` as its own original, and for the version that `hc optimize --contract`
makes from it. Both have the theorem. A copy of the class whose `transfer` emits no event is refused. One run took a minute, because Lean
interprets the program.

For a class that the theorem is not about, it prints a line that starts with `refused:` and ends with exit code 1. The program runs the check of the pair again
and does not believe the report of `hc certify`.

Two limits of this step:

- It is a run of compiled Lean code, and not a proof that the kernel checked for your files. You trust the Lean compiler and the
  readers of the files, as you do with `hc-check`.
- `Check.lean` covers the first way only. For the second way, `hc-check contract-source` decides the hypotheses, and
  [properties.md](properties.md#what-you-get) says how to read its answer.

## Which axioms does it use?

<!-- not run: tools/test_lean_project.py tests this project -->
```sh
echo 'import MyToken
#print axioms MyToken.announced_by_original' > Axioms.lean
lake env lean Axioms.lean
```

```text
'MyToken.announced_by_original' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those are the three standard axioms of Lean. Assumptions about Starknet and the machine are not in this list. They are premises
inside `Answers`, so read them there.

## Next

- Another entry point: `approve`, `transfer_from` and `transferFrom` have summaries and theorems with the same shape in
  [Erc20.lean](../../checker/HairyCairoChecker/Improve/OpenZeppelin/Erc20.lean).
- Another theorem: [the map of the Lean code](../reference/lean-map.md) lists the main ones.
- A newer commit: change `rev` and `lean-toolchain` together, then run `lake update`.
