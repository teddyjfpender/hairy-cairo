# Review a pull request with one page

`hc review` compares two versions of a contract and writes one page. It runs four commands and joins their answers:

| Part | Command | What it can say |
| --- | --- | --- |
| Behaviour | [`hc same`](../same.md) | An entry point is the same, by proof, or an input shows a difference |
| Interface and size | [`hc diff`](../diff.md) | Which code and which parts of the ABI changed, and whether Starknet takes the class |
| Storage | [`hc upgrade-check`](../upgrade-check.md) | Whether the new version reads what the old one wrote |
| Gas, only with `--gas` | [`hc gas diff`](../gas.md#compare-two-versions) | Which calls in your tests cost more |

It adds no analysis of its own. **It does not say that a change is right**, and an answer without a proof can be wrong.
Use it only on projects whose build you would run: [the storage part](../upgrade-check.md) says why.

## Try it

Copy the example contract twice, change the fee in one copy, and build both:

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
mkdir -p build/guide/review
cd build/guide/review
cp -R ../../../docs/guide/examples/vault old
cp -R ../../../docs/guide/examples/vault new
sed -i.bak 's/amount \* 25/amount * 30/' new/src/lib.cairo
(cd old && "$HC_SCARB" --offline --release build > build.txt)
(cd new && "$HC_SCARB" --offline --release build > build.txt)
```

Then compare them:

```sh
hc review old new --report review.json --markdown review.md 2> messages.txt || echo "exit code $?"
```

```text
result: finding
Open answers by the way in which they are known. measured: 1 different. Left out and not known: gas.

behaviour (hc same)
  proved     entry points: 1 same
  measured   entry points: 1 different
interface and size (hc diff)
  compared   code of the entry points: 1 changed, 1 equal
  compared   equal ABI: 1 class
  reported   the largest class is vault_Vault with 1381 felts of CASM, and before 1381. Starknet takes 81920
storage (hc upgrade-check)
  compared   variables: 2 same
gas (hc gas diff)
  unknown    left out: no --gas

vault_Vault behaviour share: different (measured)
  the returned data (on the input in the report). Differences that the search met, by kind: the returned data (33x), only the new version fails (1x). Others can exist

If you have reviewed an answer, put its line with a reason into the file of --accept:
  vault_Vault behaviour share = different b724b90af05e #

Each line says how it is known. Only a line with the word proved is a proof, with the assumptions in the report of its part. No line says that the new version is right.
next: correct the new version, or make sure that each change is wanted. Then put the line of each reviewed answer with a reason into the file of --accept
exit code 1
```

The word in the first line is the worst answer that nobody has accepted:

| Result | Exit code | Meaning |
| --- | --- | --- |
| `clear` | 0 | No part has an open answer. The page names the parts that you left out. |
| `finding` | 1 | Something is different, breaking, changed, removed, too large or over its limit, or a test fails |
| `failed` | 2 | A part has no report, for example because a program is missing or a class file is older than its source |
| `unknown` | 3 | Something could not be decided, or a part had nothing to read |

If several of them hold, the first one in the order `finding`, `failed`, `unknown` counts, and the page has all of them.
`--allow-unknown` turns 3 into 0. It never does that for `failed`. If there is no page at all, because of a wrong
option for example, the exit code is 2 too, and the files have the error.

## How strong is a line?

Each line has one of [these words](../reference/conventions.md#how-a-part-is-known): `proved`, `measured`, `compared`,
`estimated`, `reported` or `unknown`. The page counts each of them alone and never adds them up. "2 proved" and "2
measured" are not "4 good": a proof is about all inputs, and a measurement about the inputs that ran.

A part that failed, had nothing to read or was left out stands on the page as `unknown`, with the reason.

A contract that only the old version has is `removed`, which is a finding. One that only the new version has is
`no counterpart`, which is `unknown`: nothing was compared.

`review.md` is the page. It has the same lines as tables, and below them the full summary of each command. `review.json`
has the reports of all commands. Give the first one to people and the second one to programs.

## Accept a change that you want

The page has a line for each open answer. If you have reviewed one, put its line into a file, with a reason after
the `#`:

```sh
cat > new/reviewed.txt <<'END'
vault_Vault behaviour share = different b724b90af05e # the fee is 0.3 percent now
END
hc review old new --accept new/reviewed.txt 2> messages.txt | head -n 2
```

```text
result: clear
Nothing is open. Accepted by --accept: 1. Left out and not known: gas.
```

One file is enough for all parts. A line cannot hide a new answer, because the number in it is a fingerprint:

- **Behaviour:** of all code that the entry point reaches, in both versions. An edit in other code does not change it.
- **Interface:** of the change and of the types that it uses.
- **Storage:** [of the variable or the code](../upgrade-check.md#accept-what-you-have-reviewed). A file for `hc upgrade-check --accept`
  works here too.
- **Gas:** of the test, the call, both totals and the limit. For calls that are gone, of the test, the calls and their old totals.

If one of these changes, the answer is open again and has another number, and the page names the old line. The page also
shows what was accepted, with the reasons. There is no line for a part that failed, a test that fails or a source that
the compiler refuses, because nobody can review an answer that is not there. The fingerprint of `different` is about the code and not
about the input on the page. So read the change and not only this input.

## What it compares

- **Two projects.** The classes come from `target/release`, so build both versions first. With `--profile dev` they come from
  `target/dev`. The storage comes from the source. If a class file is older than its source and a new build
  gives another class, [the part fails](../errors.md#a-class-file-that-is-older-than-its-source).
- **Two class files, or two directories with class files.** A class has no types of its storage, so the storage is
  `unknown`. Leave it out with `--no-storage`, and the page says so.
- **Two projects and other classes**, for example the class from the network: `--classes OLD NEW`. The command cannot tell
  whether these classes belong to the sources.

If nothing changed, this is fast, because equal programs need no proof. A changed entry point can take the time of
`--timeout` twice.

## Compare the gas too

Save the traces of your tests in the new version, and compare with a report of the old one:

<!-- not run: it names a file of yours -->
```sh
(cd old && hc gas . --run --release --report ../base.json)
(cd new && hc gas . --run --release > gas.txt)
hc review old new --gas base.json new --max-increase 1%
```

In place of `base.json` you can give the directory `old` with its traces. Without `--max-increase`, the page shows how many calls
are dearer, and none is a finding. If a call is only in one version, for example because a test is gone, a note on the page says
so. With `--max-increase`, a call that only the old version has is also an open answer, `unknown`, because no limit can hold for
it. You can accept it. A call that only the new version has stays a note.

## In CI

[examples/review.yml](examples/review.yml) is a GitHub Actions workflow. Copy it to `.github/workflows/review.yml`, set `HAIRY_CAIRO`
to the commit that you want to use, and add an empty file `reviewed.txt` to your repository. The job builds
both versions, writes the page into its summary, and fails with the exit code of `hc review`.

Our tests run the commands of the step `Review` on the example contract. **We have not run the whole file on GitHub.**

- `reviewed.txt` comes from the pull request. So read its changes as a part of the review.
- [The rules for `hc certify` in CI](ci.md#a-github-actions-file) hold here too. Use the event `pull_request` and no secrets, because the job
  builds the code of the pull request.

## Options

| Option | Meaning |
| --- | --- |
| `--accept FILE` | Answers that somebody has reviewed |
| `--classes OLD NEW` | Take the classes from here |
| `--gas OLD NEW`, `--max-increase LIMIT` | Compare the gas, as [`hc gas diff`](../gas.md#compare-two-versions) does |
| `--no-storage` | Leave out the storage |
| `--profile NAME`, `--package NAME`, `--trust-plugin NAME` | For the projects, as in [`hc upgrade-check`](../upgrade-check.md#options). `--package` is about the storage only |
| `--inputs COUNT`, `--timeout SECONDS` | For the search and the proofs of [`hc same`](../same.md) |
| `--json`, `--report FILE`, `--markdown FILE`, `--allow-unknown`, `--allow-stale` | [As for all commands](../reference/conventions.md#options) |

## JSON

The format is `hc-review/v1`, with the [common fields](../reference/conventions.md#json) and:

| Field | Meaning |
| --- | --- |
| `lines[]` | Each answer that somebody has to look at, with `part`, `contract`, `kind`, `name`, `result`, `basis`, `text` and `accept_line`. `accepted` has the reason, or `null` if the answer is open. `weight` is `finding`, `failed` or `unknown`. |
| `open_by_basis` | The number of open answers for each `basis` and `result` |
| `parts[]` | `state` is `complete`, `failed`, `not run` or `left out`. `facts` has what the page says, `command_line` the command to repeat, and `report` its whole report, or `null` |
| `left_out` | The parts that nobody asked for |
| `expected`, `unused_lines` | The file of `--accept`, and its lines that fit no answer |
