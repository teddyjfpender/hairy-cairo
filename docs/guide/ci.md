# Use hc certify in CI

*Step 5 of [the path for a contract](README.md). Before: [look for a cheaper class](optimize.md).*

You get a job that fails when a change loses a proof. CI is a service that runs checks on each change of a repository. `hc certify` fits
in because it answers with an exit code:

| Exit code | Meaning | What CI should do |
| --- | --- | --- |
| 0 | Certified, and every required claim was reached | Pass |
| 1 | Not certified, or a required claim is missing | Fail. Read the report. |
| 2 | The run proves nothing: a tool failed, or the command was wrong | Fail. Look at the setup first. |

[The other commands](../reference/conventions.md#exit-codes) use the same codes, and 3 for unknown.

## Decide what to require

Without options, the command passes if the step from Sierra to CASM is proved. Name the claims that your project has today. Then CI fails
when a change loses one. Try it with the vault, from the root of the hairy-cairo checkout or of the unpacked [download](download.md):

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
rm -rf build/guide/vault
mkdir -p build/guide
cp -R docs/guide/examples/vault build/guide/vault
cd build/guide/vault
"$HC_SCARB" --quiet --release build
hc certify target/release/vault_Vault.contract_class.json --require finished-calls --report certify.json | head -n 2
```

```text
CERTIFIED: Sierra to CASM
  Claims: sierra-to-casm, finished-calls, finished-calls-listed
```

Do not require more than you have:

| Your input | Start with | Then |
| --- | --- | --- |
| A contract class | `--require finished-calls` | If it fails, only some entry points are covered. `--require finished-calls-listed` accepts that. Without one of the two, calls are not checked. |
| An optimized class | `--original OLD --require optimized-to-original` | See [Look for a cheaper class](optimize.md#verify-it) |
| A library or an executable | No `--require` | Copy a claim from the line `Claims:`, such as `typed-family`. A project with several targets gets the claims that all targets have. With the [official front end](first-program.md#the-official-front-end) (`--frontend upstream`), only claims that start at Sierra are possible. |

`finished-calls-listed` does not notice if one more entry point is refused. The report lists the covered ones, so compare them if that matters.

`certify.json` is the report for programs. Read the result and the claims from it, and not from the text:

```sh
python3 -c 'import json; r = json.load(open("certify.json")); print(r["result"], r["claims"])'
cd ../../..
```

```text
certified ['sierra-to-casm', 'finished-calls', 'finished-calls-listed']
```

[The JSON report](../certify.md#the-json-report) lists the fields.

## A GitHub Actions file

Copy one of these to `.github/workflows/certify.yml` in your own repository, and set `HAIRY_CAIRO` to the commit that you want to use:

| File | For |
| --- | --- |
| [examples/contract.yml](examples/contract.yml) | A contract. It certifies the class and requires `finished-calls`. Then it looks for a cheaper class and checks the result. Change the name of the class. Delete the second part if you do not declare an optimized class. |
| [examples/certify.yml](examples/certify.yml) | A library or an executable |

They install the toolchains, build hairy-cairo once and keep the result in the cache.

What we have tested: our own tests run the commands of the step `Certify` of both files on the examples. **We have not run a whole file on
GitHub.** The first run builds everything, so expect it to take long.

On a runner with Apple silicon, the [download](download.md) can replace the build. **We have not tried that in CI**, and the
programs were built on macOS 27.3, which is newer than the runner `macos-15` of the example. Name the version, and compare with the digest that you copied from
[its release notes](https://github.com/teddyjfpender/hairy-cairo/releases), not with the file next to the archive:

<!-- not run: it needs a published release -->
```sh
curl -fLO https://github.com/teddyjfpender/hairy-cairo/releases/download/v0.2.0/hairy-cairo-macos-arm64.tar.gz
echo "$HAIRY_CAIRO_SHA256  hairy-cairo-macos-arm64.tar.gz" | shasum -a 256 -c
tar xzf hairy-cairo-macos-arm64.tar.gz
export PATH="$PWD/hairy-cairo/bin:$PATH"
```

Some rules that keep the answer honest:

* Pin the full commit of hairy-cairo. Another version can have other checks.
* Build with the profile that you declare, such as `--release`. Another profile can give another class.
* Do not take the checker from a place that the change under test can write to, such as a cache of a fork.
* Do not hide exit code 2. It says that nothing was proved.
* Set no variable that starts with `HC_`, except `HC_SCARB`. They replace the tools.

## Check what a pull request changes

[`hc review`](review-a-pull-request.md) puts the answers of the next commands on one page, with one exit code and one file of
reviewed changes. Use the single commands if you want a job for each question.

[`hc same`](../same.md) compares the behaviour of two builds, and [`hc gas diff`](../gas.md) the gas of the tests.
Check out the old version next to the new one, build both with the profile that you declare, and compare:

<!-- not run: it names a file of yours -->
```sh
git worktree add ../before origin/main
(cd ../before && "$HC_SCARB" --release build) && "$HC_SCARB" --release build
hc same ../before/target/release target/release --expect expected-changes.txt \
  --report same.json --markdown same.md
hc gas diff ../before . --run --release --max-increase 1% --report gas.json --markdown gas.md
```

| Exit code | `hc same` | `hc gas diff` |
| --- | --- | --- |
| 0 | All entry points are proved the same, or the file expects their answer | No call is over its limit |
| 1 | An unexpected difference was shown | A call is over its limit |
| 2 | An error, without a report | An error, without a report |
| 3 | Something unexpected is not decided, or only one version has it | A call or a test could not be measured |

Both commands have to run, also if the first one fails, so keep their exit codes and fail at the end. The Markdown
files are short tables for a comment or for the summary of the job. They exist after an error, too. The
JSON files have everything else.

`expected-changes.txt` [lists the entry points](../same.md#in-ci) that the pull request changes on purpose. If gas may
grow for one of them, add a limit such as `--max-increase Vault.deposit=20000`.

If the tests of the old version take too long, let the job of the main branch save `hc gas . --run --release --report
base.json`, and give [this file](../gas.md#without-the-old-version) to `hc gas diff` in place of `../before`. Take it from the
main branch and not from the pull request, which could raise its numbers.

To show a reviewer which entry points, parts of the ABI and sizes changed, add
`hc diff ../before/target/release target/release --markdown diff.md`. [`hc diff`](../diff.md) ends with exit code 1 for every
change, so do not fail the job for that.

Next: [read a report](read-a-report.md), when the job fails or when somebody asks what a claim means.
