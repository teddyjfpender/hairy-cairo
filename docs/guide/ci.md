# Use hc certify in CI

CI is a service that runs checks on each change of a repository. `hc certify` fits in because it answers
with an exit code:

| Exit code | Meaning | What CI should do |
| --- | --- | --- |
| 0 | Certified, and every required claim was reached | Pass |
| 1 | Not certified, or a required claim is missing | Fail. Read the report. |
| 2 | The run proves nothing: a tool failed, or the command was wrong | Fail. Look at the setup first. |

## Decide what to require

Without options, the command passes if the step from Sierra to CASM is proved. Name the claims that your
project has today. Then CI fails when a change loses one:

```sh
export PATH="$PWD/build/bin:$PATH"
export HC_SCARB="$(python3 -I tools/fetch_scarb.py --target-cairo 2.22.0)"
mkdir -p build/guide
cp -R docs/guide/examples/library build/guide/library
cd build/guide
hc certify library --require typed-family --report certify.json | head -n 2
```

```text
CERTIFIED: Sierra to CASM
  Claims: lowered-to-sierra, sierra-to-casm, typed-family, source-to-sierra
```

Do not require more than you have. Start without `--require`, look at the line `Claims:`, and copy it.
If your project prints or needs the [official front end](first-program.md#programs-that-print) for another reason, add
`--frontend upstream`. Then only claims that start at Sierra are possible.

`certify.json` is the report for programs. Read the result and the claims from it, and not from the text:

```sh
python3 -c 'import json; r = json.load(open("certify.json")); print(r["result"], r["claims"])'
```

```text
certified ['lowered-to-sierra', 'sierra-to-casm', 'typed-family', 'source-to-sierra']
```

[The JSON report](../certify.md#the-json-report) lists the fields. A project with several targets gets the
claims that all targets have.

## A GitHub Actions file

[examples/certify.yml](examples/certify.yml) is a complete workflow. Copy it to
`.github/workflows/certify.yml` in your own repository, and set `HAIRY_CAIRO` to the commit that you
want to use. It installs the toolchains, builds hairy-cairo once and keeps the result in the cache. Once there is
a release, the [download](download.md) can replace the build. We have not tried that in CI.

What we have tested: our own tests run the commands of the step `Certify` on
[examples/library](examples/library/src/lib.cairo). **We have not run the whole file on GitHub.** The first
run builds everything, so expect it to take long.

Some rules that keep the answer honest:

* Pin the full commit of hairy-cairo. Another version can have other checks.
* Do not take the checker from a place that the change under test can write to, such as a cache of a fork.
* Do not hide exit code 2. It says that nothing was proved.
* Set no variable that starts with `HC_`, except `HC_SCARB`. They replace the tools.

## Contracts

Build the contract first and check the class file:

<!-- not run: it names a file of yours -->
```sh
"$HC_SCARB" build
hc certify target/dev/my_contract.contract_class.json
```

Add `--require contract-class` if whole calls of every entry point must be covered. Many contracts reach that only for
some entry points. [Certify a contract](certify-a-contract.md) says what this covers.
