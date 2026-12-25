# Troubleshooting

Find your message in a table. For problems with the build, see
[When something fails](install.md#when-something-fails) on the installation page. If the report says
`NOT CERTIFIED`, see [Refusals](read-a-report.md#refusals).

## The command does not start

| Message | What to do |
| --- | --- |
| `command not found: hc` | Put the tools on your `PATH`: `export PATH="$PWD/build/bin:$PATH"` in the checkout, or the line on the [download](download.md#get-it) page. Each new terminal needs it. |
| `cannot run hc-hs`, `cannot run hc-check` | `hc` looks for the other programs in its own directory. Do not move `hc` alone. |
| `error: unexpected argument` | The option does not exist in this build. `hc certify --help` lists the options. Run `make install` after `git pull`. |

## The report starts with ERROR

`ERROR: this run proves nothing` means what it says. Do not count it as a refusal or as a pass.

| Text in the report | What to do |
| --- | --- |
| `no gas costs. Install hc-oracle` | `hc-oracle` is missing. Run `make install`, or use `--no-gas` to check the program without a gas counter. That is another program. |
| `stopped after the time limit` | Give more time: `--timeout 3600`. Large contracts and a busy machine need it. |
| `gave an untrusted answer` | The answer of a tool does not fit the files. Run `unset` for each variable that starts with `HC_`, because it can name another version of a tool. Then run `make install` again. If it stays, report it. |
| `the list of files from the front end hc-hs does not fit the program` | `hc-hs` read other files than the ones that belong to your program. Nothing was proved. Do the same as for an untrusted answer. |
| `hc-oracle gave another Sierra program` | The two programs that read a contract class do not agree. Nothing was proved. Do the same as for an untrusted answer. |
| `the official front end in hc-oracle failed` | `hc-oracle` crashed on your program, or it comes from another version. Run `unset HC_ORACLE`. If it stays, please report it, with the program. |
| `the official front end allows no claim about the source` | `--require` names a claim that `--frontend upstream` can never reach. Leave out one of the two. |
| `second-backend failed` | Our two compilers made different CASM. Nothing was proved. This is a fault in one of them. Please report it, with the program. |
| `changed during the run` | An editor or another program wrote to a file of your program. In a workspace it can be a file of any member. Run it again. |
| `HC_CORELIB names another core library` | A Scarb project uses the core library of Scarb. Run `unset HC_CORELIB`. |
| `Scarb printed no metadata` | The text after it comes from Scarb. Try `scarb metadata --format-version 1` in the directory of the project. |
| `Scarb metadata failed` | The text after it comes from Scarb, and often names a line of `Scarb.toml`. `hc` never downloads anything. If a dependency is missing, run `scarb fetch` in the directory of the project once. |
| `A project needs Scarb 2.22.0`, `expected Scarb and Cairo 2.22.0` | See [Build a Scarb project](install.md#build-a-scarb-project). |
| `opening ...`, `reading ...` | The file is missing, or you may not read it. |
| `destination already exists` | The directory after `-o` exists, for example because you ran the same command before. Nothing is overwritten. Remove the directory, or give another name. |

To see which variables are set:

```sh
env | grep '^HC_' || echo "no variable starts with HC_"
```

```text
no variable starts with HC_
```

## `hc optimize`, `hc verify` or `o2-run` stops

| Message | What to do |
| --- | --- |
| `say what the program is for` | Add `--no-gas`, `--preserve-gas` or `--contract`. [Optimize for gas](optimize.md) says which one fits. |
| `the official Cairo 2.22.0 front end can` | Our front end does not support the program. Use the command in the last line. |
| `is not Cairo source` | You gave a Sierra file. Add `--sierra`. |
| `is a contract class` | The optimizer reads the Sierra of the class. [Contracts](optimize.md#contracts-and-never-dearer) shows how to get it. |
| `has 2 targets, and this command takes one` | Give the directory of one package, and not the workspace. |
| `expected ident at line 1 column 2`, from `o2-run` | `o2-run` runs Sierra and not Cairo. [Compile the program first](first-program.md#run-it), and give it the file `sierra.json`. |

## The result is not what I expected

**The report has fewer claims than yesterday.** Compare the `Checks` part of both reports. A new operation or a
new type in a signature is the usual reason. `--require` makes such a loss visible in [CI](ci.md).

**My program is not supported.** If the report prints a command with `--frontend upstream`, the official front end can
compile your program. [Check a program that prints](first-program.md#programs-that-print) shows what you then get.

**`typed` is missing.** Look for `typed-family`. Programs that can panic get that claim instead.

**With `--no-gas` the program has more claims, or fewer.** Without a gas counter it is another program. Do not
use its result for the program with gas.

**The official compiler gives other CASM.** Our compiler makes its own Sierra from your source, so the CASM can
differ. The proof is about the files that `hc certify` made. Keep them with `-o`.

**The optimizer changed nothing.** That is a normal result. See [Optimize for gas](optimize.md#when-nothing-changes).

## Report a fault

Open an [issue](https://github.com/teddyjfpender/hairy-cairo/issues). Issues are public, so do not
add code or data that is not. Please give:

* the commit (`git rev-parse HEAD`) and the platform
* the smallest program that shows the fault
* the command, and the report as JSON (`--json`). It contains the paths and digests of your files.

If the checker *accepted* something that is wrong, say so in the title. That is the most serious kind of fault.
