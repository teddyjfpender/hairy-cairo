# Errors with a code

An error of `hc` has a reason and, if the cause is known, a code and one next step. The first word says what the
exit code says: `error:`, `refused:` or `unknown:`, as in all [commands](reference/conventions.md#text).

```
error: target/dev/app_Vault.contract_class.json is older than src/lib.cairo, and `scarb build` makes another class now. An answer about this file would not be about your source
next: run `scarb build` in /work/app and then this command again. To use the old file on purpose, add --allow-stale
code: stale-class
help: hc explain stale-class
```

`hc explain stale-class` prints the row of this table. It also explains a code of a check, such as `hc explain OBL-COMPLETE`, a
claim, such as `hc explain typed-family`, and a message in quotes. The text comes from this page, [Read a
report](guide/read-a-report.md) and [Troubleshooting](guide/troubleshooting.md). `hc explain` alone lists the codes.

| Code | Meaning | What to do |
| --- | --- | --- |
| `usage` | The command line is not valid, or a file is not of the kind that the command takes. | `next` names the kind. `hc COMMAND --help` lists the arguments. |
| `stale-class` | A class file is older than its source, and a new build does not give the same class or needs another Scarb. | Run `scarb build`, or set `HC_SCARB`. See [A class file that is older than its source](#a-class-file-that-is-older-than-its-source). |
| `stale-traces` | The source, `Scarb.toml` or `Scarb.lock` of the package, or of one that it uses by a path, changed after the tests ran, so the saved traces belong to another program. Or the directory is a copy, and the traces in it are about the files of the original. | Run the command with `--run`. See [Run the tests again](gas.md#run-the-tests-again-after-an-edit). |
| `missing-traces` | `hc gas` or `hc advise` found no saved test run, or one that was stopped before its last test. | Run the command in `next`, which runs the tests with Starknet Foundry. |
| `unknown-entry-point` | The class has no entry point with this name or selector, or no saved test call has it. | Use a name from the message or from the report without `--entry`. |
| `unknown-test` | No test has a name with the text of `--test` in it, or the project has no test. | Leave out `--test`, or give a part of a name that `snforge test` prints. |
| `unknown-parameter` | `hc bound` has no parameter with the name that `--set` gives. | Use one of the names in the message. |
| `other-input` | `hc verify` got another source or other options than the ones that made the bundle. | The message says which. |
| `build-failed` | `hc gas --run` or `hc advise --run` could not build your project, or `hc run` could not compile your program. | The reason has the first error of the compiler. |
| `foundry-failed` | Starknet Foundry ran no test or stopped early, and the source is not to blame. | The reason has the messages of Foundry. An old `universal-sierra-compiler` is a common cause. |
| `check-failed` | A check of `hc certify` crashed, ran out of time, or gave an answer that does not fit. | `next` says it for a time limit. [Troubleshooting](guide/troubleshooting.md#the-report-starts-with-error) has the other reasons. |
| `missing-program` | A program that `hc` starts is not there. | `next` says which one and how to get it. For a program of hairy-cairo run `make install`, and do not move `hc` alone. |
| `wrong-version` | A program that `hc` starts is there, and it has another version than the command needs. Most often it is `scarb`. | Set the variable that `next` names, such as `HC_SCARB`, to the right version. See [Build a Scarb project](guide/install.md#build-a-scarb-project). |
| `missing-file` | A file or a directory is not there. Most often the path on the command line has a mistake. | `next` names a file with almost the same name, if there is one. |
| `output-exists` | The directory for the results is there already. Nothing in it was changed. | Name a new directory, or remove this one if you do not need it. |
| `refused` | A check refused a bundle or a program, or no change was accepted. The answer is no. The text form has no line `code:` then. | Read the reason. |
| `unsupported` | The input is valid, and this command does not support it. | The reason names the part. It is not an error of the input. |
| `other` | Everything else. The text form has no line `code:` then. | Read the reason. |

A code keeps its meaning. New codes can appear.

## For programs

With `--json`, a [command with a report](reference/conventions.md) prints an error as JSON on the standard output, where
the report would be, and not on the error output:

| Field | Content |
| --- | --- |
| `format` | `hc-error/v1` |
| `command`, `exit_code` | The command and its [exit code](reference/conventions.md#exit-codes) |
| `result` | `error`, `refused` or `unknown`, as in the text form |
| `code`, `reason` | The code from the table, and the reason as text |
| `next` | The next step as text, or `null` |

`hc certify --json` prints its [usual report](certify.md#the-json-report) with `code` and `next`. For a wrong option it
prints the form above, because there is no report.

Each report has the same field `next`. It is `null` if there is nothing left to do, for example if every entry point is
the same.

## A class file that is older than its source

`hc diff`, `hc same`, `hc bound` and `hc certify` read a class file that `scarb build` made. After an edit, that file still has the
old code. `snforge test` and an editor do not renew it. An answer about it is easy to take for an answer about the
edit.

So if a class file is in the directory `target` of a Scarb project, or in another output directory that Scarb made inside
the project (`SCARB_TARGET_DIR`, `--target-dir`), these commands look for `.cairo` files and manifests that are newer. They look in the project, and in packages that its manifests name with `path`. A newer
file alone says little: a checkout also sets new times. If there is one, `scarb --offline build` runs with a private
target directory, and the command goes on if the result is the same class. This takes as long as a build
without a cache, and leaves nothing in your project: `Scarb.lock` is put back as it was. Like each build, it runs the
build plugins of the project, so a line on the error output says that it starts. A copy in another directory is not
compared, so you can keep an old version next to the project.

**Use these commands only on projects whose build you would run.** A build runs programs that the project chooses, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

A class names the version of its compiler. If `scarb` in your project has another Cairo version than the class, a new
build would give another class of any source. Then nothing is built, and the error names both versions:

```
error: target/dev/app_Vault.contract_class.json is older than src/lib.cairo, and a new build cannot show whether it is still the class of your source: the class names Cairo 2.22.0, and `scarb` has Cairo 2.18.0
next: set HC_SCARB to the program of a Scarb with Cairo 2.22.0 and run this command again. If your source is for Cairo 2.18.0 now, run `scarb build` in /work/app first. To use the old file on purpose, add --allow-stale
code: stale-class
help: hc explain stale-class
```

Do not just run `scarb build` in this case. It replaces the class with one of the other compiler, which has another class
hash than the one that you or your client declared.

A class file that is in no output directory of a Scarb project has no source to compare with. The report then has the warning
`nothing shows that FILE is your source as it is now`. That is right for a class that somebody else deployed. For your own code,
use the file in the target directory.

`--allow-stale` skips the comparison and the build. The report then has a warning, and in the JSON `source_check`
says what is known:

| Field of `source_check` | Content |
| --- | --- |
| `result` | `current`, or `unknown` with `--allow-stale` or for a file that is not in an output directory of a Scarb project. `hc same`, `hc diff`, `hc bound` and `hc certify` warn then, the first two only for the new version. |
| `newer` | The source files that are newer than the class |
| `reason` | How the result is known, as text |

`current` compares files on your disk. It does not say that the class on the network has this source.
