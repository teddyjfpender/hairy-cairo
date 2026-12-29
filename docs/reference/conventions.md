# Conventions of the `hc` commands

These rules hold for the commands with a report: `certify`, `diff`, `same`, `upgrade-check`, `review`, `facts`, `panics`, `gas`, `gas diff`, `advise`,
`bound`, `optimize`, `verify`, `op`, `rule` and `run`. [Which command do I need?](../guide/README.md) leads to each of them.

## Exit codes

| Code | Meaning | Examples |
| --- | --- | --- |
| 0 | Yes, or the report is complete | Certified, all entry points are the same, no limit is exceeded |
| 1 | No: there is a finding | Not certified, a difference was shown, a call is over the limit, a check refused a bundle, a program panicked in `hc run` |
| 2 | Error: the command gives no answer | A wrong option, a damaged file, a tool that is missing |
| 3 | Unknown: a part could not be decided, measured or read | `hc same` has an entry point that is not decided |

`hc review` joins several commands. If one of them gave no answer and no other one has a finding, its code is 2, also with
`--allow-unknown`, and there is a report that names the part.

If there is a finding and also something unknown, the code is 1. `--allow-unknown` turns 3 into 0. The report
still names what is unknown. `hc certify`, `hc optimize`, `hc verify` and `hc op` have no report with 3:
what they cannot prove is not certified, and what the checker does not accept is not used. If our front end
does not support the source, or a class is too old, `hc optimize`, `hc verify` and `hc run` end with 3 and an
error that says so. `hc run` takes no class.

The [single steps](commands.md), such as `hc compile`, use 0, 1 for every error, and 3 for a program that they do
not support. A wrong option is 2 there too.

`hc explain` has no report. It ends with 0, or with 2 if no page explains the word.

## Options

| Option | Meaning |
| --- | --- |
| `--json` | Print the full report as JSON on standard output, and nothing else there |
| `--report FILE` | Also write the JSON report to a file |
| `--markdown FILE` | Also write a short summary to a file, for a pull request |
| `-o DIR`, `--out DIR` | Write other results, such as a program or pages, to a directory |
| `--entry NAME` | Only this entry point |
| `--allow-unknown` | Exit with 0 and not with 3 if something is unknown |
| `--allow-stale` | Accept a class file that is [older than its source](../errors.md#a-class-file-that-is-older-than-its-source) |
| `--timeout SECONDS` | A limit for time |
| `--inputs COUNT`, `--seed NUMBER` | How many inputs to run, and the seed that chooses them. The same seed gives the same inputs. |
| `--limit COUNT`, `--lines COUNT` | How much of the report to print |

An option that is not in a command's `--help` does not apply to it. The files of `--report` and `--markdown` never
replace a file that the command was given or reads as a program, a class, a rule, a proof or a saved test run. They also
never replace an existing Cairo file, Lean file, `Scarb.toml`, `Scarb.lock` or `cairo_project.toml`, wherever it is. They are empty until the work is done, and after an error they have the error, so nobody can take
the file of an earlier run for this one. `hc rule` writes its finished parts there on the way, with `null` as `result`. Only a wrong option leaves them as they were.

## Projects from somebody else

Use the commands only on projects whose build you would run. `hc certify`, `hc run`, `hc optimize`, `hc verify`, `hc build` and
`hc upgrade-check` ask Scarb what is in a project, even if they build nothing with it. Then Scarb can start Cargo in the directory of a
plugin that the project names by a path, and Cargo obeys the settings there, for example for the compiler that it starts. It can also write a
`Cargo.lock` there, and Scarb a `Scarb.lock` in the project. `hc same`, `hc diff`, `hc facts`, `hc panics`, `hc bound`
and `hc certify` can [build a project again](../errors.md#a-class-file-that-is-older-than-its-source) if a class file is older than its
source. `hc gas --run`, `hc gas diff --run`, `hc advise --run` and `hc advise --measure` build it and run its tests. A build runs
the plugins of the project. All these programs run with your rights, and nothing isolates them. A single Cairo file or a class file outside of a
project starts none of them.

## Text

The report goes to standard output. Messages go to standard error and start with a word:

| Word | Meaning |
| --- | --- |
| `error:` | The command stops, with exit code 2, or 1 for a single step |
| `refused:` | The answer is no, and there is no report. The exit code is 1. |
| `unknown:` | The command does not support the input and stops, with exit code 3 |
| `warning:` | The command goes on |
| `note:` | What the command starts now, and why it takes longer. In a terminal, a command that works for more than 10 seconds also says so, with the program that runs now. A log does not get these lines. |

The lines `next:`, `code:` and `help:` can follow: what to do now, the [code of the error](../errors.md), and the `hc explain` command that
says what it means. Do not read the text with a program.
It can change at any time.

## JSON

| Field | Meaning |
| --- | --- |
| `format` | `hc-COMMAND/v1`, for example `hc-bound/v1`, and `hc-gas-diff/v1` for `hc gas diff`. The manifest of `hc optimize` and `hc verify` has the format of its bundle, such as `hc-optimization/contract/v1`. |
| `result` | The answer in a word. Each command has its own words. |
| `exit_code` | The exit code of the command |
| `next` | One step that you can do now, as text, or `null`. The text report ends with it. |
| `basis` | How a part is known, with a word of the next table |

With `--json`, an error is JSON too, with the format [`hc-error/v1`](../errors.md#for-programs).

A new field can come at any time. A field that goes away or gets another meaning gives a new version.

## How a part is known

| Word | Meaning |
| --- | --- |
| `proved` | The checker or Lean accepted it, for all inputs, under the assumptions that the report names |
| `measured` | A run or a saved trace gave it. It holds for these inputs only. |
| `compared` | Two files, programs or numbers were compared |
| `estimated` | It was calculated without a proof, or a rule suggests it. It can be wrong. |
| `reported` | It comes from the input, another program or the protocol, and was not checked here |

`unknown` stands where the command does not know, and says nothing about your program. `hc certify` uses
finer words for its [claims](../certify.md). For the other commands,
[What each command claims](../spec/30-claims-of-commands.md) lists every sentence and field with a proof, a limit or a
saving, what is behind it, and what it does not say.
