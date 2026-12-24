# Persona loops

A persona loop improves hairy-cairo by using it. One agent plays a user and does real work with the tools. A second
agent, the engineer, fixes what hurt. Then a new user, who knows nothing of the first one, tries again with other tasks.

This page is for people who develop hairy-cairo with coding agents. The files are in `tools/persona_loop/`.

## What a loop can tell you

It finds wrong or misleading output, steps that nobody can follow, missing features and slow commands.
It does **not** show that real teams want a feature, because its users are simulated. Show the result to real
Cairo developers too.

## One round

1. **Use.** The user does at least three real tasks from start to finish. They see only the README, the user pages, `--help`
   and the output. If they need the source to go on, the task counts as "done with help from outside the docs".
2. **Check.** They compare each answer with an independent source: a run, `snforge`, the official compiler or a
   calculation by hand.
3. **Compare.** They do the same task with the best other tool for it. See the next section.
4. **Report.** At most 12 findings, each with a command that reproduces it. The order is: wrong or misleading, blocked,
   slowed, missing feature, polish.
5. **Improve.** The engineer reproduces each finding first, then fixes it in that order. Each fix has a test that failed
   before. The user pages change with the behaviour. A finding can be declined with a reason.
6. **Share.** The engineer brings the work to a shared branch and builds the tools from it for all other users.
7. **Try again.** A new user does other tasks first. Only then do they read the old findings and test them again.

A series has three to five rounds. It ends with a closing test, which repeats the comparison with round one, and with an
independent review that tries to refute the reports. The next series starts from the findings that are still open.

## Compare with another tool

Every main task and feature is compared with a tool that does the same or something similar. It may come from another
language if Cairo has none.

- **Run both on the same input** if you can, with the recommended settings of the other tool. Record its exact version.
- **If you cannot run it, read its official documentation,** and say that you only read it. Never claim a result for a tool that
  you did not run.
- **Compare** the result, correctness, time, number of steps, clarity, and what each tool can promise.
- **Let the other tool win** where it is better.
- **Write down one lesson:** what to adopt, what to leave to the other tool, and what only a compiler with proofs can do. If
  the other tool already does the job well, work with it and do not build it again.
- **Download with care:** official source, checked digest, a new directory, and no change to the system.
- Copy no code or text from the other tool.

`personas.json` names candidates for each persona. They are a starting point and not a judgement.

## The personas

| Key | Who | The question they bring |
| --- | --- | --- |
| `newcomer` | New to Cairo, no patience | Do I get something useful in ten minutes? |
| `gas` | DeFi developer | What makes my contract cheaper without breaking it? |
| `auditor` | Security reviewer | What exactly is proved, and what is not? |
| `compiler` | Compiler engineer | Is my new operation or rule correct, and worth it? |
| `upgrades` | Maintainer with CI | Can this change ship? |
| `agents` | Coding agent and the developer behind it | What do I do next, and can I trust the result? |

To add one, describe a person, their normal week, and what they lose if the tool is wrong. A persona that only repeats another one
finds nothing new.

## Run it

You need a coding agent that can run a script with several agents, such as the workflows of Claude Code, and a Git
worktree for each persona.

1. Make a **state directory** outside the repository. Copy `queue.sh` and `make_kit.sh` into it, and create the
   directories `claims` and `private`. Write `lanes.md`, a list of the features that others are building now.
2. Create the **shared branch** at the commit that you want to improve, for example `git branch preview`. Never check it out. Engineers
   update it with `git fetch . HEAD:preview`, which only moves it forward and sends nothing.
3. Build the first tools with `make_kit.sh WORKTREE`. Then write the path of that worktree and its commit into the file
   `PREVIEW` in the state directory. Engineers wait for this file.
4. Start `loop.js` once for each persona. Its arguments are the entry of `personas.json` and these fields:

| Field | Meaning |
| --- | --- |
| `state` | The state directory |
| `preview` | The name of the shared branch |
| `worktree`, `branch` | Where this engineer works |
| `builds` | Tools to use before the first shared build exists |
| `rounds` | Number of rounds, 3 if left out |
| `firstRound`, `history` | To go on from an earlier series: the next round number and the `history` that it returned |

The parts of `loop.js` can also be given to agents by hand, one prompt after the other.

## Rules that keep it honest and fast

- **A new user in each round.** A user who saw the fix knows the trick.
- **Claims come first.** Output that says more than was proved or measured is the most serious finding, also if everything
  else works.
- **One owner for each topic.** The engineer makes a directory in `claims` before starting. Two personas often find
  the same fault.
- **Never wait idle.** Long commands go through `queue.sh`, and the engineer goes on with something else.
- **One full check for all.** Engineers run targeted tests. The full `make check` runs once on the shared branch, together
  with a review, before anything goes to `main`.
- **Nothing leaves the machine.** No posts, uploads, deployments, wallets or keys.
- **Possible faults in the software of others stay private.** They go into `private`, never into the repository or an
  issue, until a person has decided how to report them.
- **Measure the loop itself.** After each round, look at finished tasks, "would use again", misleading outputs and findings that came
  back. If two rounds find only polish, change the tasks or the persona.

## What the first round found

On 24 December 2026, five personas tried the tools and reported about 60 findings. Many of the serious ones were about words and not
about proofs. `hc op` said "proved" about an operation that cannot run on some inputs. `hc bound` said "for all inputs" about
a limit that held only for the values that the user had set. `hc same` printed "no difference on 2000 of 2000
inputs" also when no input had reached the changed code. Each command had passed its own tests.
