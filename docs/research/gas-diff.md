# How often is the first cause of `hc gas diff` right?

Status: measured on 2026-12-24 with 20 commits of public Cairo projects. The first version of the
command named the right cause first for 7 commits, a wrong one for 5, and stopped with an error on
8. The errors were two faults of the command. After the repairs it names the right cause first for
14, warns for 1 that the calls do not match, and is wrong for 5.

This is a small test of one tool by its own author. It shows typical misses. It is not a rate for
your project.

## How the commits were chosen

1. Twelve public repositories with Cairo contracts were listed. A commit is a candidate if it is
   from June 2025 or later, changes at most 80 lines of Cairo outside of tests, changes no
   dependency and no tool version, and uses `snforge_std` 0.50 or newer. Three repositories had
   none.
2. The list of candidates was fixed before the first run of `hc gas diff` on any of them.
3. For each candidate, newest first, both versions were tested with Starknet Foundry. A commit is
   taken if Foundry's own gas report changes for a contract function in some test. `hc gas` had no
   part in this choice. At most 8 commits come from one repository.
4. Of each commit, the three tests with the largest change were kept.
5. The entry point to look at and its main cause were written down from the text of the commit and
   from Foundry's report, before the command saw the commit.

Of 65 tried commits, 20 changed gas, 33 did not, and 12 gave no gas report. The search stopped at
20.

These choices were changed on the way, all before the command saw the commits concerned:

* Tests on a forked network are skipped in both versions, because they need a node.
* Commits of `starknet-privacy` ask for a nightly Foundry. They ran first with Foundry 0.56.0, which
  passed only six tests. They were run again with the nightly version that they ask for.

## Results

`Right` means that the first cause of the entry point is on a line of the expected edit. `Known gas`
is the part of the change, over all entry points, that has a cause and is not `unknown`.

| Commit | Entry point | First version | Current version | Pairs of calls | Known gas |
| --- | --- | --- | --- | ---: | ---: |
| [starknet-contracts d65855ac](https://github.com/EkuboProtocol/starknet-contracts/commit/d65855ace199) | `TWAMM.execute_virtual_orders` | no | no | 468 | 98% |
| [starknet-contracts 206b1f50](https://github.com/EkuboProtocol/starknet-contracts/commit/206b1f50dbcd) | `Positions.mint_and_deposit_and_clear_both` | no | yes | 521 | 100% |
| [starkware-starknet-utils 77b55583](https://github.com/starkware-libs/starkware-starknet-utils/commit/77b555831bba) | `MultiExecutor.submit_calls` | no | no | 21 | 100% |
| [cairo-contracts a45b69b5](https://github.com/OpenZeppelin/cairo-contracts/commit/a45b69b59f18) | `Falcon512ShakeAccountMock.constructor` | yes | yes | 8 | 97% |
| [piltover 3fe96d23](https://github.com/keep-starknet-strange/piltover/commit/3fe96d234c5f) | `config_mock.set_facts_registry` | yes | yes | 10 | 93% |
| [starknet-contracts 26fe6cb4](https://github.com/EkuboProtocol/starknet-contracts/commit/26fe6cb4d352) | `LimitOrders.after_swap` | yes | yes | 202 | 97% |
| [starknet-contracts a4499fc3](https://github.com/EkuboProtocol/starknet-contracts/commit/a4499fc344ec) | `Core.set_call_points` | yes | yes | 348 | 100% |
| [game-components 5e48f226](https://github.com/Provable-Games/game-components/commit/5e48f2268244) | `MockLeaderboardContract.find_position` | yes | yes | 8 | 65% |
| [game-components 8789879a](https://github.com/Provable-Games/game-components/commit/8789879a1501) | `EntryRequirementMock.get_entry_requirement` | no, rank 3 | no, rank 3 | 22 | 84% |
| [starknet-privacy 539f9e1f](https://github.com/starknet-innovation/starknet-privacy/commit/539f9e1f3ef8) | `Privacy.set_auditor_public_key` | yes | yes | 10 | 50% |
| [starknet-privacy c5e2fb53](https://github.com/starknet-innovation/starknet-privacy/commit/c5e2fb53812d) | `Privacy.get_note` | stopped | yes | 230 | 72% |
| [starknet-privacy 8b0a4a25](https://github.com/starknet-innovation/starknet-privacy/commit/8b0a4a259043) | `Privacy.__execute__` | stopped | yes | 136 | 100% |
| [starknet-privacy 15b03d04](https://github.com/starknet-innovation/starknet-privacy/commit/15b03d04e37e) | `Privacy.apply_actions` | stopped | no | 179 | 69% |
| [starknet-privacy b224c61c](https://github.com/starknet-innovation/starknet-privacy/commit/b224c61cee66) | `Privacy.compile_actions` | stopped | yes | 283 | 100% |
| [starknet-privacy 2dfe2845](https://github.com/starknet-innovation/starknet-privacy/commit/2dfe28456348) | `Privacy.apply_actions` | stopped | yes | 124 | 69% |
| [starknet-privacy f2b285b5](https://github.com/starknet-innovation/starknet-privacy/commit/f2b285b5ea97) | `Privacy.__execute__` | no, rank 3 | no, rank 3 | 29 | 82% |
| [starknet-privacy fbff410d](https://github.com/starknet-innovation/starknet-privacy/commit/fbff410d2e59) | `Privacy.apply_actions` | stopped | yes | 263 | 87% |
| [starknet-perpetual 4f7dafb8](https://github.com/starkware-libs/starknet-perpetual/commit/4f7dafb8ab05) | `AssetsManager.add_spot_asset` | stopped | yes | 227 | 100% |
| [starknet-perpetual 273f5c6d](https://github.com/starkware-libs/starknet-perpetual/commit/273f5c6d0fb5) | `Core.multi_trade` | stopped | warning only | 414 | 97% |
| [starknet-contracts 8a4612d1](https://github.com/EkuboProtocol/starknet-contracts/commit/8a4612d1dbc0) | `TWAMM.forwarded` | yes | yes | 316 | 100% |

The command compared 3 819 pairs of calls. In 11 of them the class has no source, and the report
says `unknown`. In every other call the lines add up to Foundry's total.

Only the first version ran blind on all commits. The current version was changed after misses on
this list, so its result is not a blind test. Only 8a4612d1 came after the last change, and there
both versions are right.

## What the test found

**The command stopped on 8 commits.** The check against Foundry's total caught both faults, and no
wrong report was printed.

* Seven commits use a dictionary with repeated keys. Cairo gives gas back for each repeated key when
  the dictionary ends, and the first version did not know this. It now counts these keys in the
  trace.
* One commit calls two classes without a name. The gas report shortens their hashes, and the first
  version could not tell them apart.

**The cause was in another contract.** In 206b1f50, and in b224c61c after the first repair, the
command said only that a called contract costs another amount. The report now also names the largest
cause in that contract.

## The misses that remain

* **d65855ac**: the command follows the call to `TWAMM.locked` and names an edited line there that
  calls `muldiv`. The expected lines were other edits of the same commit, in the exponent function.
* **77b55583**: an `if` with a `return` moved above another statement. The command names the
  statement that now runs after it, and not the `if`.
* **8789879a**: a constant got another value and a condition was edited too. The command puts the
  condition first and the constant third.
* **15b03d04**: the tests send other data than before, so most of the change is not in the contract.
  The command warns that the pairs of calls can be wrong, and still names a call as the first cause.
* **f2b285b5**: the test makes 9 calls and made 7 before. The command compares calls by position, so
  it compares different calls. It warns, and the first cause is wrong.
* **273f5c6d** (`warning only`): the test makes 11 calls and made 1 before. The expected answer was
  the warning. The first cause in the report has no meaning there.

So read the warning about the number of calls first. If it names your test, compare a test that did
not change.

Much of the gas can also stay `unknown`: half of the change in 539f9e1f, and about a third in
5e48f226, 2dfe2845 and 15b03d04. This is gas on lines that nobody edited, where the compiler
produced other code.
