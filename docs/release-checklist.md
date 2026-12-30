# Release checklist

What has to happen before a download is published. `make dist` does the building and testing. It publishes
nothing. **Publishing, the tag and the decisions below are the work of a person.**

**v0.1.0 was published on 25 December 2026 as source code only. v0.2.0 was published on 26 December 2026, with the first
download, for macOS on Apple silicon.** The decisions below are those for v0.2.0.

**December 28 candidate [#163](https://github.com/teddyjfpender/hairy-cairo/pull/163).**
Owner approval of O1–O6 is open. The earlier decision covered the informal assumption in that release.
Use the [evidence and open decisions](spec/os-assumptions.md#evidence-and-open-decisions) for this candidate.
Repeat the pinned build, Core comparison and [loader and verifier checks](spec/os-binding.md).
Require evidence for inner task boundaries and all accepted paths. Repeat the [trace comparison](spec/os-replay.md)
on the candidate program, including the missing branches. Reopen the review on any change.
Use the [combined corpus checks](spec/os-corpus.md#require-observed-branches-separately-from-volume)
for execution volume and observed branches. Inspect the [reference completion](spec/os-records.md#which-memory-the-checker-uses)
separately from the [modular evidence](spec/os-replay.md#checking-modular-data).
Resolve the [four class segmentation differences and strict class refusals](spec/os-class-rebuild.md)
before relying on this corpus for O2. Check the committed class at each dispatch and
preserve the refusal reports alongside any replacement evidence.
Record the independent reviews separately from any owner decision.

## Decisions first

| Question | State |
| --- | --- |
| Has the owner approved [the assumptions](assumptions.md)? | Yes, for v0.2.0, on 26 December 2026. The list below has what is new since v0.1.0. |
| Has an independent expert reviewed them? | No. [Issue 77](https://github.com/teddyjfpender/hairy-cairo/issues/77) tracks this, and [issue 111](https://github.com/teddyjfpender/hairy-cairo/issues/111) the weakest one: the builtins across the calls of a contract. The pages and the release notes must keep saying so. |
| May we distribute the programs with GNU MP linked into them? | The owner decided on 26 December 2026 to do so. **No lawyer has reviewed it.** See [the licences](#the-licences). |
| Which version? | v0.2.0. All packages still say `0.0.0`, as in v0.1.0, and `hc version` prints the commit. The text is also in `producer` fields of compiled files, so a new number would change recorded digests in tests. |
| Sign the programs? | Open. They have no signature of an Apple developer account and are not notarized. So macOS can block a copy that the Finder has unpacked. Signing needs an account and its keys. |
| Sign the archive? | Open. The digest next to a download does not show who made it. A signature or a build attestation would. |

### Assumptions that are new since v0.1.0

The owner approved these on 26 December 2026. That is not an expert review. The second one holds for every report. The others hold only
for the use in the last column.

| Assumption | Used by |
| --- | --- |
| `checker` now includes whoever built the archive, and the way it came to the user | Everybody who uses the download |
| The programs that `hc` starts do not change `hc`, each other or its private files | Every command that starts another program |
| With `HC_CORELIB`, the files of that directory count as the core library | Claims about the source, if the variable is set |
| `class_start`, `class_addresses`, `class_replies`, `class_prices` | `--require finished-calls` and `finished-calls-listed` |
| `starknet_os.program_tail`, `air.range_check`, `air.pedersen`, `air.poseidon`, `air.bitwise`, `air.ec_op` and `air.range_check96`, now for the part of the memory that one call uses. The v0.2.0 argument for sharing was informal. The later O1–O6 are outside this decision. | The same |
| Our model of a call, which was compared only with the official test runner | The same |
| `same_network`, `typed_caller`, `field_addresses`, `operation_types`, `open_types`, `range_bounds`, `curve_points` and `dictionary_refund` ([explained](assumptions.md#original)) | `hc certify NEW --original OLD` |
| `external_storage_gas`: a storage call returns no more gas than it got | `--require storage-safe` |
| `recorded-transfer-words`: only Sierra runs that store each appended element are covered | `--require source-to-sierra-transfer`, `source-to-sierra-split` and `source-to-sierra-surcharge` |
| `Effects.Named`: a system call announces itself with its own selector ([chapter 2](spec/02-trust-base.md)) | The lines `never ... (proved)` of `hc facts` |
| The official front end translates the source correctly. No claim says so, but a reader may conclude it. | `--frontend upstream` |

`honest_placement` has a new text and is needed less often: only for the row `source-to-casm-honest`.
Compare the page with the approved one before you decide:
`git diff v0.1.0 -- docs/assumptions.md docs/spec/02-trust-base.md`.

### The licences

These are facts and not legal advice.

* `hc-check`, `hc-hs` and `hc-opt` contain GNU MP, linked statically: version 6.3.0 from Lean, and 6.2.1 from GHC. Its licence
  is the LGPL 3 or later, or the GPL 2 or later. The LGPL has conditions for programs that contain the library.
* The archive has the licence texts, the versions and the address of the source code. It has **no** source code of GNU MP, no object files
  to link again, and no shared library that a user could replace. A user can build the programs from this repository.
* `hc-oracle` and `o2-run` contain three Rust crates under the Mozilla Public License 2.0, unchanged: `colored`, `indent` and `vector-map`.
  `unescaper` lets us choose between MIT and GPL 3.
* The archive has a copy of the Cairo core library, under the Apache License 2.0.

Questions for a legal review: Is this enough for GNU MP, or do we have to add its source code, object files or a shared library? Are
the notices for the other parts complete? [THIRD_PARTY.md](../THIRD_PARTY.md#included-in-the-download) says what users are told today. If
the answer changes what is in the archive, build and test it again.

The release also gets the source code of both versions of GNU MP, as published by that project.

## Build

1. Choose the commit. Its complete `make check` must have ended with exit code 0. Keep the log, with the
   commit in its first line.
2. [CHANGELOG.md](../CHANGELOG.md) must have the version as its first heading, because the `README.md` of the archive takes its
   title from there. For v0.2.0 this is done. Add what was merged later.
3. Review [the release notes](release-notes.md). The commit and the digest stay open until the archive exists.
4. In a clean checkout of the commit, on a Mac with Apple silicon, run `make dist`. It must end with exit code 0.
5. Write down the three lines that it prints: commit, size and SHA-256.

`make dist` stops if one of these is not true:

* The checkout is clean, and stays at the same commit.
* No file names a directory of the build machine. The only paths left are strings from the official Lean release, which
  `make dist` finds in the libraries of that release and lists in `manifest.json`.
* Every linked package has a known licence and a text.
* The core library has the pinned digest.
* With an empty `HOME`, no toolchain on `PATH` and no access to the home directory of the builder, a person can
  install the archive, follow the guide, certify, optimize and remove everything. The first part of this has no network.

## Before you publish

1. Copy the archive and its `.sha256` file to another Mac that never had the toolchains, if you have one. Follow
   [the download page](guide/download.md) by hand. `make dist` hides the toolchains of the builder, but it still runs on the
   same version of macOS.
2. Linux: `tools/dist_linux.sh` should build and test an archive in containers. **Nobody has run it.** Do not
   publish a Linux archive before it has passed, and before somebody has tried the archive on a real system.
3. [README](../README.md), [Download](guide/download.md), [Install](guide/install.md) and [CI](guide/ci.md) already speak of
   a published download. Their addresses only work after publishing, so do it soon after these pages are on `main`.
4. When the owner has approved the new assumptions, write it in the first lines of [Assumptions](assumptions.md), with the date.
   For v0.2.0 this is done.
5. If step 4 or a review made a new commit, build the archive again from it, because its `README.md` links to the commit.

## Publish

1. Tag the commit from which the archive was built, and push the tag.
2. Create the release from the tag, first as a draft. Attach `hairy-cairo-macos-arm64.tar.gz` and
   `hairy-cairo-macos-arm64.tar.gz.sha256` with exactly these names, because the download page uses them.
   Attach `gmp-6.2.1.tar.xz` and `gmp-6.3.0.tar.xz` too.
3. Put the SHA-256 and the commit into the release notes. Their links are relative to `docs/`, so in the text of the release they
   need full addresses with the tag. This prints the notes with such links. Leave out the lines above the first title, and
   open each link after step 1:
   `sed -E 's#\]\(\.\./#](https://github.com/teddyjfpender/hairy-cairo/blob/v0.2.0/#g; s#\]\(([a-z/-]+\.md)#](https://github.com/teddyjfpender/hairy-cairo/blob/v0.2.0/docs/\1#g' docs/release-notes.md`
4. Publish the draft. Then download both files from the public address, and compare the digest with the one of step 5
   under *Build*.
5. Follow the download page once more, with the real `curl` commands.
6. Put the new commit into `rev` in [the example of a Lean project](guide/examples/lean-project/lakefile.toml) and on
   [its page](guide/lean-project.md). Copy the example to an empty folder and run `lake build` there, because no test downloads
   the pinned commit.

## If something is wrong afterwards

Never replace a file of a published release. Mark the release as broken in its notes, fix the fault, and
publish a new version. If the fault can make a certificate wrong, say so in the first line of the notes and in
[CHANGELOG.md](../CHANGELOG.md).
