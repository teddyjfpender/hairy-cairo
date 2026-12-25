# Release checklist

What has to happen before a download is published. `make dist` does the building and testing. It publishes
nothing. **Publishing, the tag and the decisions below are the work of a person.**

## Decisions first

| Question | Why it is open |
| --- | --- |
| Has the owner approved [the assumptions](assumptions.md)? | The page is still marked as a draft, and it says what a certificate depends on. The row `checker` now also names the trust in whoever built a download. |
| May we distribute the programs with GNU MP linked into them? | Its licence, the LGPL, has conditions for this. [THIRD_PARTY.md](../THIRD_PARTY.md#included-in-the-download) says what the archive contains for them: the texts, the versions and where the source code is. Whether this is enough needs legal review. The same review should cover the other licences and the copy of the Cairo core library, which is under the Apache License 2.0. |
| Which version? | All packages say `0.0.0`, and `hc --version` prints it. The text is also in `producer` fields of compiled files, so a new number changes recorded digests in tests. The first release can keep `0.0.0` in the programs and use the tag alone, or change both. |
| Sign the programs? | They have no signature of an Apple developer account and are not notarized. Then macOS can block a copy that the Finder has unpacked. Signing needs an account and its keys. |
| Sign the archive? | The digest next to a download does not show who made it. A signature or a build attestation would. |

## Build

1. Choose the commit. Its complete `make check` must have ended with exit code 0. Keep the log, with the
   commit in its first line.
2. Move the entries of [CHANGELOG.md](../CHANGELOG.md) from *Unreleased* to the version.
3. Finish [the release notes](release-notes.md).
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
3. Update the pages that say there is no download: [README](../README.md), [Download](guide/download.md),
   [Install](guide/install.md) and [CI](guide/ci.md). In `tools/test_docs.py`, the reason `it needs a published release` can stay,
   because the addresses only work after publishing.
4. If step 3 made a new commit, build the archive again from it, because its `README.md` links to the commit.

## Publish

1. Tag the commit from which the archive was built, and push the tag.
2. Create the release from the tag, first as a draft. Attach `hairy-cairo-macos-arm64.tar.gz` and
   `hairy-cairo-macos-arm64.tar.gz.sha256` with exactly these names, because the download page uses them.
3. Put the SHA-256 and the commit into the release notes.
4. Publish the draft. Then download both files from the public address, and compare the digest with the one of step 5
   under *Build*.
5. Follow the download page once more, with the real `curl` commands.

## If something is wrong afterwards

Never replace a file of a published release. Mark the release as broken in its notes, fix the fault, and
publish a new version. If the fault can make a certificate wrong, say so in the first line of the notes and in
[CHANGELOG.md](../CHANGELOG.md).
