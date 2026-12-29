# Download hairy-cairo

*Step 1 of [the path for a contract](README.md), without a build.*

You get the same programs as with [a build from source](install.md). You do not need Rust, Haskell, Lean, or a core library of Cairo.
Use a build from source if you want to change the tools, or if you do not want to trust programs that somebody else has built.

hairy-cairo is experimental. [The README](../../README.md#what-a-certificate-means) says what its proofs cover.

## Platforms

| Platform | State |
| --- | --- |
| macOS on Apple silicon | Built and tested on macOS 27.3. Two of the programs were linked for this version, so they may not start on an older macOS. We have not tried it. |
| Linux | Not tested. No archive has been built. |
| macOS on Intel, Windows | There is no archive. |

## Get it

The archive has about 53 MB. Unpacked, it needs about 175 MB.

<!-- not run: it needs a published release -->
```sh
curl -LO https://github.com/teddyjfpender/hairy-cairo/releases/latest/download/hairy-cairo-macos-arm64.tar.gz
curl -LO https://github.com/teddyjfpender/hairy-cairo/releases/latest/download/hairy-cairo-macos-arm64.tar.gz.sha256
```

Check the digest, unpack the archive and add the programs to your `PATH`:

<!-- not run: tools/check_dist.py tests this command -->
```sh
shasum -a 256 -c hairy-cairo-macos-arm64.tar.gz.sha256
tar xzf hairy-cairo-macos-arm64.tar.gz
export PATH="$PWD/hairy-cairo/bin:$PATH"
```

```text
hairy-cairo-macos-arm64.tar.gz: OK
```

The digest finds a broken download. It does not prove who made the archive, because both files come from the
same place. [The release notes](https://github.com/teddyjfpender/hairy-cairo/releases) have the digest too. The
archive is not signed. So your trust in `hc-check` includes whoever built the archive. A
[build from source](install.md) does not have this [assumption](../assumptions.md#always).

The `export` line lasts until you close the terminal. To keep it, add it to the startup file of your shell, with the
full path in place of `$PWD`. You can move the directory `hairy-cairo`, but keep its files together.

**Unpack with `tar` in the terminal, as above.** The programs are not signed with an Apple developer account. If you
download the archive with a browser and unpack it in the Finder, macOS can refuse to start them.

## Try it

<!-- not run: tools/check_dist.py tests this command -->
```sh
cd hairy-cairo
hc certify docs/guide/examples/library/src/lib.cairo | head -n 2
```

```text
CERTIFIED: Sierra to CASM
  Claims: lowered-to-sierra, sierra-to-casm, typed-family, source-to-sierra
```

The program was compiled and its proof was checked on your machine. This needs no network.

## Follow the guide

When a page says to run commands from the root of the checkout,
use the directory `hairy-cairo`. It has the files that the commands need. The line
`export PATH="$PWD/build/bin:$PATH"` at the start of a page has no effect there, so you can leave it out.

The pages about contracts and Scarb projects also need Python 3 as `python3`, and network access. They download
Scarb 2.22.0 to `~/.cache/hairy-cairo` and compare it with a pinned digest.

## What is in it

| File | Content |
| --- | --- |
| `bin/` | The programs of [the installation page](install.md#what-it-builds) |
| `lib/` | The core library of Cairo 2.22.0, unchanged. `hc-oracle` uses it if `HC_CORELIB` is not set. |
| `manifest.json` | The commit, the versions of the tools and the pinned inputs |
| `SHA256SUMS` | The digest of each file |
| `LICENSE`, `THIRD_PARTY.md`, `LICENSES/` | The licence of hairy-cairo and of each part from other projects |

The pages of the guide are not in it. If a message names a page such as `docs/guide/read-a-report.md`, read it on GitHub. The
`README.md` of the directory has the address for your version.

A few strings in `hc-check` name directories of the machine that built the Lean release, because parts of that
release are linked into the program. `manifest.json` lists them. Nothing else names a directory of a build machine.

## Use a newer version

Remove the old directory first, and then unpack the new archive. If you unpack one over the other, old files can stay.

## Remove it

Delete the directory and the download cache:

<!-- not run: tools/check_dist.py tests this command -->
```sh
cd ..
rm -r hairy-cairo
rm -rf ~/.cache/hairy-cairo
```

Then delete the archive, and the `export` line if you added it to the startup file of your shell. Scarb keeps its own
cache, which other Cairo projects can use too.

## When something fails

| Message | What to do |
| --- | --- |
| `FAILED` from `shasum` | The download is broken. Get both files again. |
| macOS says that it cannot check a program | Delete the directory, and unpack the archive with `tar` in the terminal. |
| `cannot run hc-hs ...`, `cannot run hc-check ...` | The programs were separated. Unpack the archive again and keep `bin/` as it is. |

[Troubleshooting](troubleshooting.md) has the other messages.

Next: [certify your first program](first-program.md).
