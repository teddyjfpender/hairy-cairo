"""Check the prerequisites, build the tools a user needs, and install them in one directory.

`make install` runs this file. `make doctor` runs only the prerequisite checks.
It builds no test suite. It installs no toolchain: when one is missing it prints
the command that installs it, and stops before building anything.

This file must still start on an old Python, to say that the version is too old.
Keep the syntax to Python 3.6 and import the other tools inside functions.
"""

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
MIN_PYTHON = (3, 12)
TESTED_CABAL = "3.16.1.0"
TESTED_PLATFORMS = {("Darwin", "arm64")}
NEEDED_GIB = 10
COMMAND_LINE_TOOLS = Path("/Library/Developer/CommandLineTools")
# The driver reads these before it looks at the programs next to itself.
OVERRIDES = ("HC_HS", "HC_CHECK", "HC_ORACLE", "HC_OPT", "HC_CORELIB")
EXAMPLE = "conformance/corpus/loop_sum/program.cairo"


class InstallError(Exception):
    """A failure that the user can act on. The text says what to do."""


def pinned(path, pattern):
    """Read a version from the file that pins it, so that this script cannot disagree."""
    found = re.search(pattern, (REPO / path).read_text(encoding="utf-8"), re.MULTILINE)
    if not found:
        raise InstallError("cannot find a pinned version in {}".format(path))
    return found.group(1)


def query(*args, **options):
    """Standard output of a short command, or None when it is absent or fails."""
    env = dict(os.environ, RUSTUP_AUTO_INSTALL="0")
    try:
        done = subprocess.run([str(arg) for arg in args], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              universal_newlines=True, timeout=60, env=env, cwd=str(options.get("cwd", REPO)))
    except (OSError, subprocess.TimeoutExpired):
        return None
    return done.stdout.strip() if done.returncode == 0 else None


class Check(object):
    """One line of the report. A problem stops the install, a warning does not."""

    def __init__(self, name, wanted, found, ok, fix="", warning=False):
        self.name, self.wanted, self.found = name, wanted, found
        self.ok, self.fix, self.warning = ok, fix, warning

    def lines(self):
        state = "ok" if self.ok else "warning" if self.warning else "PROBLEM"
        yield "  {:<8} {:<11} found {}{}".format(
            state, self.name, self.found or "nothing", "" if self.ok else ", need " + self.wanted)
        if not self.ok:
            for line in self.fix.splitlines():
                yield "             " + line


def check_platform():
    system, machine = platform.system(), platform.machine()
    found = "{} {}".format(system, machine)
    if system not in ("Darwin", "Linux"):
        return Check("platform", "macOS or Linux", found, False, "Other systems are not supported.")
    return Check("platform", "a tested platform (macOS on Apple silicon)", found,
                 (system, machine) in TESTED_PLATFORMS,
                 "Nobody has tested this platform. The build may still work.", warning=True)


def check_python():
    wanted = ".".join(map(str, MIN_PYTHON))
    return Check("python3", wanted + " or newer", platform.python_version(), sys.version_info >= MIN_PYTHON,
                 "Install a newer Python and put it first on PATH: https://www.python.org/downloads/\n"
                 "macOS with Homebrew: brew install python")


def check_linker():
    if platform.system() == "Darwin":
        found = (COMMAND_LINE_TOOLS / "usr/bin/ld").is_file()
        return Check("C linker", "the Apple Command Line Tools",
                     "Command Line Tools" if found else None, found,
                     "GHC 9.6.6 cannot link with Xcode alone. Run: xcode-select --install")
    found = shutil.which("cc")
    return Check("C linker", "a C compiler named cc", found, bool(found),
                 "Install a C toolchain and the GMP headers.\n"
                 "Debian or Ubuntu: sudo apt install build-essential libgmp-dev")


def check_rust():
    wanted = pinned("rs/rust-toolchain.toml", r'^channel = "([^"]+)"')
    install = "rustup toolchain install {} --profile minimal --component clippy,rustfmt".format(wanted)
    if not shutil.which("cargo"):
        return Check("Rust", wanted, None, False, "Install rustup from https://rustup.rs, then run: " + install)
    installed = query("rustup", "toolchain", "list")
    if installed is not None and not re.search("^" + re.escape(wanted) + r"(-|\s|$)", installed, re.MULTILINE):
        return Check("Rust", wanted, "rustup without " + wanted, False, "Run: " + install)
    # Cargo starts the rustc on PATH. Ask both, because a second Rust installation can hide rustup.
    for tool in ("cargo", "rustc"):
        text = query(tool, "--version", cwd=REPO / "rs") or ""
        version = text.split()[1] if len(text.split()) > 1 else None
        if version != wanted:
            return Check("Rust", wanted, "{} {} at {}".format(tool, version or "(does not run)", shutil.which(tool)),
                         False, "Put the rustup directory (usually ~/.cargo/bin) first on PATH, then run: " + install)
    return Check("Rust", wanted, wanted, True)


def check_ghc():
    wanted = pinned("hs/cabal.project", r"^with-compiler: ghc-(\S+)")
    found = query("ghc-" + wanted, "--numeric-version")
    return Check("GHC", "a program named ghc-{} on PATH".format(wanted), found, found == wanted,
                 "Install ghcup from https://www.haskell.org/ghcup/, then run: ghcup install ghc {}\n"
                 "Then add ~/.ghcup/bin to PATH.".format(wanted))


def check_cabal():
    found = query("cabal", "--numeric-version")
    return Check("cabal", TESTED_CABAL + (", the only version tested" if found else ""), found, found == TESTED_CABAL,
                 "Run: ghcup install cabal {0} --set".format(TESTED_CABAL)
                 + ("" if found else "\nGet ghcup from https://www.haskell.org/ghcup/"), warning=bool(found))


def check_lean():
    pin = pinned("checker/lean-toolchain", r"^(\S+)")
    wanted = pin.rpartition(":v")[2]
    install = "elan toolchain install " + pin
    if not (shutil.which("lake") and shutil.which("lean")):
        return Check("Lean", wanted, None, False,
                     "Install elan from https://github.com/leanprover/elan, then run: " + install)
    # Ask elan first: running lean here would download a missing toolchain without notice.
    installed = query("elan", "toolchain", "list")
    if installed is not None and pin not in [line.split()[0] for line in installed.splitlines() if line.strip()]:
        return Check("Lean", wanted, "elan without " + wanted, False, "Run: " + install)
    found = re.search(r"version ([^,\s]+)", query("lean", "--version", cwd=REPO / "checker") or "")
    version = found.group(1) if found else None
    return Check("Lean", wanted, version, version == wanted,
                 "Put the elan directory (usually ~/.elan/bin) first on PATH, then run: " + install)


def check_disk():
    free = shutil.disk_usage(str(REPO)).free / float(1 << 30)
    return Check("disk", "about {} GiB for a first build".format(NEEDED_GIB), "{:.0f} GiB free".format(free),
                 free >= NEEDED_GIB, "Free some space on the disk that holds this checkout.", warning=True)


CHECKS = (check_platform, check_python, check_linker, check_rust, check_ghc, check_cabal, check_lean, check_disk)


def doctor():
    """Report every prerequisite at once. True when nothing stops the install."""
    print("Checking what the build needs")
    results = [check() for check in CHECKS]
    for result in results:
        for line in result.lines():
            print(line)
    problems = [result.name for result in results if not result.ok and not result.warning]
    sys.stdout.flush()
    if problems:
        print("\nerror: {} to fix: {}. Nothing was built.\n"
              "Fix the lines marked PROBLEM, then run the same command again.".format(
                  "1 problem" if len(problems) == 1 else "{} problems".format(len(problems)),
                  ", ".join(problems)), file=sys.stderr)
    return not problems


def run(title, args, cwd=REPO, env=None, hint=""):
    print("\n==> " + title, flush=True)
    command = [str(arg) for arg in args]
    try:
        code = subprocess.run(command, cwd=str(cwd), env=dict(os.environ, **(env or {}))).returncode
    except OSError as error:
        raise InstallError("{}: {}".format(title, error))
    if code:
        raise InstallError("this step failed with exit code {}: {}\n  command: {}\n  directory: {}{}".format(
            code, title, " ".join(command), cwd, "\n  " + hint if hint else ""))


def commit():
    """The commit of this checkout for the reports, with a note if the files differ from it."""
    def git(*args):
        done = subprocess.run(["git"] + list(args), cwd=str(REPO), stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, universal_newlines=True)
        return done.stdout.strip() if done.returncode == 0 else None

    try:
        head, changes = git("rev-parse", "HEAD"), git("status", "--porcelain", "--untracked-files=no")
    except OSError:
        return "unknown"
    return "{}{}".format(head, " with local changes" if changes else "") if head else "unknown"


def haskell_env():
    # The runtime of GHC 9.6.6 names the Command Line Tools SDK, which the Xcode linker cannot read.
    return {"DEVELOPER_DIR": str(COMMAND_LINE_TOOLS)} if platform.system() == "Darwin" else {}


def build_haskell(names, jobs, offline):
    hs, env = REPO / "hs", haskell_env()
    targets = ["exe:" + name for name in sorted(names)]
    plan = ["cabal", "build", "--dry-run", "-v0"] + targets
    if not offline and subprocess.run(plan, cwd=str(hs), env=dict(os.environ, **env),
                                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        run("Download the Haskell package index", ["cabal", "update"], hs, env,
            "This step needs network access to hackage.haskell.org.")
    flags = (["-j{}".format(jobs)] if jobs else []) + (["--offline"] if offline else [])
    run("Build the Haskell compiler and optimizers", ["cabal", "build"] + flags + targets, hs, env,
        "The first build downloads packages from hackage.haskell.org.")
    paths = {}
    for name in names:
        listed = subprocess.run(["cabal", "list-bin", "-v0", "--offline", "exe:" + name], cwd=str(hs),
                                env=dict(os.environ, **env), stdout=subprocess.PIPE, universal_newlines=True)
        paths[name] = Path(listed.stdout.strip())
        if listed.returncode or not paths[name].is_file():
            raise InstallError("cabal built {0} but cannot say where it is".format(name))
    return paths


def build(jobs, offline, cargo_dirs=(REPO / "rs/target", REPO / "build/runners"), rust_env=None):
    """Build each program and return its path. The set of tools is the one that the preview package ships."""
    sys.path.insert(0, str(REPO / "tools"))
    from package_preview import BINARIES

    run("Get and verify the Cairo 2.22.0 core library",
        [sys.executable, "-I", REPO / "tools/fetch_corelib.py"] + (["--verify-only"] if offline else []),
        hint="The first run needs network access to github.com.")
    main_dir, runner_dir = cargo_dirs
    cargo_env = dict(rust_env or {}, **({"CARGO_BUILD_JOBS": str(jobs)} if jobs else {}))
    cargo = ["cargo", "build", "--locked", "--release"] + (["--offline"] if offline else [])
    network = "The first build downloads crates from crates.io."
    cargo_env["HC_COMMIT"] = commit()
    run("Build the compiler driver and the reference compiler",
        cargo + ["-p", "hc-cli", "--bin", "hc", "-p", "hc-oracle", "--bin", "hc-oracle"],
        REPO / "rs", dict(cargo_env, CARGO_TARGET_DIR=str(main_dir)), network)
    # Start cargo in rs/, where rust-toolchain.toml selects the pinned compiler.
    run("Build the program runner", cargo + ["--manifest-path", "../bench/o2/runner/Cargo.toml"],
        REPO / "rs", dict(cargo_env, CARGO_TARGET_DIR=str(runner_dir)), network)
    paths = build_haskell(BINARIES - {"hc", "hc-check"}, jobs, offline)
    run("Build the Lean checker", ["lake", "build", "hc-check"], REPO / "checker",
        {"LEAN_NUM_THREADS": str(jobs)} if jobs else {})
    paths.update({"hc": main_dir / "release/hc", "hc-oracle": main_dir / "release/hc-oracle",
                  "o2-run": runner_dir / "release/o2-run",
                  "hc-check": REPO / "checker/.lake/build/bin/hc-check"})
    return paths


def install(paths, directory):
    """Replace each program by a rename, so that a copy in use is never overwritten in place."""
    try:
        directory.mkdir(parents=True, exist_ok=True)
        for name, source in sorted(paths.items()):
            handle, staged = tempfile.mkstemp(prefix="." + name, dir=str(directory))
            os.close(handle)
            try:
                shutil.copyfile(str(source), staged)
                os.chmod(staged, 0o755)
                os.replace(staged, str(directory / name))
            finally:
                if os.path.exists(staged):
                    os.unlink(staged)
    except OSError as error:
        raise InstallError("cannot install into {}: {}\n  Choose a directory that you can write to: "
                           "make install PREFIX=/some/directory".format(directory, error))


def try_out(directory):
    """Compile, prove and run one program with the installed copies only."""
    env = {name: value for name, value in os.environ.items() if name not in OVERRIDES}
    with tempfile.TemporaryDirectory(prefix="hc-install-") as work:
        steps = (
            ("hc", "compile-cairo", REPO / EXAMPLE, "--no-gas", "--require-complete", "-o", "main.sierra.json",
             "--casm", "main.casm.json", "--cert-v1", "proof.json", "--receipt", "receipt.json"),
            ("hc-check", "sierra-casm-complete", "main.sierra.json", "main.casm.json", "proof.json", "--no-gas"),
            ("hc-oracle", "version"),
            ("o2-run", "run", "main.sierra.json"),
        )
        for step in steps:
            command = [str(directory / step[0])] + [str(arg) for arg in step[1:]]
            done = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  universal_newlines=True)
            if done.returncode:
                raise InstallError("the installed {} does not work (exit code {})\n  command: {}\n{}".format(
                    step[0], done.returncode, " ".join(command), done.stdout[-2000:]))


def main():
    parser = argparse.ArgumentParser(description="Check prerequisites, then build and install the hairy-cairo tools.")
    parser.add_argument("--check-only", action="store_true", help="report the prerequisites and build nothing")
    parser.add_argument("--prefix", type=Path, default=REPO / "build",
                        help="install into PREFIX/bin (default: build/bin in this checkout)")
    parser.add_argument("--jobs", type=int, help="limit the parallel jobs of every build step")
    parser.add_argument("--offline", action="store_true", help="use only what is already downloaded")
    args = parser.parse_args()
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be at least 1")
    try:
        if not doctor():
            return 1
        if args.check_only:
            print("\nEverything needed is present. Run: make install")
            return 0
        directory = Path(os.path.abspath(os.path.expanduser(str(args.prefix)))) / "bin"
        paths = build(args.jobs, args.offline)
        install(paths, directory)
        print("\n==> Try the installed tools on one program", flush=True)
        try_out(directory)
    except InstallError as error:
        print("\nerror: {}".format(error), file=sys.stderr)
        return 1
    print("\nInstalled in {}: {}".format(directory, " ".join(sorted(paths))))
    print("One test program was compiled, checked by the Lean checker and run.")
    print('Add the tools to your PATH:\n  export PATH="{}:$PATH"'.format(directory))
    active = [name for name in OVERRIDES if os.environ.get(name)]
    if active:
        print("warning: {} set in your shell. These override the installed tools. Unset them.".format(
            ", ".join(active) + (" is" if len(active) == 1 else " are")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
