"""Exercise hc build with the two pinned offline Scarb metadata providers.

Only the reference phase runs Scarb build. Native generation and replay use a
shim that permits version and offline metadata requests alone. That phase has
neither an oracle executable nor any pre-existing reference Sierra in its tree.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_native import canonical  # noqa: E402
from fetch_corelib import RELEASES  # noqa: E402
from fetch_scarb import executable  # noqa: E402


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def invoke(cmd, directory, env, expected=0, reason=""):
    p = subprocess.run(cmd, cwd=directory, env=env, capture_output=True, timeout=120)
    output = (p.stderr + p.stdout).decode(errors="replace")
    require(p.returncode == expected and reason in output,
            f"{cmd[0]} {cmd[1]} expected {expected} {reason!r}, got {p.returncode}: {output[:900]}")
    return p.stdout


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def fixture(workspace):
    write(workspace / "Scarb.toml", """[workspace]
members = ["math", "client"]
[workspace.package]
version = "0.1.0"
edition = "2024_07"
[workspace.dependencies]
math = { path = "math" }
[profile.dev.cairo]
sierra-replace-ids = true
[profile.release.cairo]
sierra-replace-ids = true
""")
    for name in ["math", "client"]:
        extra = """
[dependencies]
math.workspace = true
[features]
default = []
choice = []
""" if name == "client" else ""
        write(workspace / name / "Scarb.toml",
              f'[package]\nname = "{name}"\nversion.workspace = true\nedition.workspace = true\n[lib]\n{extra}')
    write(workspace / "math/src/lib.cairo", "mod inner;\npub use inner::plus;\n")
    write(workspace / "math/src/inner.cairo", "pub fn plus(x: felt252) -> felt252 { x + 9 }\n")
    write(workspace / "client/src/lib.cairo", """use math::plus as shifted;

#[cfg(feature: 'choice')]
pub fn main() -> felt252 { shifted(3) }

#[cfg(not(feature: 'choice'))]
pub fn main() -> felt252 { shifted(7) }
""")


def restrict(scarb, path):
    write(path, """#!/bin/sh
set -eu
case "$1" in
  --version) ;;
  --offline) case " $* " in *" metadata "*) ;; *) exit 93 ;; esac ;;
  *) exit 93 ;;
esac
exec """ + shlex.quote(str(scarb)) + ' "$@"\n')
    path.chmod(0o700)


def manifest_files(out):
    data = json.loads((out / "manifest.json").read_bytes())
    require(data["format"] == "hc-project/v1" and data["frontend"] == "native", "wrong project policy")
    require(data["sha256"] == {p.name: sha256_file(p) for p in out.iterdir() if p.name != "manifest.json"},
            f"unbound project artifact in {out}")
    return data


CLIENT = "client.lib.client"
MATH = "math.lib.math"


class Build:
    def __init__(self, args, target, oracle, directory):
        self.target, self.oracle, self.root = target, oracle, directory
        self.args = args
        self.scarb = executable(target)
        self.workspace = directory / "workspace"
        fixture(self.workspace)
        gate = directory / "scarb-metadata-only"
        restrict(self.scarb, gate)
        self.env = dict(os.environ, HC_HS=str(args.hs), HC_CHECK=str(args.checker),
                        HC_SCARB=str(gate), HC_ORACLE=str(directory / "no-oracle"),
                        HC_SCARB_METADATA=str(directory / "stale-metadata"),
                        SCARB_TARGET_DIR=str(directory / "native-target"))
        self.env.pop("HC_CORELIB", None)
        self.stock = dict(os.environ, HC_CORELIB=str(RELEASES[target].target / "corelib/src"),
                          SCARB_TARGET_DIR=str(directory / "reference"))
        self.stock.pop("HC_SCARB_METADATA", None)
        self.refusals = 0
        self.comparisons = []

    def build(self, name, *flags, code=0, reason="", verify=False):
        out = self.root / name
        cmd = [self.args.rust, "build", "--target-cairo", self.target, "-o", out, *flags]
        before = {p.name: p.read_bytes() for p in out.glob("*")}
        if verify:
            cmd.append("--verify")
        invoke(cmd, self.workspace, self.env, code, reason)
        if verify or code:
            require({p.name: p.read_bytes() for p in out.glob("*")} == before, f"modified {out}")
        if code:
            require(before or not out.exists(), f"published failed build {out}")
            self.refusals += 1
        return out

    def compare(self, out, profile, feature, value, gas):
        sierra = out / (CLIENT + ".sierra.json")
        flags = [] if gas else ["--no-gas"]
        # Even a correct source result must be lowered independently on identical Sierra.
        stock = self.root / "oracle.casm.json"
        invoke([self.oracle, "casm", sierra, "-o", stock, *flags], self.workspace, self.stock)
        a, b = [json.loads(p.read_bytes()) for p in (out / (CLIENT + ".casm.json"), stock)]
        del a["producer"], b["producer"]
        require(a == b, "independent same-Sierra lowering differs")
        # Both native and Scarb target the selected profile. The reference target
        # directory is private and the native driver never receives its path.
        cmd = [self.scarb, "--offline", "--profile", profile, "build", "-p", "client"]
        if feature:
            cmd += ["--features", "choice"]
        invoke(cmd, self.workspace, self.stock)
        reference = self.root / "reference" / profile / "client.sierra.json"
        raw = json.loads(reference.read_bytes())
        raw.pop("debug_info", None)  # Scarb wrapper section, absent from the versioned program.
        reference = self.root / "reference.program.json"
        reference.write_text(json.dumps(raw))
        local = json.loads(sierra.read_bytes())
        require(canonical(raw, True, keep_names=True) == canonical(local, True, keep_names=True),
                f"{out.name} differs from Scarb Sierra")
        results = []
        for source in (reference, sierra):
            data = invoke([self.oracle, "run", source, "--entry", "client::main", *flags],
                          self.workspace, self.stock)
            results.append(json.loads(data))
        require(results[0] == results[1] and results[0]["status"] == "success"
                and list(map(int, results[0]["values"])) == [value], f"different VM results: {results}")
        self.comparisons.append({"profile": profile, "feature": feature, "metered": gas,
                                 "return": value, "sierra_sha256": sha256_file(sierra),
                                 "stock_sierra_sha256": sha256_file(reference),
                                 "normalized": True, "same_input_casm": True})

    def direct(self, project, prices, *features):
        """Require a strict direct build on identical selection and price inputs."""
        directory = self.root / "direct"
        directory.mkdir()
        metadata = directory / "scarb.json"
        result = invoke([self.scarb, "--offline", "metadata", "--format-version", "1", *features],
                        self.workspace, self.env)
        metadata.write_bytes(result)
        env = dict(self.env, HC_SCARB_METADATA=str(metadata))
        for key in (CLIENT, MATH):
            pkg = key.split(".")[0]
            output = directory / (key + ".sierra.json")
            cmd = [self.args.rust, "compile-cairo", f"{pkg}/Scarb.toml", "--target-cairo", self.target,
                   "--frontend", "native", "-o", output, "--require-complete", "--require-lir",
                   "--costs", prices / (key + ".costs.json")]
            fields = {"--casm": "casm", "--cert-v1": "cert", "--receipt": "receipt", "--gas-meta": "gas",
                      "--lir": "lir", "--lir-cert": "lir-cert", "--lir-receipt": "lir-receipt"}
            for flag, suffix in fields.items():
                cmd.extend([flag, directory / f"{key}.{suffix}.json"])
            invoke(cmd, self.workspace, env)
            for suffix in ["sierra", *fields.values()]:
                artifact = f"{key}.{suffix}.json"
                require((directory / artifact).read_bytes() == (project / artifact).read_bytes(),
                        f"direct and project {artifact} differ")

    def strict(self, draft, *flags):
        prices = self.root / "prices"
        prices.mkdir()
        for key in (CLIENT, MATH):
            invoke([self.oracle, "gas-costs", draft / (key + ".sierra.json"),
                    "-o", prices / (key + ".costs.json")], self.workspace, self.stock)
        evidence = ["--require-complete", "--require-lir", "--costs", prices]
        out = self.build("strict", *flags, *evidence)
        data = manifest_files(out)
        require(data["require_complete"] and data["require_lir"], "incomplete policy")
        for key in (CLIENT, MATH):
            name = key + ".sierra.json"
            require((out / name).read_bytes() == (draft / name).read_bytes(), "unstable Sierra")
            for suffix in [".receipt.json", ".lir-receipt.json"]:
                receipt = json.loads((out / (key + suffix)).read_bytes())
                require(receipt["sierra_sha256"] == sha256_file(out / name), "substituted Sierra")
        self.build("strict", *flags, *evidence, verify=True)
        self.direct(out, prices, *flags)
        self.build("strict", *flags, *evidence, "--reject-external", verify=True,
                   code=1, reason="manifest.json")
        # A substituted receipt with a freshly updated manifest must still fail replay.
        receipt = out / (CLIENT + ".receipt.json")
        receipt.write_bytes((out / (MATH + ".receipt.json")).read_bytes())
        data["sha256"][receipt.name] = sha256_file(receipt)
        (out / "manifest.json").write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n")
        self.build("strict", *flags, *evidence, verify=True, code=1, reason=receipt.name)
        (prices / (MATH + ".costs.json")).write_bytes((prices / (CLIENT + ".costs.json")).read_bytes())
        self.build("price-error", *flags, *evidence, code=1, reason="cost")

    def cached(self):
        """Create a private file registry and Git checkout. No remote is contacted."""
        cache = self.root / "cache"
        depot = self.root / "packages"
        packages = [depot / name for name in ["gitmath", "regmath"]]
        git, registry = packages
        index = depot / "registry"
        index.mkdir(parents=True)
        local = dict(self.stock, SCARB_CACHE=str(cache), GIT_CONFIG_NOSYSTEM="1",
                     GIT_CONFIG_GLOBAL=os.devnull, GIT_ALLOW_PROTOCOL="file",
                     GIT_AUTHOR_DATE="2025-01-01T00:00:00Z", GIT_COMMITTER_DATE="2025-01-01T00:00:00Z")
        for package, amount in zip(packages, [5, 11], strict=True):
            write(package / "Scarb.toml",
                  f'[package]\nname = "{package.name}"\nversion = "0.1.0"\nedition = "2024_07"\n[lib]\n')
            write(package / "src/lib.cairo", f"pub fn shift(x: felt252) -> felt252 {{ x + {amount} }}\n")
        invoke(["git", "init", "-q"], git, local)
        invoke(["git", "add", "Scarb.toml", "src/lib.cairo"], git, local)
        invoke(["git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "-qm", "Prepare local dependency"], git, local)
        revision = invoke(["git", "rev-parse", "HEAD"], git, local).decode().strip()
        # The destination is always a new private file: URL.
        invoke([self.scarb, "publish", "--no-verify", "--allow-dirty", "--index", index.as_uri()],
               registry, local)
        self.workspace = self.root / "external"
        write(self.workspace / "Scarb.toml", f"""[package]
name = "client"
version = "0.1.0"
edition = "2024_07"
[lib]
[profile.dev.cairo]
sierra-replace-ids = true
[dependencies]
gitmath = {{ git = "{git.as_uri()}", rev = "{revision}" }}
regmath = {{ version = "0.1.0", registry = "{index.as_uri()}" }}
""")
        write(self.workspace / "src/lib.cairo",
              "use gitmath::shift as first;\nuse regmath::shift as second;\n"
              "pub fn main() -> felt252 { second(first(3)) }\n")
        invoke([self.scarb, "fetch"], self.workspace, local)
        self.env["SCARB_CACHE"] = str(cache)
        self.stock["SCARB_CACHE"] = str(cache)
        self.env["GIT_ALLOW_PROTOCOL"] = ""
        # A file registry is itself an offline archive store. Scarb
        # reopens it even with a warm unpacked source cache. Refuse a
        # missing archive, then test replay without either source tree.
        git.rename(self.root / "withheld-git")
        registry.rename(self.root / "withheld-registry-source")
        archive = index / "regmath-0.1.0.tar.zst"
        withheld = self.root / "withheld-archive"
        archive.rename(withheld)
        self.build("no-archive", "--locked", code=1, reason="regmath-0.1.0.tar.zst")
        withheld.rename(archive)
        sources = list((cache / "registry/src").glob("*/regmath-0.1.0/src/lib.cairo"))
        require(len(sources) == 1, "fetch did not populate private registry sources")
        out = self.build("cached", "--locked")
        graph = manifest_files(out)["units"][CLIENT]["graph"]["components"]
        require(graph["gitmath@0.1.0"]["origin"] == "git", "missing cached Git dependency")
        require(graph["regmath@0.1.0"]["origin"] == "registry", "missing cached registry dependency")
        self.build("cached", "--locked", verify=True)
        self.compare(out, "dev", False, 19, True)
        self.env["SCARB_CACHE"] = str(self.root / "missing-cache")
        self.build("not-cached", "--locked", code=1, reason="Scarb metadata failed")

    def exercise(self):
        both = ["--features", "choice"]
        lock = self.workspace / "Scarb.lock"
        self.build("no-lock", "--locked", code=1, reason="existing regular Scarb.lock")
        require(not lock.exists(), "missing lock was created in locked mode")
        out = self.build("initial", *both)
        data = manifest_files(out)
        require(set(data["units"]) == {CLIENT, MATH}, "wrong workspace selection")
        require(data["target"] == self.target and data["profile"] == "dev", "wrong build profile")
        require(not list((self.root / "native-target").rglob("*.sierra.json")), "used Scarb Sierra")
        self.build("initial", *both, verify=True)
        lock_bytes = lock.read_bytes()
        self.build("initial", *both, "--locked", verify=True)
        require(lock.read_bytes() == lock_bytes, "locked replay changed lock")
        stale = lock_bytes.replace(b'0.1.0', b'0.1.3')
        require(stale != lock_bytes, "stale fixture did not change lockfile")
        lock.write_bytes(stale)
        self.build("bad-lock", *both, "--locked", code=1, reason="up-to-date Scarb.lock")
        require(lock.read_bytes() == stale, "locked build rewrote stale lock")
        lock.write_bytes(lock_bytes)
        self.build("initial", *both, code=1, reason="exists")
        self.build("initial", verify=True, code=1, reason="different")
        self.build("other", "--package", "missing", code=1, reason="missing requested package")
        self.build("other", "--target-name", "absent", code=1, reason="no matching")
        other = executable(LEGACY_VERSION if self.target == UPSTREAM_VERSION else UPSTREAM_VERSION)
        self.build("other", "--scarb", other, code=1, reason="expected Scarb")
        self.strict(out, *both)
        one = self.build("single", "-p", "client", "--target-kind", "lib", *both)
        require(set(manifest_files(one)["units"]) == {CLIENT}, "wrong package selection")
        require((one / (CLIENT + ".sierra.json")).read_bytes() == (out / (CLIENT + ".sierra.json")).read_bytes(),
                "selecting one workspace member changed its Sierra")
        release = self.build("release", "--manifest-path", "client/Scarb.toml", "--profile", "release",
                             "--no-default-features")
        self.compare(out, "dev", True, 12, True)
        self.compare(release, "release", False, 16, True)
        # A change that affects no instruction must still invalidate the source graph.
        dependency = self.workspace / "math/src/inner.cairo"
        write(dependency, dependency.read_text() + "// edited\n")
        self.build("single", "-p", "client", *both, verify=True, code=1, reason="manifest.json")
        write(dependency, dependency.read_text().replace("+ 9", "+ 11"))
        self.build("single", "-p", "client", *both, verify=True, code=1, reason="different")
        changed = self.build("rebuilt", "-p", "client", *both)
        self.compare(changed, "dev", True, 14, True)
        # A path dependency alias in the manifest is rejected by both pinned Scarbs.
        # The valid examples above use a Cairo import alias instead.
        manifest = self.workspace / "client/Scarb.toml"
        write(manifest, manifest.read_text().replace("math.workspace = true",
              'other = { path = "../math", package = "math" }'))
        self.build("invalid", code=1, reason="unknown field `package`")
        self.cached()
        return {"target": self.target, "rejections": self.refusals, "runs": self.comparisons,
                "initial_manifest_sha256": sha256_file(out / "manifest.json")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["oracle", "legacy", "rust", "hs", "checker"]:
        parser.add_argument(key, type=lambda p: Path(p).resolve())
    parser.add_argument("--target-cairo", choices=[LEGACY_VERSION, UPSTREAM_VERSION])
    parser.add_argument("--report", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    results = []
    with tempfile.TemporaryDirectory(prefix="hc-project-build-") as temp:
        for target, oracle in ((UPSTREAM_VERSION, args.oracle), (LEGACY_VERSION, args.legacy)):
            if args.target_cairo and target != args.target_cairo:
                continue
            directory = (args.work or Path(temp)).resolve() / target
            directory.mkdir(parents=True)
            result = Build(args, target, oracle, directory).exercise()
            results.append(result)
            print(f"{target} project build and replay passed, {result['rejections']} refusals", flush=True)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps({"format": "hc-project-tests/v1", "profiles": results}, indent=2) + "\n")


if __name__ == "__main__":
    main()
