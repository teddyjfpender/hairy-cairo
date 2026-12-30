"""Run the supplied SNOS build on a December plan. Verify each singleton before saving locally."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_corpus as corpus  # noqa: E402
import os_evidence as evidence  # noqa: E402

# The documented build revision. Supply the digest of that build separately.
SNOS = "2bcebf8e7c04ba609ac70df1f42910673117b6dc"


class DriverError(ValueError):
    """Only fixed diagnostics, never upstream messages or URLs."""


def require(ok, message):
    if not ok:
        raise DriverError(message)


def select(rows, start=1, count=1, blocks=None):
    if blocks is not None:
        require(start == count == 1, "choose blocks or a range")
        by_height = {row["block"]: row for row in rows}
        require(blocks and len(blocks) == len(set(blocks)), "expected distinct blocks")
        require(all(n in by_height for n in blocks), "block outside plan")
        return [by_height[n] for n in blocks]
    require(1 <= start <= len(rows) and 1 <= count <= len(rows)-start+1, "range outside plan")
    return rows[start-1:start-1+count]


def checked_plan(cache, path):
    """Recompute the plan from the pinned offline corpus before invoking any executable."""
    header = [int(w, 16) for w in json.loads(corpus.BINDING.read_text())["output"][:7]]
    require(header[6] == int(json.loads(corpus.SNAPSHOT.read_text())["os"], 16), "wrong Core OS")
    reverted = set()
    manifest, roots, entries = corpus.inventory(cache, header, reverted=reverted)
    classes = corpus.read_classes(cache, {row[0] for block in entries.values() for row in block})
    manifest.update(corpus.class_inventory(entries, classes))
    require(manifest == json.loads(corpus.PIN.read_text()), "RPC inventory differs")
    saved = json.loads(path.read_bytes())
    require(isinstance(saved, dict), "invalid plan")
    plan = corpus.generation_plan(header[6], entries, roots, reverted, saved.get("mode", "dense"))
    require(corpus.canonical(saved) == corpus.canonical(plan), "plan differs")
    return plan["inputs"], roots, entries, classes


def endpoint(name):
    url = os.environ.pop(name, "")
    parsed = urlsplit(url)
    local = parsed.hostname in ("localhost", "127.0.0.1", "::1")
    require(parsed.hostname and (parsed.scheme == "https" or (local and parsed.scheme == "http"))
            and parsed.username is None and not parsed.query and not parsed.fragment,
            f"set {name} to a credential-free HTTPS or local RPC URL")
    return url


def generate(args, block, pie):
    # Use the pinned CLI's environment option. Suppress its URL logging and inherited chain overrides.
    allowed = ("PATH", "HOME", "TMPDIR", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "SSL_CERT_FILE", "SSL_CERT_DIR")
    env = {key: os.environ[key] for key in allowed if key in os.environ}
    # Respect the caller's RPC network route without forwarding proxy credentials.
    for key in ("https_proxy", "HTTPS_PROXY", "http_proxy", "HTTP_PROXY", "all_proxy", "ALL_PROXY"):
        if os.environ.get(key):
            proxy = urlsplit(os.environ[key])
            require(proxy.scheme in ("http", "https", "socks5", "socks5h") and proxy.hostname
                    and proxy.username is None
                    and proxy.path in ("", "/") and not proxy.query and not proxy.fragment,
                    "use a credential-free proxy")
            env[key] = os.environ[key]
    env.update((key, os.environ[key]) for key in ("NO_PROXY", "no_proxy") if key in os.environ)
    env.update(SNOS_RPC_URL=args.starknet, RUST_LOG="off")
    if getattr(args, "oracle", None):
        require(evidence.digest(args.oracle) == args.oracle_sha256, "unexpected hc-oracle digest")
        env["HC_SNOS_ORACLE"] = str(args.oracle)
    command = [args.generator, "--chain", "mainnet", "--blocks", str(block), "--layout", "all_cairo",
               "--output", pie]
    require(evidence.digest(args.generator) == args.generator_sha256, "unexpected generator digest")
    limit = getattr(args, "generator_timeout", None)
    require(limit is None or limit > 0, "generator timeout must be positive")
    try:
        result = subprocess.run(command, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, timeout=limit)
    except subprocess.TimeoutExpired:
        # subprocess.run has stopped and joined the writer. Never let a partial ZIP reach verify.
        raise DriverError(f"generator timed out at block {block}") from None
    require(result.returncode == 0 and pie.is_file() and not pie.is_symlink() and pie.stat().st_size,
            "generator failed or supplied no archive")
    require(evidence.digest(args.generator) == args.generator_sha256, "generator changed")
    if getattr(args, "oracle", None):
        require(evidence.digest(args.oracle) == args.oracle_sha256, "hc-oracle changed")


def verify(args, row, pie, roots, entries, classes):
    print(f"Verifying block {row['block']}", flush=True)
    observer = corpus.CheckClass(classes, args.dispatch)
    run = argparse.Namespace(action="verify", historical=False, lean=True, runner=args.runner,
                             starknet=args.starknet, eth=[args.eth], finalized=False, pie=pie,
                             require_complete=args.require_complete, observe_class=observer)
    covered = set()

    def check(summary, identity):
        require(summary["blocks"] == [row["block"], row["block"]], "wrong singleton")
        corpus.account(summary, identity, roots, entries, covered)

    data = evidence.run(run, check)
    require(covered == {row["block"]}, "missing execution")
    data["replay"].update(observer.totals(data["replay"]["calls"], data["replay"]["blocks"]))
    require(data["archive"]["sha256"] == evidence.digest(pie), "archive changed")
    return data


def process(args, row, roots, entries, classes, prepared=None):
    """Recheck completed runs. Never overwrite a prior result."""
    block = row["block"]
    target = args.out / str(block)
    if prepared is not None:
        _, future = prepared
        future.result()
        require(not target.exists(), "result appeared during generation")
        require(evidence.digest(args.generator) == args.generator_sha256, "generator changed")
    binding = dict(input=row, requested_snos_source=SNOS, generator_sha256=args.generator_sha256,
                   require_complete=args.require_complete)
    if getattr(args, "oracle", None):
        require(evidence.digest(args.oracle) == args.oracle_sha256, "unexpected hc-oracle digest")
        binding["sierra_110_oracle_sha256"] = args.oracle_sha256
    require(not target.is_symlink(), "unexpected result link")
    if target.exists():
        pie, report = target / "pie.zip", target / "evidence.json"
        require(all(p.is_file() and not p.is_symlink() for p in (pie, report)), "incomplete result")
        saved = json.loads(report.read_text())
        require(corpus.canonical(saved["generation"]) == corpus.canonical(binding)
                and saved["archive"]["sha256"] == evidence.digest(pie),
                "result binding differs")
        data = verify(args, row, pie, roots, entries, classes)
        data["generation"] = binding
        require(corpus.canonical(saved) == corpus.canonical(data), "fresh evidence differs from saved report")
        return data
    with ExitStack() as cleanup:
        if prepared is None:
            tmp = cleanup.enter_context(tempfile.TemporaryDirectory(prefix=".pending-", dir=args.out))
            generate(args, block, Path(tmp) / "pie.zip")
        else:
            tmp = prepared[0].name
        stage = Path(tmp)
        pie = stage / "pie.zip"
        require(pie.is_file() and not pie.is_symlink(), "missing staged archive")
        data = verify(args, row, pie, roots, entries, classes)
        data["generation"] = binding
        with (stage / "evidence.json").open("x", encoding="utf-8") as out:
            json.dump(data, out, indent=2, sort_keys=True)
            out.write("\n")
        require(not target.exists() and not target.is_symlink(), "result appeared during verification")
        stage.rename(target)
        return data


def execute(args, selected, roots, entries, classes):
    """Overlap native generation only. Verify and publish in plan order on the caller thread."""
    require(args.jobs >= 1, "jobs must be positive")
    require(len({row["block"] for row in selected}) == len(selected), "duplicate plan height")
    remaining = iter(selected)
    queue, failures = deque(), []
    # Join all writers before removing their staging directories, even on interruption.
    with ExitStack() as cleanup, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def submit():
            row = next(remaining, None)
            if row is None:
                return
            target = args.out / str(row["block"])
            prepared = None
            if args.jobs > 1 and not target.exists() and not target.is_symlink():
                tmp = tempfile.TemporaryDirectory(prefix=".pending-", dir=args.out)
                cleanup.callback(tmp.cleanup)
                prepared = tmp, pool.submit(generate, args, row["block"], Path(tmp.name) / "pie.zip")
            queue.append((row, prepared))

        for _ in range(min(len(selected), args.jobs)):
            submit()
        while queue:
            row, prepared = queue.popleft()
            block = row["block"]
            print(f"Checking block {block}", flush=True)
            try:
                data = process(args, row, roots, entries, classes, prepared)
            except Exception as error:
                if not args.keep_going:
                    raise
                # Do not print exception contents. They can include upstream RPC addresses.
                print(f"Failed block {block} ({type(error).__name__}).", file=sys.stderr, flush=True)
                failures.append(block)
            else:
                print(json.dumps(dict(block=block, sha256=data["archive"]["sha256"],
                                      calls=data["replay"]["calls"])), flush=True)
            finally:
                if prepared is not None and prepared[1].done():
                    prepared[0].cleanup()
            submit()
    if failures:
        raise DriverError("Unverified blocks: " + ", ".join(map(str, failures)))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("cache", "plan", "out", "generator", "runner"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--generator-sha256", required=True, help="trusted digest of the pinned native build")
    parser.add_argument("--oracle", type=Path, help="trusted hc-oracle for the --sierra-110 generator")
    parser.add_argument("--oracle-sha256", help="trusted digest of that hc-oracle")
    parser.add_argument("--start", type=int, help="first plan row, numbered from 1 (default 1)")
    parser.add_argument("--count", type=int, help="number of consecutive plan rows (default 1)")
    parser.add_argument("--block", type=int, action="append", help="specific height in the checked plan, repeatable")
    parser.add_argument("--require-complete", action="store_true", help="reject sparse builtin outputs")
    parser.add_argument("--jobs", type=int, default=1, help="maximum simultaneous SNOS generators")
    parser.add_argument("--generator-timeout", type=int, metavar="SECONDS",
                        help="stop a hung SNOS process after this many seconds per block")
    parser.add_argument("--keep-going", action="store_true", help="try later rows but exit nonzero on any failure")
    args = parser.parse_args()
    require(args.jobs >= 1, "jobs must be positive")
    require(args.generator_timeout is None or args.generator_timeout > 0, "generator timeout must be positive")
    if args.block and (args.start is not None or args.count is not None):
        parser.error("choose --block or --start/--count")
    require(bool(args.oracle) == bool(args.oracle_sha256), "use --oracle with --oracle-sha256")
    if args.oracle:
        args.oracle = args.oracle.resolve(strict=True)
        require(args.oracle.is_file() and os.access(args.oracle, os.X_OK)
                and evidence.digest(args.oracle) == args.oracle_sha256, "unexpected hc-oracle digest")
    args.generator = args.generator.resolve(strict=True)
    args.runner = args.runner.resolve(strict=True)
    require(all(path.is_file() and os.access(path, os.X_OK) for path in (args.generator, args.runner)),
            "expected executable generator and runner")
    require(evidence.digest(args.generator) == args.generator_sha256, "unexpected generator digest")
    require(evidence.version("cairo-lang") == json.loads(corpus.SNAPSHOT.read_text())["cairo_lang"],
            "unexpected cairo-lang version")
    args.starknet, args.eth = endpoint("SNOS_RPC_URL"), endpoint("HC_ETH_RPC_URL")
    print("Checking cached RPC inventory and plan", flush=True)
    rows, roots, entries, classes = checked_plan(args.cache, args.plan)
    selected = select(rows, 1 if args.start is None else args.start, 1 if args.count is None else args.count, args.block)
    args.dispatch = corpus.os_dispatch.inventory(args.cache, entries, corpus.PHASES)
    args.out.mkdir(mode=0o700, parents=True, exist_ok=True)
    execute(args, selected, roots, entries, classes)


if __name__ == "__main__":
    try:
        main()
    except DriverError as error:
        sys.exit(f"OS generation stopped. {error}")
    except Exception as error:
        # Upstream errors can include RPC URLs.
        sys.exit(f"OS generation or verification failed ({type(error).__name__}). No further results published.")
