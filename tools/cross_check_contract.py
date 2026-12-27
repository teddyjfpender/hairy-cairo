"""Compare a compiled contract with its Cairo source, and cross-check our reading of the source with the official compiler.

`hc-check contract-source` reads the source with a reader of our own. This tool also compiles exactly the given files with the official
compiler of the pinned version, and gives the checker that class too (`--official`). Then an entry point is accepted only if both classes do
what our reader understood. So a source that our reader misunderstands is refused, unless the official compiler misunderstands it in the
same way. If the files are not enough to compile them, there is no cross-check, and the answer says so (`cross_check`). The exit code is still 0
if the class agrees with our reading. **For a source from somebody else use `--require-cross-check`**, which makes this an error.

`cross_check.build` in the answer says how the official class was made: the contract, the packages, the edition, the `cfg` and the corelib. One
edition is used for all packages. Without `--edition` it is the oldest one, as for a package that names none.

    cross_check_contract.py --hs HC_HS SOURCE CLASS --contract NAME [--at MODULE] [--module MODULE FILE].. [--edition EDITION]
"""
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION  # noqa: E402
from check_contract_class import compile_class  # noqa: E402
from check_contract_source import OLDEST, Source, built, laid_out, same_files, steps, tools, verdict  # noqa: E402
from fetch_corelib import CURRENT, verify_tree  # noqa: E402

OPTIONS = [("source", dict(type=Path, help="the file with the contract")),
           ("artifact", dict(type=Path, metavar="class", help="the class to check: *.contract_class.json")),
           ("--contract", dict(required=True, help="the name of the contract")),
           ("--at", dict(default="crate", help="the module of the first file")),
           ("--module", dict(nargs=2, action="append", default=[], metavar=("MODULE", "FILE"), help="another file and its module")),
           ("--edition", dict(help="the edition of all packages in the build")),
           ("--require-cross-check", dict(action="store_true", help="fail if the official compiler gives no class. Use it for a source from somebody else"))]

def pinned_corelib():
    """The digest of the corelib that the compiler takes. It must be the one of the pinned version, also if HC_CORELIB names another folder."""
    path = Path(os.environ["HC_CORELIB"])
    if path.name != "src":
        raise ValueError(f"HC_CORELIB must be the folder corelib/src of Cairo {UPSTREAM_VERSION}")
    verify_tree(path.parent)
    return CURRENT.tree_sha256


def compare(args, source, artifact, work):
    """The answer of the checker about the class, with the cross-check if the official compiler takes the files."""
    corelib = pinned_corelib()
    project = work / "official-project"
    # Files that do not fit their module paths are an error, and never only a missing cross-check.
    places = laid_out(source, project)
    job, _ = compile_class(args, artifact, work / "given")
    try:
        official, _ = built(args, source, project, work / "official")
    except ValueError as error:
        if args.require_cross_check:
            raise
        print(f"note: no cross-check, because the official compiler gives no class for these files: {error}", file=sys.stderr)
        official = None
    answer = verdict(args, source, job, work, official=official)[0]
    if official:
        same_files(places, answer)
        answer["cross_check"]["build"] = {
            "compiler": UPSTREAM_VERSION, "contract": "::".join([*steps(source, source.at), source.contract]),
            "packages": sorted({steps(source, m)[0] for m, _ in source.files()}), "edition": source.edition or OLDEST,
            "edition_applies_to": "all packages of the build", "cfg": 'target: "starknet-contract"', "corelib_sha256": corelib}
    return answer


def main():
    args = tools(__doc__, OPTIONS)
    source = Source(args.source, args.contract, at=args.at, modules=tuple((m, Path(f)) for m, f in args.module), edition=args.edition)
    with tempfile.TemporaryDirectory() as folder:
        answer = compare(args, source, args.artifact, Path(folder))
    print(json.dumps(answer))
    return 0 if answer["result"] == "accepted" else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        sys.exit(f"error: {error}")
