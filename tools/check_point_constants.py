"""Compare two-cell immediate constants with the pinned Sierra implementation."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_entry_costs import PRIME, read, run  # noqa: E402
from check_entry_proofs import compare  # noqa: E402

# Public generator of the Stark curve.
X = 874739451078007766457464989774322083649278607533249481151382481072868806602
Y = 152666792071518830868575557812948353041420400780739481342941381225525861407


def program(coords, wrapped):
    regular = "[storable: true, drop: true, dup: true, zero_sized: false]"
    constant = "[storable: false, drop: false, dup: false, zero_sized: false]"
    decl = f"type Point = EcPoint {regular};\ntype Coords = Const<Point, {coords}> {constant};\n"
    result, c = "Point", "Coords"
    if wrapped:
        decl += f"type NZ = NonZero<Point> {regular};\ntype Wrapped = Const<NZ, Coords> {constant};\n"
        result, c = "NZ", "Wrapped"
    return decl + f"""libfunc build = const_as_immediate<{c}>;
libfunc store = store_temp<{result}>;
start:
build() -> (v);
store(v) -> (a);
return(a);
example@start() -> ({result});
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hs", "rust", "checker"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="hc-point-") as tmp:
        root = Path(tmp)
        text, src, out, entries = [root / name for name in ("p.sierra", "p.sierra.json", "out", "entries")]
        entries.write_text("{}")
        for x, y, wrapped in [(0, 0, False), (X, Y, False), (X, PRIME - Y, True)]:
            text.write_text(program(f"{x}, {y}", wrapped))
            run(args.oracle, "assemble", text, "-o", src)
            run(args.oracle, "casm", src, "-o", out)
            words = read(out)["bytecode"]
            if [int(words[1]), int(words[3])] != [x, y]:
                raise ValueError("wrong point layout")
            compare(args, src, entries)
        out.write_bytes(b"previous output")
        invalid = [("0, 0", True), ("1, 1", False), (f"{X}, {Y + 1}", True),
                   (f"{X + PRIME}, {Y}", False), (f"{X}, {Y - PRIME}", False),
                   (f"{X}, {Y}, 1", False), ("1", False)]
        for coords, wrapped in invalid:
            text.write_text(program(coords, wrapped))
            run(args.oracle, "assemble", text, "-o", src)
            for exe, op in [(args.oracle, "casm"), (args.rust, "compile"), (args.hs, "compile")]:
                run(exe, op, src, "-o", out, reject=True)
                if out.read_bytes() != b"previous output":
                    raise ValueError("refused input changed existing output")
    print(f"Certified 3 two-cell constants, rejected {len(invalid)} malformed constants in all three compilers.")


if __name__ == "__main__":
    main()
