"""Check the released packed Keccak-f[1600] implementation and SHAKE sampling.

Usage: python3 -I tools/falcon_rounds.py --source /path/to/ecosystem/src --negative-controls

The source pin is shared with falcon_graph. This tool parses the selected
Cairo bodies, checks the packed straight-line stages symbolically, then
interprets the arithmetic and control flow on deterministic public inputs.
The comparison target is a separate 25-lane FIPS 202 implementation and
Python's hashlib.shake_256. No code from the checkout is imported or run.
This is source correspondence evidence, separate from the Lean proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256, shake_256
from itertools import product
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "bench/contracts")]
from falcon_graph import (  # noqa: E402
    FILES, Mismatch, P, REPO, REVISION, SOURCE_SHA256, compact, pinned_sources, require, same,
)
from falcon import INTEGRATION, PINS, read_fixture  # noqa: E402

LEAN = ROOT / "spec/HairyCairoSpec/Verify"
SHAKE = "hashing/shake256.cairo"
HASH = "hashing/hash_to_point.cairo"
B = 1 << 64
MASK = B - 1
FULL = B * B - 1
RATE = 136
LIMIT = 61445
NUMBER = r"(?:0x[0-9a-fA-F]+|\d+)"
SPECIAL = {6, 8, 18, 20, 21, 25, 28, 39, 41, 43, 45, 56, 61, 62}
GENERIC = {4, 11, 12, 13, 16, 17, 19, 22, 23, 26, 30, 34, 35, 37, 38, 40, 42, 47, 48,
           53, 54, 59, 60}
RHO = ("rho_pi_stage1", "rho_pi")
THETA = ("expand_first_round", "theta_stage1", "theta_stage2", "theta_last")
CHI = ("chi_stage1", "chi_stage2", "chi_final")
STAGES = {*RHO, *THETA, *CHI, "chi_row4"}
PRIMITIVES = {
    "div_rem", "upcast", "add", "mul", "sub", "constrain", "Some", "rot_constants",
}
HELPERS = {
    "split_lanes", "pack_lanes", "pair", "high_lane", "pair_high", "duplicate_lane",
    "split_pair", "split_pair_carry", "xor64", "andn64", "not128", "not64", "rot_generic",
    "split_top_bit", "rotl1_low", "rotl1_high", "rotl1_pair_ll", "rotl1_pair_lh",
    "rotl1_pair_hl", "rotl1_pair_hh", "rotl1_lane_and_pair", "rotl1_pair_split",
    "rotl1_two_pairs", *(f"rot{n}" for n in SPECIAL),
}
PERMUTATION = {
    *STAGES, *HELPERS, "column_parities", "first_round_theta", "first_round_theta_with",
    "absorb_round", "append_row4", "run_rounds", "run_from", "theta_then_rounds",
    "permute_packed", "keccak_f1600_packed", "keccak_f1600",
}
SAMPLING = {
    "swap_words", "words4", "words8", "read_block", "read_pair_checked", "push_word",
    "push_word_checked", "hash_to_point_shake_512",
}


def sources(path: Path):
    """Share only provenance checks with the separate NTT graph analysis."""
    same(REVISION, "bba6a71b15b2cd9b9a215b145aa49af8a6043a45", "Cairo Contracts release")
    files, hashes = pinned_sources(path)
    checkout = REPO.replace("/", "__")
    root, = [r for r in (path, path / checkout, path / "src" / checkout)
             if (r / FILES[SHAKE]).is_file()]
    result = {}
    for name in (SHAKE, HASH, "account_module", "packing.cairo", "verifier_impls.cairo"):
        rel = FILES[name]
        raw = (root / rel).read_bytes()
        same(sha256(raw).hexdigest(), hashes[rel], f"source changed during read of {rel}")
        text = raw.decode()
        same(compact(text), files[name], rel)
        result[name] = re.sub(r"//[^\n]*", "", text)
    return result, {FILES[k]: hashes[FILES[k]] for k in result}, root


def challenge_slots(files):
    """Both release presets select salt words 29 and 30 in this order."""
    v = compact(files["verifier_impls.cairo"])
    same(compact(files["packing.cairo"]).count("constPACKED_SLOTS:u32=29;"), 1, "salt base")
    for statement, times in (
            ("const PUBLIC_KEY_FELTS:u32=packing::PACKED_SLOTS;", 1),
            ("let salt_a = *signature.at(PUBLIC_KEY_FELTS);", 2),
            ("let salt_b = *signature.at(PUBLIC_KEY_FELTS + 1);", 2),
            ("Some((h_ntt, s1, salt_a, salt_b))", 2),
            ("decode_direct(public_key, signature)", 1),
            ("hash_to_point_shake_512(message_hash,salt_a,salt_b)", 2)):
        same(v.count(compact(statement)), times, f"challenge dispatch {statement}")


def public_vectors(root, hashes):
    """Share the fixture pins and literal reader with vector_workloads.

    Work relative to the checkout itself so --source also accepts an
    arbitrarily named checkout. No signature or NTT reference is run here.
    """
    specs = {"benchmark": (PINS["preset"], "public_key", ("",)), **INTEGRATION}
    vectors = {}
    for kind, (digest, key_name, cases) in specs.items():
        prefix = "" if kind == "benchmark" else kind + "_"
        rel = "packages/test_common/src/falcon_512/" + prefix + "fixture.cairo"
        read, array = read_fixture(root / rel, digest)
        hashes[rel] = digest
        key = tuple(int(s, 16) for s in array(key_name))
        same(len(key), 29, "public key length")
        require(all(0 <= x < P for x in key), "fixture key felt range")
        key_hash = sha256(b"".join(x.to_bytes(32, "big") for x in key)).hexdigest()
        for case in cases:
            label = kind + ("-" + case.replace("_", "-") if case else "")
            sig = array(case + "_signature" if case else "signature")
            same(len(sig), 60, f"{label} signature length")
            msg = int(read(case + "_hash" if case else "msg"), 0)
            a, b = (int(x, 16) for x in sig[29:31])
            require(0 <= msg < P and 0 <= a < 1 << 160 and 0 <= b < 1 << 160,
                    f"{label} challenge range")
            require(label not in vectors, "duplicate fixture name")
            vectors[label] = ((msg, a, b), key_hash)
    same(len(vectors), 6, "public vector count")
    same(len({args[0] for args, _ in vectors.values()}), 6, "distinct challenge messages")
    same(len({key for _, key in vectors.values()}), 3, "distinct public keys")
    return vectors


def body(text: str, name: str):
    hits = list(re.finditer(rf"\bfn\s+{name}\b", text))
    same(len(hits), 1, f"definition of {name}")
    start = text.index("(", hits[0].end())
    begin = text.index("{", start)
    # No named fields occur inside the tuple types of these signatures.
    params = re.findall(r"(?:^|,)\s*(?:ref\s+)?(\w+)\s*:(?!:)", text[start + 1:begin])
    depth = 0
    for at in range(begin, len(text)):
        depth += int(text[at] == "{") - int(text[at] == "}")
        if not depth:
            return tuple(params), text[begin + 1:at]
    raise Mismatch(f"unclosed function {name}")


# A small, closed parser for the actual permutation, helper and squeeze bodies.
# Preserve operator order, nested pattern binding, shadowing and the loop bounds.
TOKEN = re.compile(rf"\s+|{NUMBER}(?:_u128)?|[a-zA-Z_]\w*|::|=>|!=|==|>=|\+=|\|\||"
                   r"[][{}(),;:.^&|@=+*!<>]")
PREC = {"||": 1, "==": 2, "!=": 2, ">=": 2, "|": 3, "^": 4, "&": 5, "+": 6, "*": 7}
CLOSE = {"(": ")", "[": "]"}


class Parser:
    def __init__(self, text: str):
        self.tokens = []
        at = 0
        while at < len(text):
            m = TOKEN.match(text, at)
            require(m is not None, f"unrecognized Cairo near {text[at:at+30]!r}")
            if not m[0].isspace():
                self.tokens.append(m[0])
            at = m.end()
        self.tokens.extend(("<end>", "<end>"))
        self.pos = 0

    def peek(self, delta=0):
        return self.tokens[self.pos + delta]

    def eat(self, token):
        if self.peek() == token:
            self.pos += 1
            return True
        return False

    def take(self, expected=None):
        t = self.peek()
        if expected is not None:
            same(t, expected, "Cairo token")
        require(t != "<end>", "unexpected end of Cairo body")
        self.pos += 1
        return t

    def ident(self):
        name = self.take()
        require(re.fullmatch(r"[a-zA-Z_]\w*", name), f"expected identifier, got {name}")
        return name

    def seq(self, parse, close):
        items = []
        while not self.eat(close):
            items.append(parse())
            if self.eat(close):
                break
            self.take(",")
        return tuple(items)

    def pattern(self):
        if self.peek() in CLOSE:
            return self.seq(self.pattern, CLOSE[self.take()])
        return self.ident()

    def block(self):
        self.take("{")
        ops = []
        while self.peek() != "}":
            if self.eat("let"):
                self.eat("mut")
                pattern, annotation = self.pattern(), []
                if self.eat(":"):
                    while self.peek() != "=":
                        annotation.append(self.take())
                self.take("=")
                ops.append(("let", pattern, "".join(annotation), self.expr()))
                self.take(";")
            elif self.peek() in ("loop", "while", "if"):
                kind = self.take()
                if kind == "if" and self.eat("let"):
                    self.take("Ok")
                    self.take("(")
                    alias = self.ident()
                    self.take(")")
                    self.take("=")
                    ops.append(("if_ok", alias, self.expr(), self.block()))
                else:
                    cond = self.expr() if kind != "loop" else ("literal", True)
                    ops.append((kind, cond, self.block()))
                self.eat(";")
            elif self.eat("break"):
                self.take(";")
                ops.append(("break",))
            elif self.eat("return"):
                self.take("None")
                self.take(";")
                ops.append(("none",))
            elif self.peek(1) in ("=", "+="):
                ops.append(("set", self.ident(), self.take(), self.expr()))
                self.take(";")
            else:
                expr = self.expr()
                if not self.eat(";"):
                    self.take("}")
                    return "block", tuple(ops), expr
                ops.append(("discard", expr))
        self.take("}")
        return "block", tuple(ops), ("literal", None)

    def atom(self):
        if self.eat("match"):
            value = self.expr()
            self.take("{")
            arms = []
            for tag in ("Ok", "Err"):
                self.take(tag)
                self.take("(")
                alias = self.ident()
                self.take(")")
                self.take("=>")
                arms.append((alias, self.expr()))
                self.eat(",")
            self.take("}")
            return "match", value, tuple(arms)
        if self.peek() == "{":
            return self.block()
        if self.peek() in ("*", "@", "ref"):
            self.take()
            return self.atom()
        if self.peek() in CLOSE:
            opening = self.take()
            items = self.seq(self.expr, CLOSE[opening])
            return items[0] if opening == "(" and len(items) == 1 else ("items", items)
        if self.peek()[0].isdigit():
            return "literal", int(self.take().removesuffix("_u128"), 0)
        name = self.ident()
        if name == "array":
            self.take("!")
            self.take("[")
            self.take("]")
            return ("empty",)
        if name == "DivRem":
            self.take("::")
            name = self.take("div_rem")
        if name == "constrain":
            self.take("::")
            self.take("<")
            ty = self.ident()
            self.take(",")
            cut = int(self.take(), 0)
            self.take(">")
            self.take("(")
            arg = self.expr()
            self.take(")")
            same(cut, {"Lane": 1 << 63, "LaneCarry": B, "Word16": LIMIT}[ty], f"{ty} split")
            return "call", name, (arg, ("literal", cut))
        if not self.eat("("):
            return "var", name
        require(name in PRIMITIVES | PERMUTATION | SAMPLING, f"unsupported call {name}")
        return "call", name, self.seq(self.expr, ")")

    def expr(self, least=1):
        value = self.atom()
        while self.eat("."):
            field = self.ident()
            if self.eat("("):
                require(field in {"into", "unwrap", "try_into", "pop_front", "span", "len", "append"},
                        f"unsupported method {field}")
                value = "method", field, value, self.seq(self.expr, ")")
            else:
                value = "field", field, value
        while PREC.get(self.peek(), 0) >= least:
            op = self.take()
            value = "binary", op, value, self.expr(PREC[op] + 1)
        return value

    def parse(self):
        result = self.block()
        same(self.peek(), "<end>", "trailing function body")
        return result


def routines(files):
    result = {}
    for key, names in [(SHAKE, PERMUTATION), (HASH, SAMPLING)]:
        for name in sorted(names):
            params, text = body(files[key], name)
            try:
                result[name] = (params, Parser("{" + text + "}").parse())
            except (KeyError, IndexError, ValueError) as exc:
                raise Mismatch(f"cannot parse {name}: {exc}") from exc
    return result


# FIPS 202, Algorithms 2–7. Coordinates are always x + 5*y.
def fips_tables():
    offsets = [0] * 25
    x, y = 1, 0
    for t in range(24):
        offsets[x + 5*y] = ((t + 1) * (t + 2) // 2) % 64
        x, y = y, (2*x + 3*y) % 5
    src = [None] * 25
    for y, x in product(range(5), repeat=2):
        src[y + 5*((2*x + 3*y) % 5)] = x + 5*y
    constants, r = [], 1
    for _ in range(24):
        value = 0
        for j in range(7):
            value |= (r & 1) << ((1 << j) - 1)
            r = ((r << 1) ^ (0x71 if r & 128 else 0)) & 255
        constants.append(value)
    return offsets, src, constants


OFFSETS, SRC, RC = fips_tables()
EARLY = ({1: -1, 10: 1}, {12: -1, 16: 1})
INTERNAL = {0, 5, 10, 15, 20, 4, 9, 19}


def angle(rounds):
    return (-2 * min(rounds, 16) + 20 * max(0, rounds-16)) % 64


def rol(x, n):
    n %= 64
    if isinstance(x, int):
        return ((x << n) | (x >> (64-n))) & MASK
    return x.turn(n)


def packed_constants():
    return tuple(rol(rc, angle(i+1)) << (64 if i < 15 else 0) for i, rc in enumerate(RC))


def theta(a):
    p = [a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20] for x in range(5)]
    return tuple(v ^ p[(i-1) % 5] ^ rol(p[(i+1) % 5], 1) for i, v in enumerate(a))


def rho_pi(a):
    return tuple(rol(a[i], OFFSETS[i]) for i in SRC)


def chi_iota(a, rc):
    b = [a[5*y+x] ^ (~a[5*y+(x+1) % 5] & a[5*y+(x+2) % 5])
         for y in range(5) for x in range(5)]
    b[0] ^= rc
    return tuple(b)


def constants(files):
    text = files[SHAKE]
    cs = {}
    for key in (SHAKE, HASH, "account_module"):
        for k, val in re.findall(rf"\bconst\s+(\w+)\s*:\s*[^=;]+\s*=\s*({NUMBER})\s*;", files[key]):
            require(k not in cs, f"repeated constant {k}")
            cs[k] = int(val, 0)
    expected = {
        "TWO_POW_64_NZ": B, "TWO_POW_64_UNIT": B, "TWO_POW_63_UNIT": B // 2,
        "MASK_128": FULL, "MASK_64": MASK, "TWO_POW_65_NZ": B*2, "COEFFICIENT_COUNT": 512,
        "TWO_POW_160": 1 << 160, "REJECT_BOUND": LIMIT, "BASE16_NZ": 1 << 16,
        "EVEN_BYTES": int.from_bytes(b"\xff\x00" * 8, "little"), "INV_256": pow(256, -1, P),
        **{f"M{n}": 1 << n for n in GENERIC},
    }
    same({k: cs.get(k) for k in expected}, expected, "source constants")
    for ty, limit in (("Lane", MASK), ("LaneCarry", 2*B-1), ("Word16", 65535), ("MsgWord", LIMIT-1)):
        bounds = re.findall(rf"\btype\s+{ty}\s*=\s*BoundedInt<0,\s*({NUMBER})>;", text + files[HASH])
        same([int(v, 0) for v in bounds], [limit], f"{ty} range")
    table, = re.findall(r"const\s+ROUND_CONSTANTS:\s*\[u128;\s*24\]\s*=\s*\[([^]]+)\];", text)
    cs["ROUND_CONSTANTS"] = tuple(int(x, 0) for x in table.strip().rstrip(",").split(","))
    same(cs["ROUND_CONSTANTS"], packed_constants(), "24 pre-positioned round constants")

    fields = {f"rd{n}": 1 << (64-n) for n in GENERIC | SPECIAL}
    entries = re.findall(rf"\b(rd\d+):\s*NonZero<UnitInt<({NUMBER})>>", text)
    same(len(entries), len(fields), "rotation field count")
    same({k: int(v, 0) for k, v in entries}, fields, "declared rotation divisors")
    _, raw = body(text, "rot_constants")
    record = re.fullmatch(r"\s*RotConstants\s*\{([^{}]*)\}\s*", raw)
    require(record is not None, "expected literal rotation record")
    k = {}
    for field in record[1].strip().rstrip(",").split(","):
        name, val = map(str.strip, field.split(":"))
        require(name not in k, "duplicate rotation field")
        k[name] = cs[val] if val in cs else int(val, 0)
    same(k, dict(fields, two64=B, two65=B*2, mask128=FULL, mask64=MASK), "rotation constants")
    return cs, k


def helpers(functions):
    """Match the actual helper operations to the local scalar and pair models.

    In particular, check every leaf of every dispatch tree. A rotation working
    for one word with its top bit set says little about a mixed packed pair.
    """
    def expect(name, params, expr):
        want = Parser("{" + expr + "}").parse()
        same(functions[name], (tuple(params.split()), want), f"helper {name}")

    expect("rot_generic", "x d m", "let (t,r)=div_rem(x,d); add(mul(r,m),t)")
    for n in SPECIAL:
        lit = hex(1 << n) if n in (61, 62) else str(1 << n)
        expect(f"rot{n}", "x d", f"let m:UnitInt<{lit}> = {lit};"
               "let (top,rest)=div_rem(x,d); add(mul(rest,m),top)")
    expect("pair", "lo hi", f"let two64:TwoPow64Mul={B}; upcast(add(lo,mul(hi,two64)))")
    expect("pack_lanes", "lo hi", f"let packed:felt252=lo.into()+hi.into()*{B};"
           "packed.try_into().unwrap()")
    expect("pair_high", "lo hi", "upcast(add(lo,hi))")
    expect("high_lane", "hi", f"let two64:TwoPow64Mul={B}; mul(hi,two64)")
    expect("duplicate_lane", "x", f"let m:DuplicateMul={B+1}; upcast(mul(x,m))")
    expect("split_lanes", "w", "let (high,low)=div_rem(w,TWO_POW_64_NZ); (upcast(high),upcast(low))")
    expect("split_pair", "w two64", "div_rem(w,two64)")
    expect("split_pair_carry", "w two65", """
        let (q,rem)=div_rem(w,two65);
        match constrain::<LaneCarry,0x10000000000000000>(rem) {
            Ok(lo)=>(lo,upcast(q)),
            Err(hi)=>{
                let t:UnitInt<0x10000000000000000> = 0x10000000000000000;
                let p:UnitInt<0x8000000000000000> = 0x8000000000000000;
                (sub(hi,t),upcast(add(q,p)))
            }
        }""")
    expect("xor64", "a b", "let a:u64=upcast(a); let b:u64=upcast(b); upcast(a^b)")
    expect("andn64", "b c mask128", "let nb:u64=upcast(sub(mask128,b));"
           "let c:u64=upcast(c); upcast(nb&c)")
    expect("not64", "x mask128", "sub(mask128,x)")
    expect("not128", "x mask128", "upcast(sub(mask128,x))")
    expect("split_top_bit", "x", f"constrain::<Lane,{B//2}>(x)")
    expect("rotl1_low", "x", "let k:UnitInt<0> = 0; upcast(sub(add(x,x),k))")
    expect("rotl1_high", "x m64", "upcast(sub(add(x,x),m64))")
    for lo, hi in product((0, 1), repeat=2):
        adj = MASK * (lo + B*hi)
        arg = "mask128_full" if hi else "m64"
        k = arg if lo else "k"
        lit = hex(adj) if adj else "0"
        prefix = "" if lo else f"let k:UnitInt<{lit}> = {lit};"
        name = "rotl1_pair_" + "lh"[lo] + "lh"[hi]
        expect(name, "a b bo" + (" " + arg if lo else ""),
               prefix + f"upcast(add(sub(add(mul(b,bo),a),{k}),a))")

    def single(x, bit):
        return f"rotl1_high({x},m64)" if bit else f"rotl1_low({x})"

    def double(a, b, lo, hi):
        extra = (",mask128_full" if hi else ",m64") if lo else ""
        return f"rotl1_pair_{'lh'[lo]}{'lh'[hi]}({a},{b},bo{extra})"

    def tree(names, leaf, bits=()):
        if not names:
            return leaf(*bits)
        var, alias = names[0]
        split = f"split_top_bit({var})" if var != "crem" else f"constrain::<LaneCarry,{B}>(crem)"
        arms = [f"{tag}({alias})=>{tree(names[1:], leaf, (*bits, bit))}"
                for bit, tag in enumerate(("Ok", "Err"))]
        return "match " + split + "{" + ",".join(arms) + "}"

    def split(a, b, carry):
        vals = "(sub(lo,TWO_POW_64_UNIT),upcast(add(cq,TWO_POW_63_UNIT)))" if carry else "(lo,upcast(cq))"
        return "{let (o3,o1)=" + vals + f";({single('ya',a)},{single('yb',b)},o3,o1)" + "}"

    tail = " bo m64 mask128_full"
    expect("rotl1_lane_and_pair", "c0 ca cb" + tail,
           tree([("ca", "xa"), ("cb", "xb"), ("c0", "x0")],
                lambda a, b, c: f"({single('x0', c)},{double('xa','xb',a,b)})"))
    expect("rotl1_two_pairs", "ca cb cc cd" + tail,
           tree([("c"+v, "y"+v) for v in "abcd"],
                lambda a, b, c, d: f"({double('ya','yb',a,b)},{double('yc','yd',c,d)})"))
    expect("rotl1_pair_split", "c0 cl cq crem m64",
           tree([("c0", "ya"), ("cl", "yb"), ("crem", "lo")], split))
    expect("swap_words", "w", """
        let even:u128=w&EVEN_BYTES; let even:felt252=even.into();
        let swapped:felt252=(w.into()+even*65535)*INV_256; swapped.try_into().unwrap()""")
    for n in (4, 8):
        steps = []
        for i in range(n if n == 4 else n-1):
            head = "swapped" if not i else "rest"
            q = ("_" if n == 4 else "w7") if i == (3 if n == 4 else 6) else "rest"
            steps.append(f"let ({q},w{i})=div_rem({head},BASE16_NZ);")
        expect(f"words{n}", "swapped", "".join(steps) + "(" + ",".join(f"w{i}" for i in range(n)) + ")")
    expect("push_word", "word out",
           f"if let Ok(accepted)=constrain::<Word16,{LIMIT}>(word) {{ out.append(accepted); }}")
    expect("push_word_checked", "word out",
           "if out.len()!=COEFFICIENT_COUNT {push_word(word,ref out);}")

    def emit(prefix, start, size):
        return "".join(f"push_word_checked({prefix}{i},ref out);" for i in range(start, start+size))

    def extract(prefix, width, value):
        outputs = ",".join(f"{prefix}{i}" for i in range(width))
        return f"let ({outputs}) = words{width}(swap_words({value}));"

    expect("read_pair_checked", "w out", extract("w", 8, "w") + emit("w", 0, 8))
    rate = "let [u0,u1,u2,u3,_,v0,v1,v2,_,_,col4,col14,_]=*state;" + extract("g", 8, "col4")
    for row in range(3):
        rate += f"read_pair_checked(u{row},ref out);read_pair_checked(v{row},ref out);"
        rate += emit("g", 4*row, 4) if row < 2 else extract("h", 4, "col14") + emit("h", 0, 4)
    expect("read_block", "state out", rate + "read_pair_checked(u3,ref out);")
    expect("run_from", "st g4 parities", "theta_then_rounds(st,g4,parities)")
    expect("theta_then_rounds", "st g4 parities", "run_rounds(absorb_round(st,g4,parities))")
    expect("permute_packed", "st g4",
           "let parities=column_parities(@st,g4); append_row4(run_from(st,g4,parities))")
    cols = "u0,u1,u2,u3,u4,v0,v1,v2,v3,v4,bk,col14"
    expect("keccak_f1600_packed", "st",
           f"let [{cols},g4]=st; let g4:u64=g4.try_into().unwrap();"
           f"let ([{cols}],g4)=permute_packed([{cols}],upcast(g4)); [{cols},upcast(g4)]")
    _, (_, ops, tail) = functions["hash_to_point_shake_512"]
    _, squeeze, result = Parser("""{
        let mut coeffs: Array<MsgWord> = array![];
        loop {
            read_block(@state,ref coeffs);
            if coeffs.len() == COEFFICIENT_COUNT {break;}
            state=keccak_f1600_packed(state);
        }
        Some(coeffs)
    }""").parse()
    same((ops[-2:], tail), (squeeze, result), "squeeze and termination")


@dataclass(frozen=True)
class Bit:
    """Algebraic normal form of a bit, at any bit position of a 64-bit lane.

    A factor (s,r) reads source s at index (position - r) modulo 64.
    Each monomial is a set of factors, so squaring a bit leaves it unchanged.
    A polynomial is a set of monomials with XOR as symmetric difference.
    """
    terms: frozenset = frozenset()

    @staticmethod
    def lane(i):
        return Bit(frozenset([frozenset([(i, 0)])]))

    def turn(self, n):
        return Bit(frozenset(frozenset((i, (r+n) % 64) for i, r in term)
                             for term in self.terms))

    def __xor__(self, other):
        return Bit(self.terms ^ other.terms)

    def __and__(self, other):
        terms = set()
        for left, right in product(self.terms, other.terms):
            terms ^= {left | right}
        return Bit(frozenset(terms))

    def __or__(self, other):
        return self ^ other ^ (self & other)

    def __invert__(self):
        return Bit(self.terms ^ {frozenset()})


@dataclass(frozen=True)
class Pair:
    lo: Bit
    hi: Bit

    def __xor__(self, other):
        return Pair(self.lo ^ other.lo, self.hi ^ other.hi)

    def __and__(self, other):
        return Pair(self.lo & other.lo, self.hi & other.hi)

    def __or__(self, other):
        return Pair(self.lo | other.lo, self.hi | other.hi)

    def __invert__(self):
        return Pair(~self.lo, ~self.hi)


@dataclass(frozen=True)
class Fragment:
    word: Pair
    quotient: bool


def symbolic(name, args):
    """Scalarize only helpers whose source binding was checked above."""
    a = args[0]
    if name == "rot_generic" or re.fullmatch(r"rot\d+", name):
        if name == "rot_generic":
            n = args[2].bit_length()-1
            require(n in GENERIC and args[2] == 1 << n, "generic rotation multiplier")
        else:
            n = int(name[3:])
        same(args[1], 1 << (64-n), "rotation divisor")
        return a.turn(n)
    if name == "pair":
        return Pair(*args)
    if name == "duplicate_lane":
        return Pair(a, a)
    if name == "high_lane":
        return Pair(Bit(), a)
    if name == "pair_high":
        same(args[1].lo, Bit(), "high half alignment")
        return Pair(a, args[1].hi)
    if name == "split_pair":
        same(args[1], B, name)
        return a.hi, a.lo
    if name == "split_pair_carry":
        same(args[1], 2*B, name)
        return a.lo, a.hi.turn(-1)
    if name == "div_rem":
        same(args[1], 2*B, name)
        return Fragment(a, True), Fragment(a, False)
    if name == "rotl1_pair_split":
        _, b, q, rem, m = args
        same(m, MASK, name)
        # Only fuse an unmodified div_rem result of the same packed operand.
        same((q.quotient, rem.quotient, q.word), (True, False, rem.word), name)
        return a.turn(1), b.turn(1), q.word.lo, q.word.hi.turn(-1)
    if name in {"rotl1_lane_and_pair", "rotl1_two_pairs"}:
        same(args[-3:], (2*B, MASK, FULL), name)
        t = [x.turn(1) for x in args[:-3]]
        if name == "rotl1_lane_and_pair":
            return t[0], Pair(t[1], t[2])
        return Pair(t[0], t[1]), Pair(t[2], t[3])
    if name == "xor64":
        return a ^ args[1]
    if name == "andn64":
        same(args[2], MASK, name)
        return ~a & args[1]
    if name in ("not64", "not128"):
        same(args[1], MASK if name == "not64" else FULL, name)
        return ~a
    raise Mismatch(f"no symbolic rule for {name}")


def binary(op, a, b):
    if op == "^":
        return a ^ b
    if op == "&":
        return a & b
    if op == "|":
        return a | b
    if op == "||":
        return a or b
    if op == "==":
        return a == b
    if op == "!=":
        return a != b
    if op == ">=":
        return a >= b
    if op == "+":
        return (a + b) % P
    if op == "*":
        return (a * b) % P
    raise Mismatch(f"unknown operator {op}")


def bind(env, pattern, value):
    if isinstance(pattern, tuple):
        require(isinstance(value, tuple), "expected tuple or fixed array")
        for p, v in zip(pattern, value, strict=True):
            bind(env, p, v)
    elif pattern != "_":
        env[pattern] = value


def typed(ty, value):
    if ty:
        if ty == "Array<MsgWord>":
            require(isinstance(value, list), ty)
        elif ty.startswith("UnitInt<"):
            same(value, int(ty[8:-1], 0), ty)
        elif ty in {"DuplicateMul", "TwoPow64Mul"}:
            same(value, B + (ty == "DuplicateMul"), ty)
        elif ty == "[u128;13]":
            same(len(value), 13, ty)
            require(all(0 <= w <= FULL for w in value), ty)
        else:
            bound = {"u64": B, "u128": B*B, "u256": B**4, "u32": 1 << 32,
                     "NonZero<u128>": B*B, "felt252": P}[ty]
            require(int(ty.startswith("NonZero")) <= value < bound, ty)


class BreakLoop(Exception):
    pass


class ReturnNone(Exception):
    pass


class Interpreter:
    """Execute the small pinned Cairo subset, without compiling or using eval.

    The only mutable method receivers are cursors over the constant list
    and references to the output array. All other parameters are values.
    """
    def __init__(self, files, abstract=False):
        self.constants, self.k = constants(files)
        self.functions = routines(files)
        helpers(self.functions)
        self.abstract = abstract
        self.trace = []
        self.states = []
        self.calls = Counter()

    def call(self, name, *args):
        if name == "rot_constants":
            same(args, (), name)
            return self.k
        if self.abstract and (name in HELPERS or name == "div_rem"):
            return symbolic(name, args)
        if name == "constrain":
            x, cut = args
            return int(x >= cut), x
        if name == "div_rem":
            x, d = args
            require(0 <= x <= FULL and d > 0, "div_rem domain")
            return divmod(x, d)
        if name in {"add", "sub", "mul"}:
            # The bounded-int helpers are field operations. Some subtraction
            # intermediates wrap; the final upcast must fit its target.
            a, b = args
            return (a+b if name == "add" else a-b if name == "sub" else a*b) % P
        if name in {"upcast", "Some"}:
            value, = args
            if name == "upcast":
                require(0 <= value <= FULL, "upcast overflow")
            return value
        self.calls[name] += 1
        params, program = self.functions[name]
        env = dict(zip(params, args, strict=True))
        try:
            result = self.evaluate(program, env)
        except ReturnNone:
            same(name, "hash_to_point_shake_512", "None return site")
            return None
        if name in STAGES:
            self.trace.append((name, result))
        if name == "keccak_f1600_packed":
            self.states.append((args[0], result))
        return result

    def evaluate(self, e, env):
        kind = e[0]
        if kind == "literal":
            return e[1]
        if kind == "var":
            return env[e[1]] if e[1] in env else self.constants[e[1]]
        if kind == "items":
            return tuple(self.evaluate(x, env) for x in e[1])
        if kind == "empty":
            return []
        if kind == "binary":
            return binary(e[1], self.evaluate(e[2], env), self.evaluate(e[3], env))
        if kind == "call":
            return self.call(e[1], *(self.evaluate(x, env) for x in e[2]))
        if kind == "field":
            val = self.evaluate(e[2], env)
            if isinstance(val, dict):
                return val[e[1]]
            if e[1] == "low":
                return val & FULL
            if e[1] == "high":
                return val >> 128
            raise Mismatch(f"unknown field {e[1]}")
        if kind == "method":
            method, val = e[1], self.evaluate(e[2], env)
            if method == "append":
                arg, = e[3]
                return val.append(self.evaluate(arg, env))
            same(e[3], (), method)
            if method == "span":
                return list(val)
            if method == "pop_front":
                return val.pop(0)
            if method == "len":
                return len(val)
            if method in {"try_into", "into", "unwrap"}:
                require(val is not None, "unwrap failed")
                return val
            raise Mismatch(f"unknown method {method}")
        if kind == "match":
            branch, val = self.evaluate(e[1], env)
            (var, expr) = e[2][branch]
            return self.evaluate(expr, {**env, var: val})
        same(kind, "block", "expression")
        for stmt in e[1]:
            tag = stmt[0]
            if tag == "let":
                v = self.evaluate(stmt[3], env)
                if not self.abstract:
                    typed(stmt[2], v)
                bind(env, stmt[1], v)
            elif tag == "set":
                v = self.evaluate(stmt[3], env)
                require(stmt[1] in env, "assignment before binding")
                env[stmt[1]] = v if stmt[2] == "=" else env[stmt[1]] + v
            elif tag in ("while", "loop"):
                for _ in range(26):
                    if not self.evaluate(stmt[1], env):
                        break
                    try:
                        self.evaluate(stmt[2], env)
                    except BreakLoop:
                        break
                else:
                    raise Mismatch("loop exceeded replay bound")
            elif tag == "if":
                if self.evaluate(stmt[1], env):
                    self.evaluate(stmt[2], env)
            elif tag == "if_ok":
                err, v = self.evaluate(stmt[2], env)
                if not err:
                    self.evaluate(stmt[3], {**env, stmt[1]: v})
            elif tag == "break":
                raise BreakLoop()
            elif tag == "none":
                raise ReturnNone()
            elif tag == "discard":
                same(self.evaluate(stmt[1], env), None, "discarded result")
            else:
                raise Mismatch(f"unknown statement {tag}")
        return self.evaluate(e[2], env)


def flip(a):
    return a ^ MASK if isinstance(a, int) else ~a


def paint(lanes, positions):
    return tuple(flip(a) if i in positions else a for i, a in enumerate(lanes))


LAYOUTS = {"publicLayout": (0, 1, 2, 3, 3, 4), "stageOne": (2, 0, 3, 1, 4, 3),
           "stageTwo": (0, 2, 1, 3, 4, 3)}


def state(lanes, mode=0):
    """Paired columns at the public, stage-one and stage-two boundaries."""
    x1, x2, x3, x4, row, last = tuple(LAYOUTS.values())[mode]
    order = [(a+y, b+y) for a, b in ((x1, x2), (x3, x4)) for y in range(0, 25, 5)]
    order.extend([(4, 9), (14, 4 + 5*row)])
    pack = Pair if isinstance(lanes[0], Bit) else lambda a, b: a + B*b
    return tuple(pack(lanes[a], lanes[b]) for a, b in order), lanes[4 + 5*last]


def encoded(lanes):
    words, g4 = state(lanes)
    return (*words, g4)


def after_theta(lanes, i):
    early = EARLY[int(i >= 16)]
    return tuple(rol(flip(v) if i < 23 and j//5 in (2, 4) else v, angle(i) + early.get(j, 0))
                 for j, v in enumerate(lanes))


def after_rho(lanes, i):
    return tuple(rol(flip(v) if i < 23 and j % 5 in (2, 4) else v, angle(i+1))
                 for j, v in enumerate(lanes))


def after_chi(lanes, i):
    oriented = tuple(rol(v, angle(i+1)) for v in lanes)
    if i == 23:
        words, last = state(oriented)
        return words[:4] + words[5:9] + words[10:], (words[4], words[9], last)
    return state(paint(oriented, INTERNAL), 1 if i < 15 else 2)


def variant(i):
    return THETA[0 if i == 0 else 1 if i < 16 else 2 if i < 23 else 3], \
        RHO[int(i >= 16)], CHI[0 if i < 15 else 1 if i < 23 else 2]


def control(c):
    """Check sequencing independently of the stage internals.

    Replace each stage by a fresh opaque result and require the actual
    run_rounds AST to route every previous result and RC to its sole use.
    """
    events = []
    for i in range(24):
        t, r, h = variant(i)
        events.extend(((t, None), (r, None), (h, packed_constants()[i])))
    execution = iter(events)
    prev = object()
    start = prev
    saved = c.call

    def token(name, *args):
        nonlocal prev
        if name not in STAGES:
            return saved(name, *args)
        expected = next(execution, None)
        require(expected is not None, "too many round stages")
        kind, rc = expected
        same(name, kind, "round phase order")
        same(args[-1], c.k, "constant record forwarded")
        same(args[0], prev[:20] if name == "chi_final" else prev, "state forwarded")
        same(args[1:-1], (rc,) if rc is not None else (), "constant order")
        prev = tuple(object() for _ in range(25)) if name in RHO else object()
        if name == "rho_pi":
            last_row[:] = prev[20:]
        return prev

    last_row = []
    c.call = token
    try:
        result = c.call("run_rounds", start)
        same(next(execution, None), None, "missing round stages")
        same(result, (prev, tuple(last_row)), "last row forwarded")
    finally:
        c.call = saved


def stages(c):
    """Compare actual stage expressions for all bit positions in all lanes.

    Fresh variables at each cut avoid any dependence on an assumed input
    distribution. The symbolic stage checks include lane inversion, the
    two early rotations in theta and the two possible packed iota slots.
    """
    control(c)
    v = tuple(Bit.lane(i) for i in range(25))
    target = theta(v)
    for j, kind in enumerate(THETA):
        if j == 0:
            words, last = state(v)
            par = c.call("column_parities", words, last)
            inputs = c.call("absorb_round", words, last, par)
        else:
            inputs = state(paint(v, INTERNAL), 1 if j == 1 else 2)
        result = c.call(kind, inputs, c.k)
        early = EARLY[int(j >= 2)]
        expected = tuple(rol(flip(x) if j != 3 and i//5 in (2, 4) else x, early.get(i, 0))
                         for i, x in enumerate(target))
        same(result, expected, f"symbolic {kind}")
    tables = {}
    for j, kind in enumerate(RHO):
        got = c.call(kind, v, c.k)
        path = [(s, (OFFSETS[s] + (-2 if j == 0 else 20) - EARLY[j].get(s, 0)) % 64)
                for s in SRC]
        same(got, tuple(rol(v[s], n) for s, n in path), f"symbolic {kind}")
        tables[f"rhoPi{j+1}"] = path
    rc = Bit.lane(25)
    chi = chi_iota(v, rc)
    for i, word in enumerate((Pair(Bit(), rc), Pair(rc, Bit()))):
        b = paint(v, {j for j in range(25) if j % 5 in (2, 4)})
        got = c.call(CHI[i], b, word, c.k)
        same(got, state(paint(chi, INTERNAL), i+1), f"symbolic {CHI[i]}")
    first20 = c.call("chi_final", v[:20], Pair(rc, Bit()), c.k)
    got = c.call("append_row4", (first20, v[20:]))
    same(got, state(chi), "symbolic chi_final and chi_row4")
    return tables


def numeral_list(text, name, paired):
    ty = r"\(Nat\s*×\s*Nat\)" if paired else "Nat"
    tables = re.findall(rf"^def {name}\s*:\s*List\s+{ty}\s*:=\s*\[([^\]]+)\]", text, re.M)
    same(len(tables), 1, f"Lean definition {name}")
    raw = re.sub(r"\s+", "", tables[0])
    entry = rf"\(({NUMBER}),({NUMBER})\)" if paired else NUMBER
    require(re.fullmatch(entry + r"(?:," + entry + r")*,?", raw), f"Lean literal list {name}")
    found = re.findall(entry, raw)
    return [(int(x, 0), int(y, 0)) for x, y in found] if paired else [int(x, 0) for x in found]


def lean_definitions(module, text, cs):
    """Link the relevant Lean clauses as well as the table data.

    Keep tokens separate (e.g. two distinct arguments versus one identifier).
    Changes to these formulas require review even if a theorem name survives.
    """
    expressions = {
        "Lane": {
            "base": "2^64",
            "pack": "lo + hi * base",
            "feltPair": "Felt.ofNat' lo + Felt.ofNat' hi * Felt.ofNat' base",
            "splitRotate": "x % 2^(64-n) * 2^n + x / 2^(64-n)",
            "rotOne": f"if x < 2^63 then x+x else x+x - {hex(MASK)}",
            "correction": (f"if a < 2^63 then if b < 2^63 then 0 else {hex(MASK*B)} "
                           f"else if b < 2^63 then {hex(MASK)} else {hex(FULL)}"),
            "rotPair": (f"Felt.ofNat' b * Felt.ofNat' {hex(2*B)} + Felt.ofNat' a - "
                        "Felt.ofNat' (correction a b) + Felt.ofNat' a"),
            "splitCarry": ("let q := w / 2^65 let rem := w % 2^65 "
                           "if rem < base then (rem,q) else (rem-base,q+2^63)"),
            "inv256": hex(cs["INV_256"]),
            "swapWords": ("((Felt.ofNat' w + Felt.ofNat' (w &&& " + hex(cs["EVEN_BYTES"]) +
                          ") * Felt.ofNat' 65535) * Felt.ofNat' inv256).val"),
            "packedChi": f"a ^^^ (({hex(FULL)} - b) &&& c)",
        },
        "Rounds": {
            "special": "i == 2 || i == 4",
            "internalMask": "fun x y => x == 0 || (x == 4 && !special y)",
            "inputMask": "| .first => plain | _ => internalMask",
            "outputMask": "| .last => plain | _ => internalMask",
            "firstSchedule": "| .two | .last => false | _ => true",
            "early": ("let pos := x.val + 5 * y.val if first then "
                      "if pos == 10 then 1 else if pos == 1 then 63 else 0 else "
                      "if pos == 16 then 1 else if pos == 12 then 63 else 0"),
            "thetaFlip": ("| .first => fun _ y => special y "
                          "| .last => fun x y => x == 1 || x == 3 || (x == 4 && special y) "
                          "| _ => fun x y => if x == 0 || x == 2 then special y "
                          "else if x == 1 || x == 3 then !special y else false"),
            "advance": "if first then 62 else 20",
            "phase": ("if n = 0 then .first else if n < 15 then .one else if n = 15 then "
                      ".bridge else if n < 23 then .two else .last"),
            "orientation": "| 0 => 0 | n+1 => orientation n + advance (firstSchedule (phase n))",
            "boundary": "if 0 < n ∧ n < 24 then internalMask else plain",
            "highConstant": "| .first | .one => true | _ => false",
            "neighbor": "| .last => 1 | _ => 2",
            "stored": "if highConstant p then pair 0 rc else pair rc 0",
            "releaseRound": "iotaStep p rc (chiStep p (rhoStep p (thetaStep p s)))",
        },
        "Tables": {
            "rotationWalk": ("| 0, _, _, _, table => table | n+1,x,y,t,table => "
                             "rotationWalk n y ((2*x + 3*y)%5) (t+1) "
                             "(table.set (x+5*y) ((t+1)*(t+2)/2%64))"),
            "rotations": "rotationWalk 24 1 0 0 (List.replicate 25 0)",
            "nextByte": "(2*x % 256) ^^^ (if x < 128 then 0 else 0x71)",
            "gather": ("| 0,x => (0,x) | n+1,x => let z := gather n x "
                       "(z.1 + (z.2%2)*2^(2^n-1), nextByte z.2)"),
            "collect": "| 0,_ => [] | n+1,x => let z := gather 7 x z.1 :: collect n z.2",
            "injections": "collect 24 1",
        },
        "Pairs": {
            **{key: "⟨" + ",".join(map(str, fields)) + "⟩" for key, fields in LAYOUTS.items()},
            "incoming": "| .first => publicLayout | .one | .bridge => stageOne | .two | .last => stageTwo",
            "outgoing": "| .first | .one => stageOne | .bridge | .two => stageTwo | .last => publicLayout",
        },
        "Challenge": {
            "payload": "little 20 a.val ++ little 20 b.val ++ little 32 hash.val",
            "padding": "[31] ++ List.replicate 62 0 ++ [128]",
            "validSalts": "a.val < 2^160 ∧ b.val < 2^160",
            "readBlock": ("eight s.u0 ++ eight s.v0 ++ (eight s.col4).take 4 ++ "
                          "eight s.u1 ++ eight s.v1 ++ (eight s.col4).drop 4 ++ "
                          "eight s.u2 ++ eight s.v2 ++ four s.col14 ++ eight s.u3"),
            "accept": f"if h : w.val < {LIMIT} then some ⟨w.val, h⟩ else none",
        },
        "Sponge": {
            "after": "| 0 => permute initial | n+1 => permute (after permute initial n)",
            "rounds": ("| 0 => save (permute (restore (initial r))) "
                       "| n+1 => save (permute (restore (rounds permute r n)))"),
            "squeeze": "fun r n => view (rounds permute r n)",
            "shake72": ("fun msg i => let s := after permute (loadBlock (msg ++ padding)) (i / 136) "
                        "(extract s)[i % 136]?.getD 0"),
        },
    }[module]
    for name, expected in expressions.items():
        declarations = re.findall(rf"^(?:private )?def {name}\b.*(?:\n[ \t]+.*)*", text, re.M)
        same(len(declarations), 1, f"{module}.{name}")
        declaration = declarations[0]
        if expected.startswith("|"):
            actual = declaration[declaration.index("|"):]
        else:
            actual = declaration.split(":=", 1)[1]
        token = r"[\w']+|[^\s]"
        same(re.findall(token, actual), re.findall(token, expected), f"Lean expression {name}")
    return sorted(expressions)


def lean_bindings(c, tables):
    """Require the same literal tables and named proof boundaries in the checkout."""
    values = {
        "rotConstants": [(int(n[2:]), d) for n, d in c.k.items() if n.startswith("rd")],
        "rhoOffsets": OFFSETS, **tables, "standardConstants": RC,
        "packedConstants": list(c.constants["ROUND_CONSTANTS"]),
    }
    modules = {}
    for module, claims in (
            ("Lane", "pack_lanes split_lanes duplicate_lane swap_words words8 words4 rot_constants "
             "rot_one rot_pair split_pair_carry pair_xor pair_and pair_or pair_not pair_chi "
             "pair_chi_or pair_chi_and pair_chi_column"),
            ("Rounds", "theta_step rho_step chi_step iota_step round_correct tables_complete "
             "constant_alignment permutation_eq"),
            ("Tables", "rotations_eq injections_eq reference_eq release_eq"),
            ("Pairs", "save_fits restore_save columns_eq"),
            ("Challenge", "absorb_bytes readBlock_eq accept_iff ordered sampled"),
            ("Sponge", "project_bytes rounds_eq squeeze_eq common")):
        path = LEAN / f"Falcon{module}.lean"
        data = path.read_bytes()
        text = data.decode()
        scope = "HairyCairoSpec.Verify.Falcon." + ("Sampling" if module == "Challenge" else module)
        require("namespace " + scope in text, f"namespace {scope}")
        for claim in claims.split():
            require(re.search(rf"^theorem {claim}\b", text, re.M), f"missing Lean theorem {claim}")
        for name, want in values.items():
            if module == ("Lane" if name == "rotConstants" else "Rounds"):
                same(numeral_list(text, name, isinstance(want[0], tuple)), want, f"Lean table {name}")
        modules[scope] = {"sha256": sha256(data).hexdigest(), "theorems": claims.split(),
                          "definitions": lean_definitions(module, text, c.constants)}
    return {"tables": {k: len(v) for k, v in values.items()}, "sources": modules}


def reference(a):
    """Produce independent FIPS states in the encoding of each Cairo stage."""
    steps = []
    for i, rc in enumerate(RC):
        t, r, h = variant(i)
        a = theta(a)
        steps.append((t, after_theta(a, i)))
        a = rho_pi(a)
        steps.append((r, after_rho(a, i)))
        a = chi_iota(a, rc)
        if i == 23:
            main, tail = after_chi(a, i)
            steps.extend(((h, main), ("chi_row4", tail)))
        else:
            steps.append((h, after_chi(a, i)))
    return a, steps


def compare_steps(got, steps):
    same(len(got), len(steps), "round trace length")
    for j, (actual, expected) in enumerate(zip(got, steps, strict=True)):
        same(actual, expected, f"round {min(23, j//3)} {expected[0]}")


def replay(c):
    samples = [(0,) * 25, (MASK,) * 25, tuple(range(25)),
               tuple(1 << ((3*i+59) % 64) for i in range(25))]
    samples.extend(tuple(int.from_bytes(sha256(f"Keccak-f public {seed} {i}".encode()).digest()[:8],
                                       "little") for i in range(25)) for seed in range(4))
    digest = sha256()
    for a in samples:
        c.trace.clear()
        c.states.clear()
        got = c.call("keccak_f1600", a)
        expected, steps = reference(a)
        compare_steps(c.trace, steps)
        same(got, expected, "permutation output")
        same(c.states, [(encoded(a), encoded(expected))], "public state packing")
        digest.update(b"".join(w.to_bytes(8, "little") for w in got))
    return {"public_states": len(samples), "permutations": len(samples),
            "rounds": len(samples)*24, "stage_checks": len(samples)*73,
            "output_sha256": digest.hexdigest()}


def input_lanes(message, a, b):
    raw = a.to_bytes(20, "little") + b.to_bytes(20, "little") + message.to_bytes(32, "little")
    padded = raw + b"\x1f" + bytes(RATE - len(raw) - 2) + b"\x80" + bytes(200 - RATE)
    lanes = tuple(int.from_bytes(padded[i:i+8], "little") for i in range(0, 200, 8))
    return raw, lanes


def sampling_layout(c):
    """Check every source byte position and every stream word position."""
    class Absorbed(Exception):
        pass

    saved = c.call

    def stop(name, *args):
        if name == "keccak_f1600_packed":
            raise Absorbed(args[0])
        return saved(name, *args)

    c.call = stop
    try:
        for pos in range(72):
            v = bytearray(72)
            v[pos] = 7 if pos == 71 else 255
            args = tuple(int.from_bytes(part, "little") for part in (v[40:], v[:20], v[20:40]))
            try:
                c.call("hash_to_point_shake_512", *args)
            except Absorbed as exc:
                same(exc.args[0], encoded(input_lanes(*args)[1]), f"input byte {pos}")
            else:
                raise Mismatch("missing first permutation")
    finally:
        c.call = saved
    # Distinct tag in each of the 100 words. Only tags in rate lanes 0..16
    # are in scope. Exercise every possible stopping point inside the block.
    tags = [0x0201 + 257*i for i in range(100)]
    data = b"".join(w.to_bytes(2, "big") for w in tags)
    lanes = tuple(int.from_bytes(data[i:i+8], "little") for i in range(0, 200, 8))
    for space in range(69):
        out = [0] * (512-space)
        c.call("read_block", encoded(lanes), out)
        same(out, [0] * (512-space) + tags[:space], f"rate layout with {space} slots")
    out = []
    for n in (0, 12288, 12289, LIMIT-1, LIMIT, 65535):
        c.call("push_word_checked", n, out)
    same(out, [0, 12288, 12289, LIMIT-1], "raw word boundary")
    bad = 1 << 160
    c.states.clear()
    for a, b in ((0, bad), (bad, 0), (P-1, P-1)):
        same(c.call("hash_to_point_shake_512", 0, a, b), None, "invalid salt")
    same(c.states, [], "invalid inputs must not enter the permutation")


def sampling(c, files, vectors):
    sampling_layout(c)
    # Include the release's own multiblock vector as well as an independent
    # hashlib reference. The release stores raw words before reduction.
    _, fixture = body(files[HASH], "test_hash_to_point_raw_multiblock_boundary_vector")
    boundary = tuple(int(re.search(rf"let\s+{k}:\s*felt252\s*=\s*(\d+);", fixture)[1])
                     for k in ("message_hash", "salt_a", "salt_b"))
    raw, = re.findall(r"let\s+expected:\s*\[u32;\s*512\]\s*=\s*\[([^]]+)\];", fixture)
    fixture_words = [int(w) for w in raw.strip().rstrip(",").split(",")]
    same(len(fixture_words), 512, "published raw word count")
    samples = {"zero": ((0, 0, 0), None), "small": ((3, 1, 2), None),
               "maximum": ((P-1, (1 << 160)-1, (1 << 160)-1), None),
               "release-boundary": (boundary, None), **vectors}
    same(len(samples), 10, "SHAKE cases")
    results = []
    for label, (args, key_hash) in samples.items():
        data, lanes = input_lanes(*args)
        stream = shake_256(data).digest(RATE*16)
        expected, used = [], 0
        for i in range(0, len(stream), 2):
            word = int.from_bytes(stream[i:i+2], "big")
            if word < LIMIT:
                expected.append(word)
                if len(expected) == 512:
                    used = i//2 + 1
                    break
        same(len(expected), 512, "insufficient reference words")
        blocks = (used+67)//68
        c.states.clear()
        c.trace.clear()
        actual = c.call("hash_to_point_shake_512", *args)
        same(actual, expected, "raw SHAKE words")
        same(len(c.states), blocks, "squeeze count")
        same(len(c.trace), blocks*73, "hash permutation steps")
        for i, (before, after) in enumerate(c.states):
            same(before, encoded(lanes), f"input state {i}")
            lanes, steps = reference(lanes)
            compare_steps(c.trace[73*i:73*(i+1)], steps)
            same(after, encoded(lanes), f"output state {i}")
            rate = b"".join(v.to_bytes(8, "little") for v in lanes[:17])
            same(rate, stream[RATE*i:RATE*(i+1)], f"hashlib squeeze {i}")
        if args == boundary:
            same(actual, fixture_words, "release multiblock vector")
            require(LIMIT-1 in actual and blocks > 8, "boundary vector lost")
        entry = {"name": label, "input_sha256": sha256(data).hexdigest(), "blocks": blocks,
                 "shake_bytes_consumed": 2*used, "rejected_before_completion": used-512,
                 "accepted": len(expected),
                 "words_be_sha256": sha256(b"".join(v.to_bytes(2, "big") for v in actual)).hexdigest()}
        if key_hash is not None:
            entry.update(message=hex(args[0]), public_key_felts_be_sha256=key_hash)
        results.append(entry)
    return {"input_bytes_checked": 72, "rate_words_checked": 68, "completion_positions": 69,
            "invalid_salts": 3, "rejection_bound": LIMIT, "release_vector_words": len(fixture_words),
            "fixture_messages": len(vectors), "fixture_keys": len({k for _, k in vectors.values()}),
            "permutations": sum(x["blocks"] for x in results), "vectors": results}


def negative_controls(files):
    """Bypass the release pin only for deliberately mutated in-memory bodies."""
    changes = (
        ("iota_constant", SHAKE, "0x40000000000000000000000000000000,", "1,"),
        ("rotation_divisor", SHAKE, "rd6: 0x400000000000000,", "rd6: 1,"),
        ("rotation_multiplier", SHAKE, "let m: UnitInt<64> = 64;", "let m: UnitInt<64> = 63;"),
        ("pair_dispatch", SHAKE, "rotl1_pair_ll(xa, xb, bo)", "rotl1_pair_ll(xb, xa, bo)"),
        ("pair_carry", SHAKE, "upcast(add(q, p))", "upcast(add(q, t))"),
        ("unrecognized_call", SHAKE, "rot62(a00, k.rd62)", "unknown(a00, k.rd62)"),
        ("first_theta", SHAKE, "u2 ^ not_di", "u2 ^ di"),
        ("theta1", SHAKE, "e2 ^ n20", "e2 ^ d20"),
        ("theta2", SHAKE, "e2 ^ not_ee", "e2 ^ ee"),
        ("last_theta", SHAKE, "col14 ^ not_dj", "col14 ^ dj"),
        ("rho1_lane", SHAKE, "rot62(a00, k.rd62)", "rot62(a01, k.rd62)"),
        ("rho2_rotation", SHAKE, "rot20(e0_lo, k.rd20)", "rot28(e0_lo, k.rd28)"),
        ("chi1_pair", SHAKE, "q031 | q042", "q031 & q042"),
        ("chi2_pair", SHAKE, "p01_03 | p02_04", "p01_03 & p02_04"),
        ("final_row", SHAKE, "andn64(b20, b21,", "andn64(b21, b20,"),
        ("round_bridge", SHAKE, "while round != 15", "while round != 14"),
        ("domain", HASH, "pack_lanes(l4, 0x1f)", "pack_lanes(l4, 0x06)"),
        ("byte_swap", HASH, "even * 65535", "even * 65534"),
        ("rate_order", HASH, "read_pair_checked(u1,", "read_pair_checked(v1,"),
        ("threshold", HASH, "constrain::<Word16, 61445>", "constrain::<Word16, 61444>"),
        ("cutoff", HASH, "out.len() != COEFFICIENT_COUNT", "out.len() == COEFFICIENT_COUNT"),
        ("salt_index", "verifier_impls.cairo", "salt_a = *signature.at(PUBLIC_KEY_FELTS);",
         "salt_a = *signature.at(PUBLIC_KEY_FELTS + 1);"),
    )
    rejected = []
    for label, file, old, new in changes:
        require(old in files[file] and old != new, f"missing control target {label}")
        changed = {**files, file: files[file].replace(old, new, 1)}
        try:
            if file == SHAKE:
                stages(Interpreter(changed, abstract=True))
            elif file == HASH:
                sampling_layout(Interpreter(changed))
            else:
                challenge_slots(changed)
        except Mismatch:
            rejected.append(label)
            continue
        raise Mismatch(f"accepted change to {label}")
    return rejected


def check(source: Path, controls: bool = False) -> dict:
    files, digests, root = sources(source)
    challenge_slots(files)
    vectors = public_vectors(root, digests)
    c = Interpreter(files, abstract=True)
    tables = stages(c)
    links = lean_bindings(c, tables)
    c.abstract = False
    c.calls.clear()
    traces = replay(c)
    squeeze = sampling(c, files, vectors)
    same(sorted(c.calls), sorted(c.functions), "interpreter function coverage")
    ast = json.dumps(c.functions, sort_keys=True, separators=(",", ":")).encode()
    return {
        "format": "hc-falcon-rounds/v1",
        "status": "matched",
        "evidence": "independent Python source, symbolic lane and public replay checks",
        "repository": REPO, "revision": REVISION, "source_sha256": SOURCE_SHA256,
        "files_sha256": digests, "source_ast_sha256": sha256(ast).hexdigest(),
        "interpreted_functions": len(c.calls), "lean": links,
        "schedule": {
            "rounds": 24, "specialized_rotations": sorted(SPECIAL),
            "generic_rotations": sorted(GENERIC), "dispatch_leaves": [8, 16, 8],
            "theta": list(THETA), "rho_pi": tables, "chi": [*CHI, "chi_row4"],
            "stages": [variant(i) for i in range(24)], "angles": [angle(i) for i in range(25)],
            "inverted_internal_lanes": sorted(INTERNAL),
        },
        "fips202": traces, "shake256": squeeze,
        "negative_controls": negative_controls(files) if controls else None,
        "scope": [
            "The pinned public SHAKE path through raw 512-word rejection sampling.",
            "Public keys identify fixtures only. Hash-to-point uses the salt and message.",
            "Symbolic stage identities use explicitly matched arithmetic helper expressions.",
            "Public replays independently compare each squeeze against hashlib.shake_256.",
            "Lean bindings compare selected expressions, literal tables and theorem names. "
            "This tool does not check proofs.",
            "No claim about arbitrary Cairo semantics, compiled code, or cost follows from this check.",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", "--ecosystem", type=Path, required=True,
                        help="pinned Cairo Contracts checkout, src directory, or ecosystem work directory")
    parser.add_argument("--report", "--out", type=Path, help="write JSON here instead of stdout")
    parser.add_argument("--negative-controls", action="store_true",
                        help="also reject in-memory mutations after source pinning")
    args = parser.parse_args()
    try:
        report = check(args.source, args.negative_controls)
        text = json.dumps(report, sort_keys=True, indent=2) + "\n"
        if args.report:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(text, encoding="utf-8")
            print(f"Falcon SHAKE source match at {REVISION}, {report['interpreted_functions']} functions, "
                  f"24 rounds, {len(report['shake256']['vectors'])} public sampling vectors")
        else:
            sys.stdout.write(text)
    except (OSError, AttributeError, IndexError, KeyError, TypeError, ValueError, ArithmeticError,
            RecursionError, BreakLoop, ReturnNone) as exc:
        print(f"Falcon SHAKE source mismatch: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
