"""Specialize the published SLH-DSA decoder's ordered fold over groups of 8 felts."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

LANES = Path("crates/slh_dsa_128s/src/lanes.cairo")
PIN = "47966822d6929c8ef01f08b9d2730c5d6529e5b1bf99ce1581327970d0324768"


def original(root):
    data = (root / LANES).read_bytes()
    if sha256(data).hexdigest() != PIN:
        raise ValueError("expected the exact published decoder")
    return data.decode()


def names(start, size):
    return ",".join(f"f{i}" for i in range(start, start + size))


@dataclass(frozen=True)
class Decode:
    # Each block consumes 8 canonical 248-bit words and emits 31 little-endian u64s.
    batch: int
    boxed: bool

    def chunks(self):
        if not 1 <= self.batch <= 31:
            raise ValueError("invalid batch")
        return schedule(31, self.batch)

    def lower(self, source):
        chunks = self.chunks()
        check_schedule(31, chunks)
        width = 8 * self.batch
        arg = f"@Box<[felt252;{width}]>" if self.boxed else f"[felt252;{width}]"
        value = "(*g).unbox()" if self.boxed else "g"
        helper = [f"fn batch(ref out:Array<u64>,v:Dv,g:{arg}) {{", f"let [{names(0, width)}]={value};"]
        for j in range(0, width, 8):
            helper.append(f"if !g8([{names(j, 8)}],ref out,v) {{ return; }}")
        helper.append("}")
        a = source.index("fn group48(")
        b = source.index("#[inline(always)]", a)
        source = source[:a] + "\n".join(helper) + "\n" + source[b:]
        a = source.index("let packed:@Box<SignatureFelts>")
        b = source.index("let ws=if ws.len()", a)
        prefix, suffix = source[:a], source[b:]
        body = ["let v=Dv { d64:d,d120:ops.d120 };", "let mut ws:Array<u64>=array![];"]
        if self.boxed:
            body += ["if sig.len()!=254 { return false; }", "let mut rest=sig;"]
        else:
            body += [
                source[a : source.index("\n", a)],
                f"let SignatureFelts {{{names(0, 254)}}}=(*packed).unbox();",
            ]
        start = 0
        for i, n in enumerate(chunks):
            x = f"[{names(start, n * 8)}]"
            if self.boxed:
                body.append(
                    f"let b{i}=match rest.multi_pop_front::<{n * 8}>() "
                    "{ Some(x)=>x,None=>{return false;} };"
                )
                x = f"b{i}" if n == self.batch else f"(*b{i}).unbox()"
            if n == self.batch:
                body.append(f"batch(ref ws,v,{x});")
            else:
                body.append(f"let _ok{i}=group8({x},ref ws,v);")
            start += n * 8
        tail = f"[{names(start, 6)}]"
        if self.boxed:
            body.append("let end=match rest.multi_pop_front::<6>() { Some(x)=>x,None=>{return false;} };")
            tail = "(*end).unbox()"
        body.append(f"let _k6=tail6({tail},ref ws,v);")
        return prefix + "\n".join(body) + "\n" + suffix


def schedule(size, width):
    """Pure sequential fold or unrolled groups with a scalar tail."""
    if size < 0 or width <= 0:
        raise ValueError("invalid size or width")
    whole, rest = divmod(size, width)
    return [width] * whole + [1] * rest


def check_schedule(size, widths):
    if any(w <= 0 for w in widths) or sum(widths) != size:
        raise ValueError("schedule must cover exactly the input")


def reduction(op, width):
    """Lower an ordered felt252 sum to Cairo before stock Sierra compilation."""
    if op != "felt252_sum" or width not in (1, 4, 8):
        raise ValueError("only pure field addition is supported")
    body = [
        f"#[inline(never)]\nfn reduce_{width}(mut xs:Span<felt252>)->felt252 {{",
        "let mut acc:felt252=0;",
    ]
    if width > 1:
        body += [
            f"while let Some(chunk)=xs.multi_pop_front::<{width}>() {{",
            f"let [{names(0, width)}]=(*chunk).unbox();",
            "acc += " + "+".join(f"f{i}" for i in range(width)) + ";",
            "}",
        ]
    body += ["for x in xs {acc += *x;}", "acc", "}"]
    return "\n".join(body)


def reduction_tests():
    for width in (1, 4, 8):
        yield reduction("felt252_sum", width)
        for n in (0, 1, 9, 256):
            check_schedule(n, schedule(n, width))
            yield f"""#[test]
fn reduce_{width}_{n}() {{
    let mut xs: Array<felt252> = array![];
    let mut i:u32=0;
    while i != {n} {{xs.append(i.into()); i+=1;}}
    assert!(reduce_{width}(xs.span())=={n * (n - 1) // 2});
}}"""
