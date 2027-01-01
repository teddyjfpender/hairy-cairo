"""Typed bit-interval search for the SLH-DSA g8 decoder. No hash operations."""

from __future__ import annotations

import itertools
from functools import lru_cache
from heapq import heappop, heappush


# A value denotes exactly [start,end) of the input bit stream, LSB first.
# Width is part of its type. Equal slices share an e-class. Only consider
# boundaries used by the original input or the required output words.
def saturate(inputs, outputs):
    if inputs[0] != outputs[0] or inputs[-1] != outputs[-1]:
        raise ValueError("different streams")
    points = sorted(set(inputs + outputs))
    graph = {(a, b): {("input", i)} for i, (a, b) in enumerate(itertools.pairwise(inputs))}
    while True:
        count = sum(map(len, graph.values()))
        for a, b in list(graph):
            for k in points:
                if a < k < b and max(b - k, k - a) <= 128:
                    graph.setdefault((a, k), set()).add(("low", (a, b), k - a))
                    graph.setdefault((k, b), set()).add(("high", (a, b), k - a))
                if b < k and k - a <= 192 and (b, k) in graph:
                    graph.setdefault((a, k), set()).add(("join", (a, b), (b, k)))
        if count == sum(map(len, graph.values())):
            return graph


def transitions(state, graph):
    for i, (a, b) in enumerate(itertools.pairwise(state)):
        if i + 2 < len(state):
            e = state[i + 2]
            if ("join", (a, b), (b, e)) in graph.get((a, e), ()):
                yield state[: i + 1] + state[i + 2 :], ("join", i, b - a)
        for lo, mid in sorted(graph):
            if lo == a and ("low", (a, b), mid - a) in graph[lo, mid]:
                yield state[: i + 1] + (mid,) + state[i + 1 :], ("split", i, mid - a)


@lru_cache(maxsize=64)
def plan(carry, mode):
    # B uses 64-bit splits. C searches the full grammar of byte-aligned
    # splits at these boundaries and prices both outputs of a split together.
    if carry not in range(8, 57, 8) or mode not in ("B", "C"):
        raise ValueError("unsupported region")
    boundaries = (0, carry, carry + 128, carry + 248)
    goal = tuple(range(0, 257, 64)) + ((carry + 248,) if carry > 8 else ())
    graph = saturate(boundaries, goal)
    pending = [(0, boundaries, ())]
    seen = set()
    while pending:
        cost, state, steps = heappop(pending)
        if state in seen:
            continue
        seen.add(state)
        if state == goal:
            return steps
        for after, op in transitions(state, graph):
            kind, i, width = op
            if mode == "B" and kind == "split" and width != 64:
                continue
            # Heuristic only. Measure each resulting class through Foundry.
            weight = 2 if kind == "join" else 10 + (width != 64)
            if mode != "B" and kind == "split" and state[i + 1] - state[i] > 128:
                weight += 4
            heappush(pending, (cost + weight, after, steps + (op,)))
    raise ValueError("no plan")


def replay(carry, steps, start=0):
    """Independent symbolic check using bit identities, with no sampling or cost model."""
    if carry not in range(8, 57, 8):
        raise ValueError("bad carry")
    bits = list(range(start, start + carry + 248))
    values = [bits[:carry], bits[carry : carry + 128], bits[carry + 128 :]]
    for kind, i, shift in steps:
        if not 0 <= i < len(values) or shift <= 0:
            raise ValueError("bad operand")
        x = values[i]
        if kind == "split" and 0 < shift < len(x) and max(shift, len(x) - shift) <= 128:
            values[i : i + 1] = [x[:shift], x[shift:]]
        elif (
            kind == "join" and shift == len(x) and i + 1 < len(values) and len(x) + len(values[i + 1]) <= 192
        ):
            values[i : i + 2] = [x + values[i + 1]]
        else:
            raise ValueError("ill-typed step")
    if values != [bits[i : i + 64] for i in range(0, len(bits), 64)]:
        raise ValueError("wrong output lanes")
    return values


def mask(n):
    return hex((1 << n) - 1)


def emit(j, mode):
    carry = 64 - 8 * j
    steps = plan(carry, mode)
    replay(carry, steps)
    out = [f"let (h{j},l{j})=match fsplit(f{j}) {{ Option::Some(x)=>x,Option::None=>{{ return false; }} }};"]
    parts = [(f"d{j - 1}_t", carry), (f"l{j}", 128), (f"h{j}", 120)]
    for k, (kind, i, shift) in enumerate(steps):
        x, n = parts[i]
        t = f"p{j}_{k}"
        power = hex(1 << shift)
        if kind == "join":
            y, m = parts[i + 1]
            scale = hex(((1 << m) - 1) << shift)
            out.append(
                f"let {t}=ba::<_,_,{mask(n + m)}>({x},bm::<_,_,{scale}>({y},"
                f"upcast::<UnitInt<{power}>,UnitInt<{power}>>({power})));"
            )
            parts[i : i + 2] = [(t, n + m)]
        else:
            d = "v.d64" if shift == 64 else power
            out.append(f"let ({t}h,{t}l)=bd::<_,{power},{mask(n - shift)},{mask(shift)}>({x},{d});")
            parts[i : i + 1] = [(t + "l", shift), (t + "h", n - shift)]
    out += [f"out.append(upcast({x}));" for x, _ in parts[:4]]
    if len(parts) > 4:
        out.append(f"let d{j}_t={parts[4][0]};")
    return "\n".join(out) + "\n"


def check_group(mode):
    # Three lanes and the low seven bytes of the next lane come from f0.
    words = [list(range(i, i + 64)) for i in range(0, 192, 64)]
    pending = list(range(192, 248))
    for j in range(1, 8):
        width = len(pending)
        if width != 64 - 8 * j or pending != list(range(64 * len(words), 248 * j)):
            raise ValueError("incoming carry width or position")
        outputs = replay(width, plan(width, mode), start=64 * len(words))
        words.extend(outputs[:4])
        pending = outputs[4] if len(outputs) > 4 else []
    if pending or words != [list(range(i, i + 64)) for i in range(0, 1984, 64)]:
        raise ValueError("decoder must emit exactly 31 ordered lanes")


def lower(src, mode, last_only=False, keep_last=False):
    check_group(mode)
    if keep_last and last_only:
        raise ValueError("empty region")
    a = src.index("let d7_b:bytes31" if last_only else "let (d1_hc,d1_l)=")
    b = src.index("let d7_b:bytes31" if keep_last else "true\n}", a)
    return (
        src[:a]
        + "".join(emit(i, mode) for i in range(7 if last_only else 1, 7 if keep_last else 8))
        + src[b:]
    )
