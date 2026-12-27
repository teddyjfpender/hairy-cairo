"""Propose the kinds of the cells that a Cairo program uses, for the check `Cells.ok` in Lean.

Nothing here is trusted: the proposal says what each cell holds at each instruction (a number, or an address into one
of a few kinds of memory), and Lean checks it (docs/spec/23-machine-models.md, section 23.7). If the program is outside the
check, `Refusal` says at which instruction and why.
"""
from __future__ import annotations

from heapq import heapify, heappop, heappush
import sys

sys.setrecursionlimit(20000)
PRIME = 2**251 + 17 * 2**192 + 1
LOW = 16  # cells below an address that a program may read
MOST = 24  # cases of one instruction in one function
AHEAD = 64  # cells above `ap` that an instruction may have written before `ap` passes them


class Refusal(Exception):
    """The program is outside the check."""


class Instr:
    """One decoded word. `d`, `a` and `b` are (register, offset)."""
    __slots__ = ("d", "a", "op1", "off2", "res", "pc", "ap", "op", "ext", "imm", "size")

    def __init__(self, word, following):
        o = [(word >> 16 * k & 0xffff) - 2**15 for k in range(3)]
        f = word >> 48
        self.ext = f >> 15
        self.d = ("f" if f & 1 else "a", o[0])
        self.a = ("f" if f & 2 else "a", o[1])
        self.off2 = o[2]
        self.op1 = {0: "op0", 1: "imm", 2: "f", 4: "a"}[f >> 2 & 7]
        self.res = {0: "op1", 1: "add", 2: "mul"}[f >> 5 & 3]
        self.pc = {0: "next", 1: "jump", 2: "rel", 4: "jnz"}[f >> 7 & 7]
        self.ap = {0: 0, 1: "add", 2: 1}[f >> 10 & 3]
        self.op = {0: "nop", 1: "call", 2: "ret", 4: "eq"}[f >> 12 & 7]
        self.imm = None
        self.size = 1
        if self.op1 == "imm":
            self.size = 2
            self.imm = following % PRIME
            if self.imm > PRIME // 2:
                self.imm -= PRIME


class Kinds:
    """Unknown kinds, solved by unification. A kind is a number, or an address of cells of one kind."""

    def __init__(self):
        self.up, self.tag, self.elem = [], [], []

    def new(self, tag=None):
        self.up.append(len(self.up))
        self.tag.append(tag)
        self.elem.append(None)
        return len(self.up) - 1

    def find(self, x):
        while self.up[x] != x:
            self.up[x] = self.up[self.up[x]]
            x = self.up[x]
        return x

    def join(self, x, y):
        todo, changed = [(x, y)], False
        while todo:
            x, y = map(self.find, todo.pop())
            if x == y:
                continue
            changed = True
            if self.tag[x] is None:
                x, y = y, x
            if self.tag[y] is not None and self.tag[x] != self.tag[y]:
                raise Refusal("a cell is used as a number and as an address")
            if self.elem[y] is not None:
                if self.elem[x] is None:
                    self.elem[x] = self.elem[y]
                else:
                    todo.append((self.elem[x], self.elem[y]))
            self.up[y] = x
        return changed

    def number(self, x):
        return self.set(x, "n")

    def address(self, x):
        changed = self.set(x, "p")
        x = self.find(x)
        if self.elem[x] is None:
            self.elem[x] = self.new()
        return changed

    def set(self, x, tag):
        x = self.find(x)
        if self.tag[x] == tag:
            return False
        if self.tag[x] is not None:
            raise Refusal("a cell is used as a number and as an address")
        self.tag[x] = tag
        return True


class Program:
    """The functions that `entries` reach, and what they do to `ap`."""

    def __init__(self, words, entries):
        self.words, self.entries = words, list(entries)
        self.code, self.owner, self.dist, self.preds = {}, {}, {}, {}
        self.growth, self.returns, self.calls = {}, {}, {}
        self.scan()

    def at(self, o):
        if o not in self.code:
            if not 0 <= o < len(self.words):
                raise Refusal("a jump out of the code")
            try:
                self.code[o] = Instr(self.words[o] % PRIME, self.words[o + 1] if o + 1 < len(self.words) else 0)
            except KeyError:
                raise Refusal("a word that is no instruction") from None
            self.supported(o, self.code[o])
        return self.code[o]

    @staticmethod
    def supported(o, i):
        if i.ext:
            raise Refusal("an opcode extension (Blake2s or QM31)")
        if i.op == "call" and i.op1 != "imm":
            raise Refusal("a call to a computed address")
        if i.op in ("nop",) and i.pc == "jump":
            raise Refusal("a jump to an absolute address")
        if i.op == "nop" and i.op1 != "imm" and not (i.pc == "rel" and i.op1 in ("a", "f") and i.ap != "add"):
            raise Refusal("a computed move of ap" if i.ap == "add" else "a computed jump")
        if i.op == "eq" and i.op1 == "op0" and i.off2 < -LOW:
            raise Refusal("a read far below an address")

    def next(self, o):
        """The successors in the same function, with the change of `ap`. None is an unknown change."""
        i = self.at(o)
        if i.op == "ret" or self.fails(i):
            return []
        if i.op == "call":
            g = self.growth.get(o + i.imm, "none yet")
            return [] if g == "none yet" else [(o + 2, None if g is None else g + 2)]
        move = i.imm if i.ap == "add" else i.ap
        if move < 0:
            raise Refusal("ap moves back")
        if i.pc == "next":
            return [(o + i.size, move)]
        if i.pc == "rel":
            if i.op1 != "imm":  # a table: the jumps that follow
                q, table = o + 1, []
                while (j := self.at(q)).op == "nop" and j.pc == "rel" and j.op1 == "imm" and j.ap == 0:
                    table.append((q, move))
                    q += 2
                if not table:
                    raise Refusal("a computed jump")
                return table
            return [(o + i.imm, move)]
        return [(o + i.size, move), (o + i.imm, move)]

    @staticmethod
    def fails(i):
        """`[x] = [x] + 1` holds for no value. The compiler writes it where a run must not go on."""
        return i.op == "eq" and i.res == "add" and i.op1 == "imm" and i.d == i.a and i.imm % PRIME != 0

    def scan(self):
        todo = []

        def reach(o, fn, d):
            if self.owner.setdefault(o, fn) != fn:
                raise Refusal("code that two functions share")
            old = self.dist.get(o, "new")
            new = d if old == "new" or old == d else None
            if old == "new" or new != old:
                self.dist[o] = new
                todo.append(o)
        for e in self.entries:
            reach(e, e, 0)
        while todo:
            o = todo.pop()
            i, fn, d = self.at(o), self.owner[o], self.dist[o]
            if i.op == "call":
                c = o + i.imm
                if c not in self.owner:
                    reach(c, c, 0)
                elif self.owner[c] != c:
                    raise Refusal("a call into a function")
                self.calls.setdefault(c, set()).add(o)
            if i.op == "ret":
                self.returns.setdefault(fn, set()).add(o)
                old = self.growth.get(fn, "new")
                new = d if old in ("new", d) else None
                if old == "new" or old != new:
                    self.growth[fn] = new
                    todo.extend(self.calls.get(fn, ()))
                continue
            for p, move in self.next(o):
                reach(p, fn, None if d is None or move is None else d + move)
        for o in self.owner:
            for p, _ in self.next(o):
                self.preds.setdefault(p, []).append(o)

    # Keys: ("f", x) is [fp + x], and ("a", y) is [ap + y] where the distance of both registers is not known.
    def key(self, o, cell):
        r, x = cell
        d = self.dist[o]
        return ("f", x + d) if r == "a" and d is not None else (r, x)

    def above(self, o, key):
        """The distance above `ap`, or None below it."""
        r, x = key
        y = x if r == "a" else None if self.dist[o] is None else x - self.dist[o]
        return y if y is not None and y >= 0 else None

    def back(self, o, p, move, key):
        """A cell at the successor `p`, as a cell at `o`. After a call it can be a cell that the function returns."""
        r, x = key
        if self.code[o].op != "call":
            if r == "a":
                return "own", self.key(o, ("a", x + move))
            return "own", key
        d = self.dist[o]
        if r == "f":
            if d is None or x < d:
                return "own", key
            y = None if self.dist[p] is None else x - self.dist[p]
        else:
            y = x
            if move is not None and y + move < 0:
                return "own", self.key(o, ("a", y + move))
        if y is None:
            raise Refusal("a local variable above an unknown change of ap")
        return ("fresh", None) if y >= 0 else ("returned", y)

    def uses(self, o):
        i = self.code[o]
        if self.fails(i):
            return []
        if i.op == "eq":
            cells = [i.d]
            if not (i.res == "op1" and i.op1 != "op0"):
                cells.append(i.a)
            if i.op1 in ("a", "f"):
                cells.append((i.op1, i.off2))
            return [self.key(o, c) for c in cells]
        if i.pc == "rel" and i.op1 != "imm":
            return [self.key(o, (i.op1, i.off2))]
        return [self.key(o, i.d)] if i.pc == "jnz" else []


class Proposal:
    """What each cell holds at each instruction, for the functions that `entries` reach.

    A node is an instruction with the known values of some cells, the tags of enums. So a cell can hold an address in one
    variant and a zero in another."""

    def __init__(self, words, entries, arguments=None, wide=0, prices=None):
        self.p = Program(words, entries)
        self.prices = prices  # the offset of the cell with the address of the table of prices
        self.wide = wide  # so many result cells of every function count as tags
        self.need = self.live(self.p.uses)
        self.tags = self.live(self.tested)
        self.settle()
        self.explore()
        self.solve(arguments or {})
        self.write()

    def tested(self, o):
        i = self.p.code[o]
        if i.op == "eq" and i.op1 == "op0" and self.prices is not None:
            return [self.p.key(o, i.a)]
        return self.p.uses(o) if i.op == "nop" else []

    def live(self, uses):
        """The cells that something reads later, with the cells that a function has to return."""
        p, todo, queued = self.p, [-o for o in self.p.owner], set(self.p.owner)
        heapify(todo)

        def again(places):
            for q in places:
                if q not in queued:
                    queued.add(q)
                    heappush(todo, -q)
        flow = uses == self.tested
        need = {o: set() for o in p.owner}
        demand = {f: set() for f in p.owner.values()}
        while todo:
            o = -heappop(todo)
            queued.discard(o)
            i, new = p.code[o], set(uses(o))
            if i.op == "ret":
                if flow:
                    new |= {p.key(o, ("a", -y)) for y in range(1, self.wide + 1)}
                new |= {p.key(o, ("a", y)) for y in demand[p.owner[o]]}
            if i.op == "call":
                new |= {p.key(o, ("a", x + 2)) for r, x in need[o + i.imm] if x < -2}
            for q, move in p.next(o):
                for key in need[q]:
                    where, at = p.back(o, q, move, key)
                    if where == "own":
                        above = p.above(o, at)
                        if above is None or above < AHEAD:
                            new.add(at)
                            if flow and i.op == "eq" and i.res == "op1" and i.op1 in ("a", "f") and at == p.key(o, i.d):
                                new.add(p.key(o, (i.op1, i.off2)))
                            if flow and i.op == "eq" and i.res == "add" and i.op1 == "imm" and at == p.key(o, i.d):
                                new.add(p.key(o, i.a))
                    elif where == "returned":
                        c = o + i.imm
                        if at not in demand[c]:
                            demand[c].add(at)
                            again(p.returns.get(c, ()))
            if not new <= need[o]:
                need[o] |= new
                again(p.preds.get(o, ()))
                if o == p.owner[o]:
                    again(p.calls.get(o, ()))
        if flow:
            self.tag_demand = demand
        else:
            self.demand = demand
        return need

    def settle(self):
        """Which cells have a kind before an instruction. The others are free: nothing has used them."""
        p = self.p
        self.settled = {o: None for o in p.owner}
        todo = []
        for f in set(p.owner.values()):
            self.settled[f] = {k for k in self.need[f] if k[1] < 0}
            todo.append(f)
        while todo:
            o = todo.pop()
            after = self.settled[o] | set(p.uses(o))
            for q, move in p.next(o):
                new = set()
                for key in self.need[q]:
                    where, at = p.back(o, q, move, key)
                    # A cell below an `ap` of unknown distance cannot be named as free, so it is settled here.
                    if where == "returned" or where == "own" and (at in after or key[0] == "a" and key[1] < 0):
                        new.add(key)
                # Every cell from `ap` on that something has used stays listed.
                for key in after if p.code[o].op != "call" else ():
                    y = key[1] if key[0] == "a" else None if p.dist[o] is None else key[1] - p.dist[o]
                    if y is not None and y >= move:
                        new.add(p.key(q, ("a", y - move)))
                self.need[q] |= new
                if self.settled[q] is None or not new <= self.settled[q]:
                    self.settled[q] = new | (self.settled[q] or set())
                    todo.append(q)

    def explore(self):
        """All nodes. An instance is a function with the known tags of its arguments, and a case is how it can return."""
        p = self.p
        self.edges, self.cases, self.count = {}, {}, {}
        waiting, todo = {}, []

        def node(inst, o, known):
            known = frozenset((k, v) for k, v in known.items() if k in self.tags[o])
            n = (inst, o, known)
            if n not in self.edges:
                k = self.count.get((inst, o), 0)
                if k >= MOST:
                    n = (inst, o, frozenset())
                    if n in self.edges:
                        return n
                self.count[inst, o] = k + 1
                self.edges[n] = {}
                todo.append(n)
            return n

        def start(f, known):
            inst = (f, frozenset((k, v) for k, v in known.items() if k in self.tags[f]))
            self.cases.setdefault(inst, [])
            return inst, node(inst, f, dict(inst[1]))
        self.starts = {e: start(e, {})[1] for e in p.entries}
        while todo:
            n = todo.pop()
            inst, o, known = n
            known, i = dict(known), p.code[o]

            def move_to(q, move, got, returned=()):
                new = {}
                for key in self.tags[q]:
                    where, at = p.back(o, q, move, key)
                    v = got.get(at) if where == "own" else dict(returned).get(at) if where == "returned" else None
                    if v is not None:
                        new[key] = v
                return node(inst, q, new)
            if i.op == "ret":
                case = {y: known[p.key(o, ("a", y))] for y in self.tag_demand[inst[0]] | {-y for y in range(1, self.wide + 1)}
                        if p.key(o, ("a", y)) in known}
                case = frozenset(case.items())
                self.edges[n] = {"case": case}
                if case not in self.cases[inst]:
                    self.cases[inst].append(case)
                    todo.extend(waiting.get(inst, ()))
                continue
            if i.op == "call":
                args = {("f", x): known[k] for r, x in self.tags[o + i.imm] if x < -2
                        for k in [p.key(o, ("a", x + 2))] if k in known}
                if self.prices is not None and ("f", -1) in self.tags[o + i.imm]:
                    args["f", -1] = ("code", o + 2)
                callee, first = start(o + i.imm, args)
                waiting.setdefault(callee, {})[n] = None
                out = {"callee": callee, "first": first}
                for q, move in p.next(o):
                    out["after"] = [move_to(q, move, known, case) for case in self.cases[callee]]
                self.edges[n] = out
                continue
            if i.op == "eq" and i.res == "op1" and i.op1 != "op0":
                v = i.imm % PRIME if i.op1 == "imm" else known.get(p.key(o, (i.op1, i.off2)))
                if v is not None:
                    known[p.key(o, i.d)] = v
            elif i.op == "eq" and i.res == "add" and i.op1 == "imm" and isinstance(known.get(p.key(o, i.a)), tuple):
                known[p.key(o, i.d)] = ("code", known[p.key(o, i.a)][1] + i.imm)
            nexts = p.next(o)
            if not nexts:
                self.edges[n] = {"next": []}
            elif i.pc == "jnz":
                key = p.key(o, i.d)
                zero = known.get(key)
                self.edges[n] = {"next": [
                    move_to(*nexts[0], {**known, key: 0}) if zero is None or zero == 0 else None,
                    move_to(*nexts[1], known) if zero != 0 else None]}
            elif i.pc == "rel" and i.op1 != "imm":
                v = known.get(p.key(o, (i.op1, i.off2)))
                target = [x for x in nexts if v is not None and x[0] == o + v]
                if not target:
                    raise Refusal("a jump table on an unknown tag", o)
                self.edges[n] = {"next": [move_to(*target[0], known)]}
            else:
                self.edges[n] = {"next": [move_to(*nexts[0], known)]}

    def v(self, *at):
        if at not in self.var:
            self.var[at] = self.kinds.new()
        return self.var[at]

    def solve(self, arguments):
        p = self.p
        self.kinds = k = Kinds()
        self.var = {}
        self.code = k.new("p")  # an address in the code
        k.elem[self.code] = k.new("n")
        self.table = k.new("p")  # the table of prices
        k.elem[self.table] = k.new("n")
        sums = []
        self.place = None

        def edge(o, m, move, key, old):
            """The kind of a cell after the step `old`, seen before it."""
            where, at = p.back(o, m[1], move, key)
            if where == "own" and (at in self.settled[o] or at in p.uses(o)):
                k.join(self.v(m, key), self.v(old, at))
            return at if where == "returned" else None
        try:
            for e, cells in arguments.items():
                self.place = e
                for x, tag in cells.items():
                    if ("f", x) in self.need[e]:
                        (k.address if tag == "p" else k.number)(self.v(self.starts[e], ("f", x)))
            for n in sorted(self.edges, key=lambda n: n[1]):
                inst, o, _ = n
                self.place, i, out = o, p.code[o], self.edges[n]
                if i.op == "ret":
                    for y in self.demand[inst[0]]:
                        k.join(self.v(inst, out["case"], y), self.v(n, p.key(o, ("a", y))))
                elif i.op == "call":
                    for r, x in self.need[o + i.imm]:
                        if x == -1:
                            k.join(self.v(out["first"], (r, x)), self.code)
                        elif x == -2:
                            raise Refusal("the frame pointer is used as a value")
                        elif x < 0:
                            k.join(self.v(out["first"], (r, x)), self.v(n, p.key(o, ("a", x + 2))))
                    for case, m in zip(self.cases[out["callee"]], out.get("after", ())):
                        for key in self.need[m[1]]:
                            y = edge(o, m, p.next(o)[0][1], key, n)
                            if y is not None:
                                k.join(self.v(m, key), self.v(out["callee"], case, y))
                else:
                    move = i.imm if i.ap == "add" else i.ap
                    for m in filter(None, out["next"]):
                        for key in self.need[m[1]]:
                            edge(o, m, move, key, n)
                if i.op != "eq" or p.fails(i):
                    if i.pc == "rel" and i.op1 != "imm":
                        k.number(self.v(n, p.key(o, (i.op1, i.off2))))
                    continue
                d = self.v(n, p.key(o, i.d))
                if i.op1 == "op0":
                    a = self.v(n, p.key(o, i.a))
                    if self.prices is not None and dict(n[2]).get(p.key(o, i.a)) == ("code", self.prices - i.off2):
                        k.join(a, self.code)
                        k.join(d, self.table)
                        continue
                    k.address(a)
                    k.join(d, k.elem[k.find(a)])
                    continue
                b = k.new("n") if i.op1 == "imm" else self.v(n, p.key(o, (i.op1, i.off2)))
                if i.res == "op1":
                    k.join(d, b)
                    continue
                a = self.v(n, p.key(o, i.a))
                if i.res == "mul":
                    for x in (d, a, b):
                        k.number(x)
                else:
                    sums.append((o, d, a, b))
            more = True
            while more:
                more = False
                for self.place, d, a, b in sums:
                    t = [k.tag[k.find(x)] for x in (d, a, b)]
                    if t[0] == "n":
                        more |= k.number(a) | k.number(b)
                    if t[1] == "n":
                        more |= k.join(d, b)
                    if t[2] == "n":
                        more |= k.join(d, a)
                    if t[1] == "p":
                        more |= k.number(b)
                    if t[2] == "p":
                        more |= k.number(a)
        except Refusal as e:
            raise Refusal(f"{e}", self.place) from None

    def write(self):
        """The certificate as JSON (`hc-cells/v1`)."""
        p, k = self.p, self.kinds
        code, regions, order, moves = k.find(self.code), {}, [], [2]

        def kind(x):
            x = k.find(x)
            if k.tag[x] != "p":
                return 0
            if x == code:
                return 1
            if x not in regions:
                regions[x] = 4 + len(order)
                order.append(x)
            return regions[x]

        def value(v):
            return None if v is None else ["code", v[1]] if isinstance(v, tuple) else ["word", str(v)]

        def name(key):
            return [int(key[0] == "a"), key[1]]
        cells = {}
        for n in self.edges:
            o = n[1]
            i, uses, now = p.code[o], p.uses(o), set(self.settled[o])
            # The instruction settles its destination if the kind follows. Everything else is settled before it.
            if uses and not (i.op == "eq" and uses[0] not in now and uses[0] not in uses[1:] and self.derived(n, i)):
                now.add(uses[0])
            now.update(uses[1:])
            if i.op == "nop" and i.ap == "add":
                moves.append(i.imm)
            cells[n] = {c: kind(self.v(n, c)) for c in now}
        number = {n: x for x, n in enumerate(self.edges)}
        functions = {inst: x for x, inst in enumerate(self.cases)}
        given = set()

        def claims(m, known):
            """Addresses in cells that nothing has settled before."""
            given.update((m[1], key) for key, r in cells[m].items() if r >= 4 and known(key))
        nodes, first = [], {inst: None for inst in functions}
        for n, out in self.edges.items():
            inst, o, known = n
            i, d = p.code[o], p.dist[o]
            if o == inst[0] and first[inst] is None:
                first[inst] = number[n]
                claims(n, lambda key: key[1] >= 0)
            after = set(cells[n]) | set(p.uses(o))
            follow = out.get("after") if i.op == "call" else out.get("next", [])
            for m in filter(None, follow or ()):
                move = p.next(o)[0][1]
                claims(m, lambda key: (w := p.back(o, m[1], move, key))[0] == "fresh" or w[0] == "own" and w[1] not in after)
            known = dict(known)
            row = [[*name(c), r, value(known.get(c))] for c, r in sorted(cells[n].items())]
            row += [[*name(c), None, None] for c in sorted(self.need[o])
                    if c[0] == "f" and c not in cells[n] and c[1] >= 0 and (d is None or c[1] < d)]
            node = dict(at=o, owner=functions[inst], dist=d, cells=row)
            if i.op == "ret":
                node["next"] = [self.cases[inst].index(out["case"])]
            else:
                node["next"] = [m and number[m] for m in follow or ()]
            if i.op == "call":
                node["callee"] = functions[out["callee"]]
            nodes.append(node)
        fns = [dict(entry=first[inst], growth=p.growth.get(inst[0]),
                    cases=[[[-y, kind(self.v(inst, case, y)), value(dict(case).get(y))] for y in sorted(self.demand[inst[0]])]
                           for case in cases]) for inst, cases in self.cases.items()]
        table = kind(self.table) if self.prices is not None else None
        elements = []
        while len(elements) < len(order):
            elements.append(kind(k.elem[order[len(elements)]]))
        eqs = [i for o, i in p.code.items() if o in p.owner and i.op == "eq"]
        moves += [i.imm for i in eqs if i.op1 == "imm" and i.res == "add" and 0 <= i.imm < 2**15]

        def arguments(row):
            """The kinds of the cells below the saved words, up to the first one that the entry node lists."""
            count = max([-key[1] - 2 for key in row if key[0] == "f"] + [0])
            return [row.get(("f", j - count - 2), 0) for j in range(count)]
        self.certificate = dict(
            format="hc-cells/v1", nodes=nodes, functions=fns, regions=elements, step=max(moves),
            low=max([0] + [-i.off2 for i in eqs if i.op1 == "op0"]), tail=table and [self.prices, table],
            given=[[o, *name(c)] for o, c in sorted(given)], entries=[[e, functions[m[0]], arguments(cells[m])] for e, m in self.starts.items()])

    def derived(self, n, i):
        """Lean finds the kind of the destination: a number, a copy, or an address plus a small constant."""
        p, k = self.p, self.kinds
        if k.tag[k.find(self.v(n, p.key(n[1], i.d)))] != "p":
            return True
        return i.op1 != "op0" and (i.res == "op1" or i.op1 == "imm" and 0 <= i.imm < 2**15)


def propose(words, entries, arguments=None, prices=None):
    """The first proposal that has no conflict: with few cases, or else with more."""
    first = None
    for wide in (0, 12):
        try:
            return Proposal(words, entries, arguments, wide, prices)
        except Refusal as e:
            first = first or e
    raise first


def functions(certificate):
    """Entry offsets of a compiled program."""
    return [f["entry_pc"] for f in certificate["functions"] if f["entry_pc"] is not None]
