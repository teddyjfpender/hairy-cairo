"""Random contracts for tools/check_contract_random.py. The same seed always gives the same text.

A contract is made by types: `Body.expr` writes an expression of a given type. Every part can hold blocks with
assignments, storage access, calls of helpers and early returns. The variables are few, so an operand and its neighbour often
use the same one, and the order of evaluation matters. Some numbers have no suffix, and their type comes from another place of the
function. Some contracts stand in a file of a package with several modules, and some of these modules have a second one of the same name that
`#[cfg(..)]` removes."""

INTS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "u128": 128}
ADDRESS = "ContractAddress"
CELLS = [*INTS, "u256", "felt252", "bool", ADDRESS]
PAIR, CHOICE = "P", "Q"
FIELDS = {"p": "u128", "q": "u8"}
VARIANTS = {"A": "u128", "B": ("u8", "bool"), "C": None}
TUPLES = [("u128", "bool"), ("u8", "u256"), ("felt252", "u128", "u8")]
# The variables of the storage: the types of the keys, with `/` between nested maps, and the type of the value.
STORAGE = {"v": ([], "u128"), "w": ([], "u128"), "b": ([], "bool"), "z": ([], "u256"), "ad": ([], ADDRESS), "fe": ([], "felt252"),
           "s8": ([], "u8"), "l": ([], "u64"), "m": (["u128"], "u128"), "mt": ([("u128", "bool")], "u256"),
           "mn": ([ADDRESS, "u256"], "u8"), "mf": (["felt252"], "bool"), "mk": ([("u8", ("u16", "felt252"))], "u64"),
           "ma": ([(ADDRESS, ADDRESS)], "u256"), "mb": (["bool", "u32"], ADDRESS)}
PART = {"v": ([], "u128"), "z": ([], "u256"), "b": ([], "bool"), "held": ([ADDRESS], "u256"), "m": (["u128", "u8"], "u128")}
EVENTS = {"E": [("a", "u128", False), ("k", "u256", True), ("c", "bool", False), ("d", ADDRESS, True)], "G": [],
          "H": [("t", "u8", True), ("f", "felt252", False)]}
DISPATCHER = "IODispatcher"
FACE = {"g": (["u256", "bool"], "u256"), "h": ([], "bool"), "n": (["u8"], None)}


def shown(t):
    return "(" + ", ".join(map(shown, t)) + ")" if isinstance(t, tuple) else t


def mapped(keys, value):
    for k in reversed(keys):
        value = f"Map<{shown(k)}, {shown(value)}>"
    return shown(value)


class World:
    """What a text can use: storage, helpers with `self`, events, and pure functions."""

    def __init__(self, storage, events, helpers=(), hooks=(), faces=False, pure=True, numbers=()):
        self.storage, self.events, self.helpers, self.hooks = storage, events, list(helpers), list(hooks)
        # Dispatchers, and the functions and the constant of `PURE`.
        self.faces, self.pure = faces, pure
        # Constants of another module, by their type.
        self.numbers = numbers


class Body:
    """The text of one function. `asks`: it has `self`. `writes`: by reference."""

    def __init__(self, rng, world, params, out, asks, writes, types=True, plain=0.0):
        self.rng, self.world, self.out, self.asks, self.writes, self.types = rng, world, out, asks, writes, types
        self.vars = list(params)
        self.count, self.left = 0, rng.choice((6, 10, 16, 24))
        # It has a product in `u256`, a number from a `felt252`, or a quotient of a number and itself, here or in a helper.
        # The comparison cannot follow all of them.
        self.hard = False
        # How many numbers have no suffix. The compiler rejects more of these functions, because it cannot find every type.
        self.plain = plain

    def chance(self, p):
        return self.rng.random() < p

    def name(self):
        self.count += 1
        return f"x{self.count}"

    # ---- Values.
    def literal(self, t):
        r = self.rng
        if t in INTS or t == "u256":
            named = [x for x, s in self.world.numbers if s == t]
            if named and self.chance(0.4):
                return r.choice(named)
            top = 2 ** (256 if t == "u256" else INTS[t]) - 1
            z = r.choice((0, 1, 2, 3, 5, 7, top, r.randrange(top + 1)))
            return f"{hex(z) if self.chance(0.2) else z}" + ("" if self.chance(self.plain) else f"_{t}")
        if t == "felt252":
            return r.choice(("0", "1_felt252", "'ab c'", "-1_felt252", f"{r.randrange(2**251)}_felt252", "7_felt252")) if self.chance(0.7) or not self.world.pure else "TOP"
        if t == "bool":
            return r.choice(("true", "false"))
        if t == ADDRESS:
            return self.wrapped(ADDRESS, "Zero::zero()")
        return self.built(t, 0, False)

    def wrapped(self, t, text):
        """A value whose type has to be written."""
        x = self.name()
        return f"{{ let {x}: {shown(t)} = {text}; {x} }}"

    def places(self):
        """What an assignment can change, with its type."""
        return [(x, s) for x, s, m in self.vars if m] + [(f"{x}.{f}", u) for x, s, m in self.vars if m and s == PAIR for f, u in FIELDS.items()]

    def several(self, ts, d, asks, sub=None):
        """Expressions that stand next to each other. Often one is a variable and a later one changes it, so the order in which they are read matters."""
        sub = sub or (lambda s: self.expr(s, d - 1, asks))
        spots = [(i, x) for i, t in enumerate(ts[:-1]) for x, s in self.places() if s == t]
        if d <= 0 or self.left <= 0 or not spots or self.chance(0.3):
            return [sub(t) for t in ts]
        at, x = self.rng.choice(spots)
        late = self.rng.randrange(at + 1, len(ts))
        return [x if i == at else self.changing(x, ts[at], t, d - 1, asks) if i == late else sub(t) for i, t in enumerate(ts)]

    def changing(self, x, s, t, d, asks):
        """A block that gives `x` another value."""
        before = list(self.vars)
        # Not from the variable itself, or it often keeps its value.
        self.vars = [v for v in before if v[0] != x.split(".")[0]]
        value = self.expr(s, d - 1, asks)
        self.vars = list(before)
        out = [f"{x} = {value};"] + ([self.statement(d - 1, asks)] if self.chance(0.4) else [])
        last = (self.read(t, d, asks) if asks and self.asks and self.chance(0.7) else None) or self.expr(t, d - 1, asks)
        self.vars = before
        return f"({{ {' '.join(out)} {last} }})"

    def built(self, t, d, asks):
        sub = lambda s: self.expr(s, d - 1, asks)  # noqa: E731
        if isinstance(t, tuple):
            return "(" + ", ".join(self.several(t, d, asks)) + ")"
        if t == PAIR:
            fields = list(FIELDS.items())
            self.rng.shuffle(fields)
            return f"{PAIR} {{ " + ", ".join(f"{x}: {e}" for (x, _), e in zip(fields, self.several([s for _, s in fields], d, asks), strict=True)) + " }"
        if t == CHOICE:
            y, s = self.rng.choice(list(VARIANTS.items()))
            return f"{CHOICE}::{y}" + (f"({sub(s)})" if s else "")
        if t == DISPATCHER:
            return f"{DISPATCHER} {{ contract_address: {sub(ADDRESS)} }}"
        if t.startswith("?"):
            return self.wrapped(f"Option<{t[1:]}>", f"Some({sub(t[1:])})" if self.chance(0.7) else "None")
        raise ValueError(t)

    def expr(self, t, d, asks=None):
        asks = self.asks if asks is None else asks and self.asks
        self.left -= 1
        known = [x for x, s, _ in self.vars if s == t]
        simple = d <= 0 or self.left <= 0
        if known and self.chance(0.75 if simple else 0.3):
            # A new variable more often than an old one, so that a result is used.
            return known[-1] if self.chance(0.4) else self.rng.choice(known)
        paths = [f"{x}.{f}" for x, s, _ in self.vars if s == PAIR for f, u in FIELDS.items() if u == t]
        paths += [f"{x}.{f}" for x, s, _ in self.vars if s == "u256" for f in ("low", "high") if t == "u128"]
        if paths and self.chance(0.3):
            return self.rng.choice(paths)
        if simple:
            return self.literal(t)
        rows = [f for f in (self.block, self.block, self.choice, self.operator, self.operator, self.cast, self.pure, self.matched) if f]
        if asks:
            rows += [self.read, self.read, self.helper, self.helper, self.dispatched, self.caller]
        for _ in range(6):
            text = self.rng.choice(rows)(t, d, asks)
            if text:
                return text
        return self.literal(t) if t in CELLS else self.built(t, d, asks)

    # ---- Each of these gives an expression of the type, or nothing.
    def block(self, t, d, asks):
        before, out = list(self.vars), []
        for _ in range(self.rng.choice((1, 1, 2))):
            out.append(self.statement(d - 1, asks))
        last = self.expr(t, d - 1, asks)
        self.vars = before
        return "{ " + " ".join(out) + f" {last} }}"

    def choice(self, t, d, asks):
        q = self.condition(d - 1, asks)
        before = list(self.vars)
        arms = []
        for _ in range(2):
            arms.append((self.statement(d - 2, asks) + " " if self.chance(0.3) else "") + self.expr(t, d - 1, asks))
            self.vars = list(before)
        return f"(if {q} {{ {arms[0]} }} else {{ {arms[1]} }})"

    def condition(self, d, asks):
        return f"({self.expr('bool', d, asks)})"

    def operator(self, t, d, asks):
        r, sub = self.rng, lambda s: self.operand(s, d - 1, asks)

        def two(s, op):
            a, b = self.several([s, s], d, asks, sub)
            return f"({a} {op} {b})"
        if t == "bool":
            kind = r.randrange(5)
            if kind == 0:
                s = r.choice([*INTS, "u256"])
                return two(s, r.choice(("<", "<=", ">", ">=")))
            if kind == 1:
                s = r.choice([*INTS, "u256", "felt252", "bool", ADDRESS, PAIR])
                return two(s, r.choice(("==", "!=")))
            if kind == 2:
                return f"(!{sub('bool')})"
            if kind == 3:
                return f"({sub('bool')} {r.choice(('&', '|', '^'))} {sub('bool')} {r.choice(('&', '|', '^'))} {sub('bool')})"
            return f"({sub('bool')} {r.choice(('&&', '||'))} {sub('bool')})"
        if t == "felt252":
            return f"(-{sub(t)})" if self.chance(0.15) else f"({sub(t)} {r.choice('+-*')} {sub(t)} {r.choice('+-*')} {sub(t)})"
        if t in INTS or t == "u256":
            if self.chance(0.15):
                return f"({sub(t)} {r.choice('/%')} {r.randrange(1, 200)}_{t})"
            if self.chance(0.1):
                return f"{sub(t)}.{r.choice(('wrapping_add', 'wrapping_sub'))}({self.expr(t, d - 1, asks)})" if t in INTS else None
            ops = ["+", "-", "+", "-", "*"] if t in INTS else "+-"
            if t == "u256" and self.chance(0.08):
                self.hard = True
                return two(t, "*")
            return two(t, r.choice(ops)) if self.chance(0.7) else f"({sub(t)} {r.choice(ops)} {sub(t)} {r.choice(ops)} {sub(t)})"
        return None

    def operand(self, t, d, asks):
        """An operand cannot begin like a statement, and a struct needs parentheses in a condition."""
        text = self.expr(t, d, asks)
        return f"({text})" if text[0] in "{-" or text.startswith((PAIR + " {", DISPATCHER)) else text

    def cast(self, t, d, asks):
        r = self.rng
        if t == "felt252":
            return self.wrapped(t, f"{self.operand(r.choice([*INTS, 'bool']), d - 1, asks)}.into()")
        if t == "u256":
            s = r.choice([*INTS, *INTS, "felt252"])
            self.hard |= s == "felt252"
            return self.wrapped(t, f"{self.operand(s, d - 1, asks)}.into()")
        if t in INTS:
            smaller = [s for s in INTS if INTS[s] < INTS[t]]
            if smaller and self.chance(0.6):
                return self.wrapped(t, f"{self.operand(r.choice(smaller), d - 1, asks)}.into()")
            other = r.choice([s for s in [*INTS, "felt252", "u256"] if s != t and (s in ("felt252", "u256") or INTS[s] > INTS[t])])
            self.hard |= other == "felt252"
            end = r.choice(("unwrap()", "expect('bad')", f"unwrap_or({self.expr(t, d - 2, False)})"))
            return self.wrapped(t, f"{self.operand(other, d - 1, asks)}.try_into().{end}")
        return None

    def pure(self, t, d, asks):
        """A function without `self`, once with a variable by reference."""
        if not self.world.pure:
            return None
        mine = [x for x, s, m in self.vars if s == "u128" and m]
        if t == "u128" and mine and self.chance(0.5):
            if self.chance(0.5) or not asks:
                return f"bump(ref {self.rng.choice(mine)}, {self.expr('u128', d - 1, False)})"
        if t == "u128":
            return f"plus({self.expr('u128', d - 1, asks)}, {self.expr('u8', d - 1, asks)})"
        if t == "?u128":
            a, b = (self.expr("u128", d - 1, asks) for _ in range(2))
            self.hard |= a == b
            return f"{self.rng.choice(('ratio', 'ratio', 'twice'))}({a}, {b})"
        if t == PAIR and self.types:
            return f"turned({self.expr(PAIR, d - 1, asks)}, {self.expr('u128', d - 1, asks)})"
        if t == "bool" and self.chance(0.5):
            return self.rng.choice((f"{self.operand(ADDRESS, d - 1, asks)}.is_zero()", f"{self.operand('u128', d - 1, asks)}.is_non_zero()",
                                    f"ratio({self.expr('u128', d - 1, asks)}, {self.expr('u128', d - 1, asks)}).is_some()"))
        return None

    def matched(self, t, d, _):
        """A `match`. The reader takes no system call inside, so there is none."""
        if not self.world.pure:
            return None
        before = list(self.vars)
        if self.chance(0.5) or not self.types:
            e, x = self.expr("?u128", d - 1, False), self.name()
            self.vars.append((x, "u128", False))
            some = self.expr(t, d - 1, False)
            self.vars = before
            arms = [f"Some({x}) => {{ {some} }}", f"None => {{ {self.expr(t, d - 1, False)} }}"]
        else:
            e = self.expr(CHOICE, d - 1, False)
            x, y = self.name(), self.name()
            self.vars.append((x, "u128", False))
            a = self.expr(t, d - 1, False)
            self.vars = [*before, (y, VARIANTS["B"], False)]
            b = self.expr(t, d - 1, False)
            self.vars = before
            arms = [f"{CHOICE}::A({x}) => {{ {a} }}", f"{CHOICE}::B({y}) => {{ {b} }}", f"{CHOICE}::C => {{ {self.expr(t, d - 1, False)} }}"]
        return self.wrapped(t if not (isinstance(t, str) and t[0] == "?") else f"Option<{t[1:]}>", f"match ({e}) {{ {', '.join(arms)} }}")

    # ---- Requests to the host.
    def place(self, x, keys):
        """`self.x` with its keys: the text up to the last key, and that key."""
        text = f"self.{x}"
        if keys and self.chance(0.6):
            return text + "".join(f".entry({k})" for k in keys[:-1]), keys[-1]
        return text + "".join(f".entry({k})" for k in keys), None

    def read(self, t, d, asks):
        found = [x for x, (_, s) in self.world.storage.items() if s == t]
        if not found:
            return None
        x = self.rng.choice(found)
        text, key = self.place(x, self.several(self.world.storage[x][0], d, asks))
        return f"{text}.read({key or ''})"

    def write(self, d, asks):
        x = self.rng.choice(list(self.world.storage))
        keys, t = self.world.storage[x]
        *keys, value = self.several([*keys, t], d, asks)
        text, key = self.place(x, keys)
        return f"{text}.write({key + ', ' if key else ''}{value});"

    def helper(self, t, d, asks):
        found = [h for h in self.world.helpers if h[2] == t and (self.writes or not h[3])]
        if not found:
            return None
        call, params, _, _, hard = self.rng.choice(found)
        self.hard |= hard
        return f"{call}({', '.join(self.several(params, d, asks))})"

    def dispatched(self, t, d, asks):
        found = [f for f, (_, s) in FACE.items() if s == t]
        if not self.world.faces or not found or self.chance(0.5):
            return None
        f = self.rng.choice(found)
        return f"{self.operand(DISPATCHER, d - 1, asks)}.{f}({', '.join(self.several(FACE[f][0], d, asks))})"

    def caller(self, t, d, asks):
        return self.rng.choice(("get_caller_address()", "starknet::get_contract_address()")) if t == ADDRESS else None

    def event(self, d, asks):
        if not self.world.events:
            return None
        x = self.rng.choice(list(self.world.events))
        fields = [(y, s) for y, s, _ in self.world.events[x]]
        self.rng.shuffle(fields)
        fields = [f"{y}: {e}" for (y, _), e in zip(fields, self.several([s for _, s in fields], d, asks), strict=True)]
        text = f"{x} {{ {', '.join(fields)} }}"
        return f"self.emit({text if self.chance(0.6) else f'Event::{x}({text})'});"

    # ---- Statements.
    def bind(self, x, t, mutable):
        self.vars.append((x, t, mutable))

    def let(self, d, asks):
        kinds = [*CELLS, "u128", "u128", "u8", *TUPLES, *TUPLES] + (["?u128"] if self.world.pure else []) + ([PAIR, CHOICE] if self.types else []) + ([DISPATCHER] if self.world.faces else [])
        t = self.rng.choice(kinds)
        if isinstance(t, tuple) and self.chance(0.8):
            e = self.built(t, d, asks) if self.chance(0.7) else self.expr(t, d, asks)
            names = [(self.name(), s, self.chance(0.4)) for s in t]
            self.vars += names
            # Often the first ones are stored, so that their values matter.
            seen = [f" self.{y}.write({x});" for x, s, _ in names[:-1] for y, (keys, u) in self.world.storage.items() if not keys and u == s]
            return f"let ({', '.join(('mut ' if m else '') + x for x, _, m in names)}) = {e};" + (
                self.rng.choice(seen) if seen and asks and self.asks and self.writes and self.chance(0.4) else "")
        if t == PAIR and self.chance(0.3):
            e = self.expr(t, d, asks)
            names = [(self.name(), s, False) for s in FIELDS.values()]
            self.vars += names
            return f"let {PAIR} {{ {', '.join(f'{f}: {x}' for f, (x, _, _) in zip(FIELDS, names, strict=True))} }} = {e};"
        e = self.expr(t, d, asks)
        # A name that is there already hides the old variable.
        old = [x for x, _, _ in self.vars]
        x, m = (self.rng.choice(old) if old and self.chance(0.15) else self.name()), self.chance(0.6)
        self.vars = [v for v in self.vars if v[0] != x]
        self.bind(x, t, m)
        note = f": {shown(t) if t != '?u128' else 'Option<u128>'}" if self.chance(0.3) else ""
        return f"let {'mut ' if m else ''}{x}{note} = {e};"

    def open(self, d, asks):
        """A number whose type comes from another branch or from text behind it, and a sum or difference that depends on this type."""
        t = self.rng.choice(list(INTS))
        x, y, top = self.name(), self.name(), 2 ** INTS[t] - 1
        near = lambda: str(self.rng.choice((0, 1, 2, 3, top, top - 1, top - 2)))  # noqa: E731
        step = f"let {y} = {x} {self.rng.choice('+-')} {self.rng.randrange(1, 5)};"
        typed = lambda: (self.read(t, 0, asks) if asks else None) or self.expr(t, 0, asks)  # noqa: E731
        if self.chance(0.6):
            arms = [near(), typed()]
            front = ""
            if self.chance(0.3):
                z = self.name()
                front, arms[0] = f"let {z} = {near()}; ", z
            self.rng.shuffle(arms)
            text = f"{front}let {x} = if {self.condition(d - 1, asks)} {{ {arms[0]} }} else {{ {arms[1]} }}; {step}"
        else:
            jump = f"return {self.expr(self.out, 0, asks)};" if self.out else "return;"
            other = f"{{ {jump} }}" if self.chance(0.5) else f"if {self.condition(0, asks)} {{ {jump} }} else {{ {jump} }}"
            # The last statement gives the type, and often no run gets there.
            end = f"{other}; " if self.chance(0.5) else ""
            text = f"let {x} = {near()}; {step} {end}let _t: {t} = {x};"
        self.bind(x, t, False)
        self.bind(y, t, False)
        return text

    def assignment(self, d, asks):
        mine = self.places()
        if not mine:
            return None
        x, t = self.rng.choice(mine)
        op = "=" if t not in (*INTS, "u256", "felt252") or self.chance(0.6) else self.rng.choice(("+=", "-=", "*=") if t != "u256" else ("+=", "-="))
        return f"{x} {op} {self.expr(t, d, asks)};"

    def early(self, d, asks):
        q = self.condition(d - 1, asks)
        if self.out is None:
            return f"if {q} {{ return; }}"
        t = f"return {self.expr(self.out, d - 1, asks)};"
        return f"if {q} {{ {t} }}"

    def when(self, d, asks):
        q, before = self.condition(d - 1, asks), list(self.vars)
        a = self.statement(d - 1, asks)
        self.vars = list(before)
        b = f" else {{ {self.statement(d - 1, asks)} }}" if self.chance(0.4) else ""
        self.vars = before
        return f"if {q} {{ {a} }}{b}"

    def check(self, d, asks):
        return f"assert({self.expr('bool', d - 1, asks)}, 'no {self.rng.randrange(9)}');"

    def called(self, d, asks):
        rows = [h for h in [*self.world.helpers, *self.world.hooks] if self.writes or not h[3]]
        if not rows:
            return None
        call, params, out, _, hard = self.rng.choice(rows)
        self.hard |= hard
        args = self.several(params, d, asks)
        return ("let _ = " if out else "") + call + ("(" if not call.endswith("self") else ", " if args else "") + ", ".join(args) + ");"

    def told(self, d, asks):
        if not self.world.faces or self.chance(0.6):
            return None
        return f"{self.operand(DISPATCHER, d - 1, asks)}.n({self.expr('u8', d - 1, asks)});"

    def statement(self, d, asks):
        self.left -= 1
        rows = [self.let, self.let, self.assignment, self.assignment, self.assignment, self.check]
        if self.chance(0.4):
            rows += [self.when, self.early]
        if self.plain and self.chance(0.5):
            rows += [self.open, self.open]
        if asks and self.asks:
            rows += [self.called, self.told] + ([self.write, self.write, self.write, self.event, self.event] if self.writes else [])
        for _ in range(6):
            text = self.rng.choice(rows)(max(d, 0), asks)
            if text:
                return text
        return self.let(0, False)

    def text(self, depth):
        out = [self.statement(depth, True) for _ in range(self.rng.randrange(1, 4))]
        return " ".join(out) + (" " + self.expr(self.out, depth, True) if self.out else "")


PURE = """#[inline(never)] fn plus(a: u128, b: u8) -> u128 { a / 2 + b.into() }
fn bump(ref a: u128, b: u128) -> u128 { a = a / 3 + b / 2; a + 1 }
fn ratio(a: u128, b: u128) -> Option<u128> { if b == 0 { return None; } Some(a / b) }
fn twice(a: u128, b: u128) -> Option<u128> { let x = ratio(a, b)?; let y = ratio(x, 2)?; Some(y + 1) }
const TOP: felt252 = 0x1234;
"""
TYPED = """#[derive(Copy, Drop, PartialEq)] struct P { p: u128, q: u8 }
#[derive(Copy, Drop)] enum Q { A: u128, B: (u8, bool), C }
fn turned(a: P, b: u128) -> P { P { p: b / 2 + a.q.into(), q: (a.p % 200).try_into().unwrap() } }
"""
USES = """use core::num::traits::{Zero, WrappingAdd, WrappingSub};
use starknet::storage::{Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePathEntry, StoragePointerReadAccess, StoragePointerWriteAccess};
use starknet::{ContractAddress, get_caller_address};
"""


def params(rng, names="abc", kinds=(*CELLS, "u128", "u128")):
    return [(x, rng.choice(kinds), rng.random() < 0.4) for x in names[:rng.randrange(len(names) + 1)]]


def head(name, state, given, out, writes):
    args = "".join(f", {'mut ' if m else ''}{x}: {shown(t)}" for x, t, m in given)
    return f"fn {name}({'ref self: ' if writes else 'self: @'}{state}{args})" + (f" -> {shown(out)}" if out else "")


def functions(rng, world, state, names, front, types=True, kinds=CELLS):
    """Functions with `self`. Each can call the ones before it."""
    out = []
    for name in names:
        given, result, writes = params(rng, "ab"), rng.choice([*kinds, None]), rng.random() < 0.7
        made = Body(rng, world, given, result, True, writes, types)
        out.append(f"{head(name, state, given, result, writes)} {{ {made.text(2)} }}")
        world.helpers.append((f"{front}{name}", [t for _, t, _ in given], result, writes, made.hard))
    return out


def events(front=()):
    member = lambda y, t, key: f"{'#[key]' if key else ''} pub {y}: {t},"  # noqa: E731
    text = "".join(f"#[derive(Drop, starknet::Event)] pub struct {x} {{ {' '.join(member(*f) for f in fs)} }}\n" for x, fs in EVENTS.items())
    return "#[event] #[derive(Drop, starknet::Event)] pub enum Event { " + ", ".join([*front, *(f"{x}: {x}" for x in EVENTS)]) + " }\n" + text


def storage(rows):
    return ", ".join(f"pub {x}: {mapped(*r)}" for x, r in rows.items())


CELL = "ComponentState<TContractState>"


def component(rng):
    """A component with a hook and a constant, and a contract part that uses it. Where the impls of the hook stand, how many there are, what each impl of
    the component asks for, and the arguments of the trait are random. Many choices are not valid Cairo."""
    wild = rng.random() < 0.6
    second = wild and rng.random() < 0.35
    generics, arguments = ("S, X" if second else "S"), ("TContractState, crate::t::Tag" if second else "TContractState")
    ask = lambda: rng.choice(["impl Hooks: HT<{}>"] * 3 + ["+HT<{}>"] + (["", "+Mark<TContractState>", "+Mark<TContractState>"] if wild else [])).format(arguments)  # noqa: E731
    guest, hard = World(PART, {}, pure=False), False
    bare = "crate::c::ComponentState"

    def hook(state):
        nonlocal hard
        fns = []
        for f, given in (("before", [("by", "u128", False), ("who", ADDRESS, False)]), ("after", [("by", "u128", False)])):
            if rng.random() < 0.75:
                made = Body(rng, guest, given, None, True, True, False)
                # The first write tells the impls from each other.
                fns.append(f"{head(f, f'{bare}<{state}>', given, None, True)} {{ self.v.write({rng.randrange(99)}); {made.text(1)} }}")
                hard |= made.hard
        return " ".join(fns)
    uses = "use core::num::traits::{Zero, WrappingAdd, WrappingSub}; use starknet::storage::{Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePathEntry, " \
           "StoragePointerReadAccess, StoragePointerWriteAccess}; use starknet::{ContractAddress, get_caller_address};\n"

    def generic(name, state="S"):
        mark = ", +crate::c::Mark<S>" if wild and rng.random() < 0.8 else ""
        return f"pub impl {name}<S{mark}> of crate::c::HT<{'S, crate::t::Tag' if second else 'S'}> {{ {hook(state)} }}\n"

    def own(name):
        other = rng.choice(("crate::t::Tag", "ContractState")) if second else ""
        return f"impl {name} of crate::c::HT<ContractState{', ' + other if other else ''}> {{ {hook('ContractState')} }}\n"
    places = {"contract": "", "component": "", "types": "", "other": ""}
    inside = outside = ""
    kinds = ["own"] if not wild else rng.sample(["own", "own", "generic", "component", "types", "inside"], rng.choice((1, 2, 2, 3)))
    for at, kind in enumerate(kinds):
        if kind == "own":
            places["contract"] += own(f"Mine{at}")
        elif kind == "generic":
            places["other"] += generic(f"Empty{at}")
            outside += f"use crate::o::Empty{at};\n"
        elif kind == "inside":
            places["other"] += generic(f"Empty{at}")
            inside += f"use crate::o::Empty{at};\n"
        elif kind == "component":
            places["component"] += generic(f"Default{at}")
        else:
            places["types"] += f"pub impl Real{at} of crate::c::HT<crate::k::ContractState{', Tag' if second else ''}> {{ {hook('crate::k::ContractState')} }}\n"
    # The reader does not know pure functions of a component.
    world = World(PART, EVENTS, pure=False)
    # The functions of the innermost impl can call the hooks if it has a name for them.
    asked = [ask() for _ in range(3)]
    if asked[0] and rng.random() < 0.8:
        asked[0] = f"impl Hooks: HT<{arguments}>"
    named = [a.startswith("impl") for a in asked]
    impls = []
    for at, (name, more, known) in enumerate(zip(("One", "Two", "Three"), asked, named, strict=True)):
        world.hooks = [("Hooks::before(ref self", ["u128", ADDRESS], None, True, hard), ("Hooks::after(ref self", ["u128"], None, True, hard)] if known else []
        fns = functions(rng, world, CELL, [f"part{at}{x}" for x in "ab"[:rng.randrange(1, 3)]], "self.", types=False)
        if known and at == 0:
            # At least one call of a hook, so that its impl matters.
            fns.append(f"fn hooked(ref self: {CELL}, a: u128) {{ Hooks::before(ref self, a, get_caller_address()); self.v.write(a); Hooks::after(ref self, a); }}")
            world.helpers.append(("self.hooked", ["u128"], None, True, hard))
        elif wild and "hooked" in "".join(impls):
            # A caller that may have no parameter for the hooks. Cairo then looks for an impl here.
            fns.append(f"fn passed{at}(ref self: {CELL}, a: u128) {{ self.hooked(a); }}")
            world.helpers.append((f"self.passed{at}", ["u128"], None, True, hard))
        impls.append(f"#[generate_trait] pub impl {name}Impl<TContractState, +HasComponent<TContractState>{', ' + more if more else ''}> of {name}Trait<TContractState> {{\n"
                     + "\n".join(fns) + "\n}\n")
    fixed, chosen, far, seen, taken, asks, numbers = constants(rng)
    mark = "impl Marked of crate::c::Mark<ContractState> {}\n" if "Mark<S>" in places["other"] + places["component"] and rng.random() < 0.9 else ""
    text = (f"#[starknet::component] pub mod c {{\n{uses}{inside}{seen}#[storage] pub struct Storage {{ {storage(PART)} }}\n{events()}"
            f"pub trait Mark<S> {{}}\npub trait HT<{generics}> {{ fn before(ref self: ComponentState<S>, by: u128, who: ContractAddress) {{}}\n"
            f"fn after(ref self: ComponentState<S>, by: u128) {{}} }}\n{''.join(impls)}{places['component']}{fixed}}}\n"
            f"pub mod t {{ {uses if places['types'] else ''}pub struct Tag {{}}\n{places['types']} }}\npub mod o {{ {uses if places['other'] else ''}{places['other']}{far} }}\n")
    aliases = "".join(f"impl {x} = crate::c::{x}Impl<ContractState>;\n" for x in ("One", "Two", "Three"))
    calls = [(c.replace("self.", "self.part.", 1), *rest) for c, *rest in world.helpers]
    return text, outside + "component!(path: crate::c, storage: part, event: PartEvent);\n" + aliases + mark + places["contract"] + taken + chosen, calls, wild, [(c, numbers) for c in asks]


def constants(rng):
    """A trait of constants without an argument for the component, and impls that ask for one, for `Drop` of the state, or for nothing. Where the impls of the trait
    stand, how many there are and which numbers they have is random. Gives texts for the component, the contract and the module `o`, imports of the
    component and the contract, the calls, and the numbers."""
    if rng.random() < 0.3:
        return "", "", "", "", "", [], []
    contract_, inside, other, uses, outside, numbers = "", "", "", "", "", []
    kinds = rng.choices(["own", "import", "component", "far", "seen"], [6, 4, 1, 1, 1], k=rng.choice((1, 1, 1, 1, 2)))
    for at, kind in enumerate(kinds):
        numbers.append(rng.randrange(1, 99))
        name = f"Unit{at}"
        text = f"impl {name} of crate::c::Config {{ const UNIT: u128 = {numbers[-1]}; }}\n"
        if kind == "own":
            contract_ += text
        elif kind == "component":
            inside += f"pub {text}"
        else:
            other += f"pub {text}"
            if kind == "import":
                outside += f"use crate::o::{name};\n"
            elif kind == "seen":
                uses += f"use crate::o::{name};\n"
    head_ = "TContractState, +HasComponent<TContractState>"
    drop = [rng.choice(["", ", +Drop<TContractState>"]) for _ in range(2)]
    more = rng.choice([", +Config"] * 4 + [", impl Again: Config", ""])
    inside += (f"pub trait Config {{ const UNIT: u128; }}\n"
               f"#[generate_trait] pub impl FourImpl<{head_}, impl Unit: Config{drop[0]}> of FourTrait<TContractState> {{\n"
               f"fn unit(self: @{CELL}) -> u128 {{ Unit::UNIT }} }}\n"
               f"#[generate_trait] pub impl FiveImpl<{head_}{more}{drop[1]}> of FiveTrait<TContractState> {{\n"
               f"fn units(self: @{CELL}) -> u128 {{ self.unit() }} }}\n")
    if rng.random() < 0.05:
        other += "pub impl Dropped of Drop<crate::k::ContractState> {}\n"
    outside += "impl Four = crate::c::FourImpl<ContractState>;\nimpl Five = crate::c::FiveImpl<ContractState>;\n"
    return inside, contract_, other, uses, outside, ["self.part.unit", "self.part.units"], numbers


HASH = """impl Hashed<S, +core::hash::HashStateTrait<S>, +Drop<S>> of core::hash::Hash<IODispatcher, S> {
    fn update_state(state: S, value: IODispatcher) -> S { core::hash::HashStateTrait::update(state, 7) } }
"""


def package(rng, front):
    """The other files of a package whose module `a::n` is the contract. `front` are modules of the root. The module `a::nums` has constants. Often a module is there
    twice, once with other constants and an attribute that removes it."""
    def numbers():
        return "".join(f"pub const {x}: {t} = {rng.randrange(1, 2 ** INTS[t])};" for x, t in NUMBERS)

    def twice(text, other):
        """The module, and perhaps a second one that the compiler leaves out."""
        if rng.random() < 0.8:
            return text
        rows = [text if rng.random() < 0.7 else f"#[cfg(not(test))] {text}", f"#[cfg(test)] {other}"]
        rng.shuffle(rows)
        return " ".join(rows)
    b, files = f"pub mod nums {{ {numbers()} }}", {}
    if rng.random() < 0.3:
        b, files["unit::a::nums"] = "pub mod nums;", numbers()
    b = twice(b, f"pub mod nums {{ {numbers()} }}")
    n = twice("pub mod n;", "pub mod n { }")
    a = twice(f"pub mod a {{ {n} {b} }}", f"pub mod a {{ pub mod n; pub mod nums {{ {numbers()} }} }}")
    return {"unit": f"{front}{a}\n"} | files


NUMBERS = [("N1", "u128"), ("N2", "u8"), ("N3", "u64")]


def contract(rng, size=10):
    """The text of a contract, its entry points with the types of their parameters, those that `Body.hard` is about, and the other files of
    its package by their modules. With other files the contract is the module `unit::a::n`, and without them `unit`."""
    front, inner, calls, wild, units = component(rng) if rng.random() < 0.4 else ("", "", [], False, [])
    others, numbers = {}, []
    if rng.random() < 0.3:
        others = package(rng, front.replace("crate::k::", "crate::a::n::k::"))
        front, size, numbers = "", 5, NUMBERS
    rows = dict(STORAGE)
    faces, hashed = rng.random() < 0.6, False
    if faces:
        rows["dd"] = ([], DISPATCHER)
        # A dispatcher has no `Hash` of its own, so it is a key only with one of the project.
        hashed = rng.random() < 0.08
        if hashed:
            rows |= {"md": ([DISPATCHER], "u128"), "mz": ([(DISPATCHER, "u8")], DISPATCHER)}
    world = World(rows, EVENTS, faces=faces, numbers=numbers)
    helpers = functions(rng, world, "ContractState", [f"h{i}" for i in range(4)], "self.", kinds=[*CELLS, PAIR, ("u128", "bool")])
    world.helpers += calls
    if wild and calls:
        size = 4
    entries, hard, body, names = {}, set(), [], []
    for at in range(size):
        given, out, writes = params(rng), rng.choice([*CELLS, None]), rng.random() < 0.8
        name = f"f{at}"
        entries[name] = [t for _, t, _ in given]
        made = Body(rng, world, given, out, True, writes, plain=rng.choice((0.0, 0.0, 0.5)))
        # The hooks have to be used, or it does not matter where their impls stand.
        first = [c for c in calls if ".hooked" in c[0] or ".passed" in c[0]] if wild and writes and rng.random() < 0.7 else []
        hook = f"{rng.choice(first)[0]}({made.literal('u128')}); " if first else ""
        made.hard |= bool(first and first[0][4])
        if units and rng.random() < 0.5:
            # A comparison with one of the numbers, so that it matters which impl gives the constant.
            asked, numbers_ = rng.choice(units)
            hook += f"assert({asked}() != {rng.choice(numbers_)}, 'unit'); "
        body.append(f"{head(name, 'ContractState', given, out, writes)} {{ {hook}{made.text(rng.choice((2, 3, 3)))} }}")
        if made.hard:
            hard.add(name)
        names.append(head(name, "T", [(x, t, False) for x, t, _ in given], out, writes) + ";")
    face = ("#[starknet::interface] trait IO<T> { fn g(self: @T, a: u256, b: bool) -> u256; fn h(ref self: T) -> bool; fn n(self: @T, a: u8); }\n"
            + (HASH if hashed else "")) if faces else ""
    text = ("use starknet::ContractAddress;\n" + ("use super::nums;\n" if others else "") + face + "#[starknet::interface] trait IK<T> {\n" + "\n".join(names) + "\n}\n" + front
            + "#[starknet::contract] pub mod k {\n" + USES + ("use super::{IODispatcher, IODispatcherTrait};\n" if faces else "")
            + ("use super::nums;\n" + "".join(f"const {x}: {t} = nums::{x};\n" for x, t in NUMBERS) if others else "") + inner
            + f"#[storage] struct Storage {{ {'#[substorage(v0)] part: crate::c::Storage, ' if inner else ''}{storage(rows)} }}\n"
            + events(["PartEvent: crate::c::Event"] if inner else []) + PURE + TYPED
            + "#[generate_trait] impl Helpers of HelpersTrait {\n" + "\n".join(helpers) + "\n}\n"
            + "#[abi(embed_v0)] impl K of super::IK<ContractState> {\n" + "\n".join(body) + "\n}\n}\n")
    return text, entries, hard, others


def words(rng, t):
    """Random calldata for a type, sometimes not of the type."""
    if t == "u256":
        return [*words(rng, "u128"), rng.choice((0, 0, 1, 2**128 - 1))]
    top = {**{k: 2**n for k, n in INTS.items()}, "bool": 2, "felt252": 2**251, ADDRESS: 2**251}[t]
    if rng.random() < 0.02:
        return [top + rng.randrange(3)]
    return [rng.choice((0, 1, 1, 2, 3, 5, 12, 77, top - 1, rng.randrange(top))) % top]
