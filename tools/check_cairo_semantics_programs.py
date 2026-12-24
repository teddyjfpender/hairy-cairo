"""Random Cairo programs for `check_cairo_semantics.py`.

`program` writes a well-typed unit in the fragment of the Lean reader. It mixes operators without
parentheses, blocks that change a variable which a sibling reads, structs in any field order,
`match`, `if let`, `?`, loops with a bound, `ref` arguments and conversions. `items` writes a unit
whose declarations may collide with each other, with a derived `impl` or with corelib names, and may
break the rules of attributes. `flow` writes a function with jumps, blocks and inferred types in
any place, also where Cairo refuses them. `opened` writes values whose types are fixed later, earlier
or never. `mutant` changes one token of a text, which gives mostly
illegal programs. Everything follows from the seed.
"""

from __future__ import annotations

import re

UNSIGNED = ("u8", "u16", "u32", "u64", "u128")
SIGNED = ("i8", "i16", "i32", "i64", "i128")
INTS = UNSIGNED + SIGNED
SCALARS = INTS + ("felt252", "bool")
DOUBLE = {"u8": "u16", "u16": "u32", "u32": "u64", "u64": "u128",
          "i8": "i16", "i16": "i32", "i32": "i64", "i64": "i128"}
TOKEN = re.compile(r"//[^\n]*|\s+|0x[0-9a-fA-F]+(?:_\w+)?|\d+(?:_\w+)?|'[^']*'(?:_\w+)?|\w+"
                   r"|\.\.=|\.\.|[-*/%+<>!=]=|->|=>|::|&&|\|\||.", re.S)
HEAD = """use core::num::traits::{OverflowingAdd, OverflowingSub, WideMul};
use core::num::traits::{WrappingAdd, WrappingSub};
"""


def limits(t):
    bits = int(t[1:])
    return (0, 2**bits - 1) if t[0] == "u" else (-2**(bits - 1), 2**(bits - 1) - 1)


class Program:
    """One unit. Types are strings, or `("tuple", t...)` and `("Option", t)`."""

    def __init__(self, rng):
        self.rng = rng
        self.count = 0
        self.fields = [(f"m{k}", rng.choice(SCALARS)) for k in range(rng.randint(1, 3))]
        self.variants = [("V0", rng.choice(SCALARS)), ("V1", None),
                         ("V2", ("tuple", rng.choice(SCALARS), "S"))][:rng.randint(1, 3)]
        self.fns = []
        self.out = None

    def show(self, t):
        if t is None or t == ("tuple",):
            return "()"
        if isinstance(t, str):
            return t
        if t[0] == "Option":
            return f"Option<{self.show(t[1])}>"
        inner = ", ".join(map(self.show, t[1:]))
        return f"({inner},)" if len(t) == 2 else f"({inner})"

    def some_type(self, depth=1):
        r = self.rng.random()
        if depth and r < 0.2:
            return ("tuple", *(self.some_type(depth - 1) for _ in range(self.rng.randint(1, 3))))
        if depth and r < 0.28:
            return ("Option", self.some_type(depth - 1))
        if r < 0.35:
            return "S"
        if r < 0.42:
            return "E"
        return self.rng.choice(SCALARS)

    def name(self):
        self.count += 1
        return f"_v{self.count}"

    def places(self, env, t):
        found = [x for x, s in env if s == t]
        found += [f"{x}.{m}" for x, s in env if s == "S" for m, s2 in self.fields if s2 == t]
        return found

    def literal(self, t):
        rng = self.rng
        if t == "bool":
            return rng.choice(("true", "false"))
        if t == "felt252":
            return rng.choice(("0", "1", "7", "-1", "'ab'", "0x1_00", str(2**128)))
        lo, hi = limits(t)
        z = rng.choice((0, 1, 2, 3, 5, 7, 10, lo, lo + 1, hi, hi - 1, hi // 3, -1, -7))
        z = z if lo <= z <= hi else 1
        text = hex(z) if z > 9 and rng.random() < 0.3 else str(z)
        return f"{text}_{t}" if rng.random() < 0.7 else text

    def typed(self, t, env, depth):
        """An expression whose type is clear without its surroundings."""
        return f"{{ let {(x := self.name())}: {self.show(t)} = {self.expr(t, env, depth)}; {x} }}"

    def change(self, env):
        """A statement that changes a variable, or nothing."""
        x, t = self.rng.choice(env)
        targets = [(x, t)] + ([(f"{x}.{m}", s) for m, s in self.fields] if t == "S" else [])
        place, t = self.rng.choice(targets)
        value = self.expr(t, env, 1 if self.rng.random() < 0.2 else 0)
        if t in INTS and self.rng.random() < 0.6:
            if self.rng.random() < 0.3:
                value = f"{{ {place} = {self.expr(t, env, 0)}; {value} }}"
            return f"{place} {self.rng.choice('+-*/%')}= {value};"
        return f"{place} = {value};"

    def race(self, types, parts, env, depth):
        """Often makes one part a variable, and lets a later part change that variable first."""
        pairs = [(k, x) for k, t in enumerate(types[:-1]) for x, s in env if s == t]
        if pairs and self.rng.random() < 0.6:
            k, x = self.rng.choice(pairs)
            j = self.rng.randrange(k + 1, len(types))
            parts[k] = x
            parts[j] = f"{{ {x} = {self.expr(types[k], env, depth)}; {parts[j]} }}"
        return parts

    def condition(self, env, depth):
        text = self.expr("bool", env, depth)
        return f"({text})" if "{" in text else text

    def expr(self, t, env, depth):
        rng = self.rng
        if depth <= 0 or rng.random() < 0.15:
            found = self.places(env, t)
            if found and rng.random() < 0.75:
                return rng.choice(found)
            if t in SCALARS:
                return self.literal(t)
            depth = 0
        d = depth - 1
        if depth > 0 and rng.random() < 0.45:
            return self.control(t, env, d)
        if t == "S":
            order = rng.sample(self.fields, len(self.fields))
            types = [s for _, s in order]
            parts = self.race(types, [self.expr(s, env, d) for s in types], env, 0)
            fields = [f"{m}: {part}" for (m, _), part in zip(order, parts)]
            base = self.places(env, "S")
            if base and len(fields) > 1 and rng.random() < 0.4:
                fields[rng.randrange(len(fields)):] = [f"..{rng.choice(base)}"]
            return f"S {{ {', '.join(fields)} }}"
        if t == "E":
            v, s = rng.choice(self.variants)
            return f"E::{v}" if s is None else f"E::{v}({self.expr(s, env, d)})"
        if t is None or t == ("tuple",):
            return "()"
        if t[0] == "tuple":
            parts = [self.expr(s, env, d) for s in t[1:]]
            parts = ", ".join(self.race(t[1:], parts, env, 0))
            return f"({parts},)" if len(t) == 2 or rng.random() < 0.1 else f"({parts})"
        if t[0] == "Option":
            if t[1] in INTS and rng.random() < 0.3:
                s = rng.choice(INTS + ("felt252",))
                return f"{self.typed(s, env, d)}.try_into()"
            return "None" if rng.random() < 0.3 else f"Some({self.expr(t[1], env, d)})"
        if t == "bool":
            return self.boolean(env, d)
        if t == "felt252":
            if rng.random() < 0.3:
                s = rng.choice(SCALARS)
                return f"{self.typed(s, env, d)}.into()"
            return self.infix(t, env, d, "+-*")
        return self.integer(t, env, d)

    def infix(self, t, env, depth, ops):
        count = self.rng.randint(2, 4)
        parts = [self.operand(t, env, depth) for _ in range(count)]
        first, *rest = self.race([t] * count, parts, env, 0)
        return " ".join([first, *(f"{self.rng.choice(ops)} {part}" for part in rest)])

    def operand(self, t, env, depth):
        rng = self.rng
        text = self.expr(t, env, depth - 1 if rng.random() < 0.6 else 0)
        # An `if` or block may stand here without parentheses, except first in a statement.
        if rng.random() < 0.35 or " " in text and not text.endswith(")"):
            text = f"({text})"
        if (t in SIGNED or t == "felt252") and rng.random() < 0.2:
            text = f"-({text})" if text[0].isdigit() else f"-{text}"
        return text

    def integer(self, t, env, d):
        rng = self.rng
        r = rng.random()
        if r < 0.1:
            m = rng.choice(("wrapping_add", "wrapping_sub"))
            return f"{self.typed(t, env, d)}.{m}({self.expr(t, env, d)})"
        if r < 0.17:
            m = rng.choice(("overflowing_add", "overflowing_sub"))
            x = self.name()
            return (f"{{ let ({x}, _) = {self.typed(t, env, d)}"
                    f".{m}({self.expr(t, env, d)}); {x} }}")
        if r < 0.24:
            half = [s for s, w in DOUBLE.items() if w == t]
            if half:
                return f"{self.typed(half[0], env, d)}.wide_mul({self.expr(half[0], env, d)})"
        if r < 0.32:
            (lo, hi) = limits(t)
            wider = [s for s in INTS if limits(s)[0] >= lo and limits(s)[1] <= hi]
            return f"{self.typed(rng.choice(wider), env, d)}.into()"
        if r < 0.40:
            return f"{self.typed(('Option', t), env, d)}.unwrap_or({self.expr(t, env, d)})"
        if r < 0.44:
            return f"{self.typed(('Option', t), env, d)}.unwrap()"
        if r < 0.50:
            q, r2 = self.name(), self.name()
            by = rng.choice((1, 2, 3, 7, 100))
            return (f"{{ let ({q}, {r2}) = DivRem::div_rem({self.expr(t, env, d)}, "
                    f"{by}_{t}.try_into().unwrap()); {rng.choice((q, r2))} }}")
        return self.infix(t, env, d, "+-*/%&|^" if t in UNSIGNED else "+-*/%")

    def boolean(self, env, d):
        rng = self.rng
        r = rng.random()
        if r < 0.45:
            t = rng.choice(INTS)
            op = rng.choice(("<", "<=", ">", ">=", "==", "!="))
            right = (self.infix(t, env, d - 1, "+-*") if rng.random() < 0.3
                     else self.expr(t, env, 0))
            return f"{self.typed(t, env, d - 1)} {op} {right}"
        if r < 0.6:
            t = rng.choice(("S", "E", "felt252", ("tuple", "u8", "bool"), ("Option", "i8")))
            return f"{self.typed(t, env, d - 1)} == {self.typed(t, env, d - 1)}"
        if r < 0.7:
            return f"!({self.expr('bool', env, d)})"
        if r < 0.75:
            return f"{self.typed(('Option', 'u8'), env, d)}.{rng.choice(('is_some', 'is_none'))}()"
        parts = [f"({self.expr('bool', env, d)})"]
        for _ in range(rng.randint(1, 3)):
            parts += [rng.choice(("&&", "||", "&", "|", "^")), f"({self.expr('bool', env, d)})"]
        return " ".join(parts)

    def control(self, t, env, d):
        rng = self.rng
        r = rng.random()
        if r < 0.35 and env:
            return f"{{ {self.change(env)} {self.expr(t, env, d)} }}"
        if r < 0.5:
            x, s = self.name(), self.some_type()
            inner = [*env, (x, s)]
            return (f"{{ let mut {x}: {self.show(s)} = {self.expr(s, env, d)}; "
                    f"{self.change(inner)} {self.expr(t, inner, d)} }}")
        if r < 0.68:
            return (f"if {self.condition(env, d)} {{ {self.expr(t, env, d)} }} "
                    f"else {{ {self.expr(t, env, d)} }}")
        if r < 0.76:
            x, s = self.name(), rng.choice(SCALARS)
            return (f"if let Some(mut {x}) = ({self.typed(('Option', s), env, d)}) "
                    f"{{ {self.expr(t, [*env, (x, s)], d)} }} else {{ {self.expr(t, env, d)} }}")
        if r < 0.86:
            arms = []
            for v, s in self.variants:
                x = self.name()
                if s is None:
                    arms.append(f"E::{v} => {self.expr(t, env, d)}")
                elif s[0] == "tuple":
                    y = self.name()
                    inner = [*env, (x, s[1]), (y, s[2])]
                    arms.append(f"E::{v}((mut {x}, mut {y})) => {self.expr(t, inner, d)}")
                else:
                    arms.append(f"E::{v}(mut {x}) => {self.expr(t, [*env, (x, s)], d)}")
            rng.shuffle(arms)
            if len(arms) > 1 and rng.random() < 0.3:
                arms[-1] = f"_ => {self.expr(t, env, d)}"
            return f"match ({self.typed('E', env, d)}) {{ {', '.join(arms)} }}"
        if r < 0.93:
            i, n = self.name(), rng.randint(1, 4)
            body = f"{self.change(env)} " if env else ""
            stop = f"if {i} == {n} {{ break {self.expr(t, env, d)}; }}"
            return f"{{ let mut {i} = 0_u8; loop {{ {body}{stop} {i} += 1; }} }}"
        usable = [f for f in self.fns if f[2] == t]
        if usable:
            return self.call(rng.choice(usable), env, d)
        return self.expr(t, env, d)

    def call(self, fn, env, d):
        name, params, _ = fn
        args = []
        for how, s in params:
            if how == "ref":
                found = self.places(env, s)
                if not found:
                    return f"{{ let _z: {self.show(fn[2])} = {self.expr(fn[2], env, 0)}; _z }}"
                args.append(f"ref {self.rng.choice(found)}")
            else:
                args.append(self.expr(s, env, d))
        return f"{name}({', '.join(args)})"

    def function(self, name, with_ref):
        rng = self.rng
        params = [("val", self.some_type()) for _ in range(rng.randint(1, 3))]
        if with_ref:
            params.insert(rng.randrange(len(params) + 1), ("ref", rng.choice(("S",) + SCALARS)))
        self.out = self.some_type()
        env, texts = [], []
        for how, t in params:
            x = self.name()
            env.append((x, t))
            texts.append(f"{'ref' if how == 'ref' else 'mut'} {x}: {self.show(t)}")
        body = []
        for _ in range(rng.randint(0, 3)):
            r = rng.random()
            if r < 0.4:
                x, t = self.name(), self.some_type()
                body.append(f"let mut {x}: {self.show(t)} = {self.expr(t, env, 2)};")
                env.append((x, t))
            elif r < 0.6:
                body.append(self.change(env))
            elif r < 0.7:
                body.append(f"if {self.condition(env, 1)} {{ "
                            f"return {self.expr(self.out, env, 1)}; }};")
            elif r < 0.8:
                i = self.name()
                body.append(f"let mut {i} = 0_u32; while {i} < {rng.randint(1, 5)} {{ "
                            f"{i} += 1; {self.change(env)} }};")
            elif r < 0.9:
                body.append(f"assert({self.expr('bool', env, 1)}, 'a{rng.randint(0, 9)}');")
            elif self.out[0] == "Option":
                x, t = self.name(), rng.choice(INTS)
                body.append(f"let mut {x}: {t} = {self.typed(('Option', t), env, 1)}?;")
                env.append((x, t))
        body.append(self.expr(self.out, env, 3))
        self.fns.append((name, params, self.out))
        return (f"#[inline(never)]\nfn {name}({', '.join(texts)}) -> {self.show(self.out)} {{\n    "
                + "\n    ".join(body) + "\n}\n")

    def observers(self):
        """Functions that show what a random body may hide: the final value of a `ref` argument,
        and the order of reads and writes in a tuple and in a compound assignment."""
        name, params, out = self.fns[0]
        env = [(self.name(), t) for _, t in params]
        args = ", ".join(f"ref {x}" if how == "ref" else x
                         for (x, _), (how, _) in zip(env, params))
        changed = next(x for (x, _), (how, _) in zip(env, params) if how == "ref")
        kept = dict(env)[changed]
        texts = [(env, ("tuple", out, kept), f"let _r = {name}({args}); (_r, {changed})")]
        t, (x, y) = self.rng.choice(INTS), (self.name(), self.name())
        env = [(x, t), (y, self.some_type())]
        parts = ", ".join((x, f"{{ {x} = {self.expr(t, env, 1)}; {y} }}", x))
        texts.append((env, ("tuple", t, env[1][1], t), f"({parts})"))
        op = self.rng.choice("+-*/%")
        texts.append((env, t, f"{x} {op}= {{ {x} = {self.expr(t, env, 0)}; "
                              f"{self.expr(t, env, 1)} }}; {x}"))
        lines = []
        for k, (env, out, body) in enumerate(texts):
            args = ", ".join(f"mut {x}: {self.show(t)}" for x, t in env)
            lines.append(f"#[inline(never)]\nfn g{k}({args}) -> {self.show(out)} {{\n"
                         f"    {body}\n}}\n")
        return lines

    def text(self):
        fields = ", ".join(f"{m}: {t}" for m, t in self.fields)
        variants = ", ".join(v if t is None else f"{v}: {self.show(t)}" for v, t in self.variants)
        functions = [self.function(f"f{k}", k == 0) for k in range(self.rng.randint(2, 4))]
        functions += self.observers()
        return (HEAD + f"#[derive(Copy, Drop, PartialEq)]\nstruct S {{ {fields} }}\n"
                f"#[derive(Copy, Drop, PartialEq)]\nenum E {{ {variants} }}\n" + "".join(functions))


def program(rng):
    return Program(rng).text()


# Names with a meaning before a file declares anything: the prelude, `core` and the rest.
KNOWN = ("core", "assert", "panic", "array", "starknet", "integer", "Array", "Span", "Box", "Panic",
         "PanicResult", "OptionTrait", "ResultTrait", "Into", "TryInto", "Copy", "Drop", "PartialEq",
         "Destruct", "Add", "Not", "Clone", "Default", "u256", "main", "WideMul", "eq", "Self_")


def items(rng):
    """A unit with random declarations. Its bodies are legal unless a name means something else."""
    derives = ("Copy", "Drop", "PartialEq")
    pool = ["A", "B", "f", "g", *(f"A{d}" for d in derives), *(f"B{d}" for d in derives[:2])]
    names, taken = [], set()
    for _ in range(rng.randint(3, 6)):
        x = rng.choice(KNOWN if rng.random() < 0.25 else pool)
        # Two equal names are the easy case, so most units have none.
        if x not in taken or rng.random() < 0.1:
            names.append(x)
            taken.add(x)
    split = rng.randint(1, len(names) - 1) if len(names) > 1 else 0
    lines = ["use core::num::traits::WideMul;"] if rng.random() < 0.3 else []
    for x in names[:split]:
        chosen = [d for d in derives if d != "PartialEq" or rng.random() < 0.5]
        rng.shuffle(chosen)
        cut = rng.randint(1, len(chosen))
        groups = [chosen[:cut], chosen[cut:]]
        lines += [f"#[derive({', '.join(group)})]" for group in groups if group]
        if rng.random() < 0.05:
            lines.append(rng.choice(("#[derive]", "#[derive(Drop)]", "#[inline]")))
        member = rng.choice(("u8", "bool", "Option<u8>"))
        field = rng.choice(("a", "x", "lhs", "core", x))
        lines.append(rng.choice((f"struct {x} {{ {field}: {member} }}",
                                 f"enum {x} {{ {field}: {member}, V }}")))
    calls = names[split:]
    for x in calls:
        if rng.random() < 0.6:
            kind = rng.choice(("", "(never)", "(always)", "(always)"))
            lines.append(f"#[inline{kind}]")
        body = rng.choice(("", "", "assert(x != 9, 'nine'); ", "let _y: felt252 = x.into(); ",
                           "if x == 8 { panic(array!['eight']); } ",
                           "let _y: Option<u16> = x.try_into(); "))
        end = f"{rng.choice(calls)}(x - 1)" if rng.random() < 0.6 else "x"
        lines.append(f"fn {x}(x: u8) -> u8 {{ {body}if x == 0 {{ 1 }} else {{ {end} }} }}")
    return "\n".join(lines) + "\n"


class Flow:
    """A function over `x` and `y`. Blocks, loop heads and loop bodies may hold any statement, and
    now and then a jump or an end that Cairo refuses there."""

    def __init__(self, rng):
        self.rng = rng
        self.loop = None

    def within(self, loop, write):
        """What `write` gives inside a loop: the type of its `break`s, or `while`."""
        self.loop, outer = loop, self.loop
        text = write()
        self.loop = outer
        return text

    def value(self, t, depth):
        rng, d = self.rng, depth - 1
        if depth > 0 and rng.random() < 0.4:
            return rng.choice((
                lambda: f"{{ {self.body(t, d)} }}",
                lambda: f"if {self.test(d)} {{ {self.body(t, d)} }} else {{ {self.body(t, d)} }}",
                lambda: f"match Some(x) {{ Some(_) => {self.value(t, d)}, "
                        f"None => {self.value(t, d)} }}",
                lambda: self.within(t, lambda: f"loop {{ {self.statement(d)} "
                                               f"break {self.value(t, d)}; }}"),
            ))()
        if rng.random() < 0.06:
            return "None.unwrap()"
        return rng.choice({"u8": ("x", "y", "x", "5", "7_u8", "x / 2"), "()": ("()", "{}"),
                           "bool": ("x < y", "x != 3", "true")}[t])

    def test(self, depth):
        if self.rng.random() < 0.2:
            return f"({{ if x > 9 {{ {self.jump(0.4)} }} {self.value('bool', 0)} }})"
        if depth > 0 and self.rng.random() < 0.3:
            return f"({{ {self.body('bool', depth - 1)} }})"
        if self.rng.random() < 0.15:
            # Sometimes the right side never gives a value. Then the compiler panics.
            right = self.rng.choice((f"({{ {self.body('bool', depth - 1)} }})", f"g({{ {self.jump()} }})",
                                     f"g({{ {self.body('bool', depth - 1)} }})", "y > 7"))
            return f"x != 1 {self.rng.choice(('&&', '||'))} {right}"
        return self.rng.choice(("x < y", "x != 3", "x > 200"))

    def body(self, t, depth):
        """The inside of a block. Mostly it ends with a value of the type `t`."""
        rng = self.rng
        text = self.statement(depth) if rng.random() < 0.6 else ""
        r = rng.random()
        if t == "()" and r < 0.7:
            return text
        if r < 0.78 and (t != "bool" or r < 0.03):
            return f"{text} {self.jump()}"
        return f"{text} {self.value(t if r < 0.98 else rng.choice(('u8', '()')), depth)}"

    def jump(self, odd=0.05):
        """A jump. With the chance `odd` it is one that may be refused here."""
        rng = self.rng
        wild = [f"break {self.value('u8', 0)};", "break;", "break ();", "continue;",
                "break { return 4; };"]
        legal = ["return x;", "return 9;"]
        if self.loop in ("while", "()"):
            legal += ["break;", "break;", "continue;"]
        elif self.loop:
            legal += [f"break {self.value(self.loop, 0)};"] * 2 + ["continue;"]
        return rng.choice(wild if rng.random() < odd else legal)

    def statement(self, depth):
        rng, d = self.rng, depth - 1
        if depth <= 0:
            return rng.choice(("x = x / 2;", "x = y;", f"if x > 9 {{ {self.jump()} }}"))

        def inner():
            return self.within("while", lambda: self.body("()", d))
        return rng.choice((
            lambda: f"while {self.test(d)} {{ x = x / 2; {inner()} }}",
            lambda: f"while let Some(_) = (if {self.test(d)} {{ x = x / 2; Some(x) }} "
                    f"else {{ None }}) {{ {inner()} }}",
            lambda: self.within("()", lambda: f"loop {{ {self.statement(d)} {self.jump()} }}"),
            lambda: f"if {self.test(d)} {{ {self.body('()', d)} }}",
            lambda: f"if {self.test(d)} {{ {self.jump()} }}",
            lambda: f"{{ {self.body('()' if rng.random() < 0.9 else 'u8', d)} }}",
            lambda: f"x = {self.value('u8', d)};",
        ))()

    def text(self):
        return (f"fn g(b: bool) -> bool {{ b }}\nfn f(mut x: u8, y: u8) -> u8 {{ "
                f"{self.statement(2)} {self.body('u8', 2)} }}\n")


def flow(rng):
    return Flow(rng).text()


WAITING = "core::num::traits::{OverflowingAdd, WideMul, WrappingAdd}"


class Opened:
    """A function whose variables get values with unknown types. The uses hold every operator and
    method, and what fixes a type stands before a use, after it or nowhere. Each variable has a type
    in mind that the text need not say, and now and then a use has another one."""

    TYPES = ("u8", "u16", "u64", "i16", "felt252", "bool", "()", "E", "Option<u8>", "Option<u16>",
             "Option<()>", "Result<(), u8>", "Result<u8, ()>")
    FIXED = {"u8": "x", "u16": "y", "bool": "b"}

    def __init__(self, rng):
        self.rng = rng
        self.vars = []

    def value(self, t, depth=1):
        """A value for the type `t`. Most forms do not say this type."""
        rng = self.rng
        if rng.random() < 0.02:
            t = rng.choice(self.TYPES)
        found = [x for x, s in self.vars if s == t]
        if found and rng.random() < 0.35:
            return rng.choice(found)
        if depth and rng.random() < 0.3:
            a, b = self.value(t, 0), self.value(t, 0)
            return rng.choice((f"if b {{ {a} }} else {{ {b} }}", f"{{ {a} }}",
                               f"{{ let mut _i = {a}; _i }}", f"Some({a}).unwrap()",
                               f"None.unwrap_or({a})", f"loop {{ break {a}; }}",
                               f"match Some({a}) {{ Some(_i) => _i, None => {b} }}"))
        forms = ["None.unwrap()"]
        if t in self.FIXED:
            forms += [self.FIXED[t]] * 2
        if t in ("u8", "u16", "u64", "i16", "felt252"):
            forms += ["1", "7", f"3_{t}", "x.into()", "y.try_into().unwrap()"]
            forms += ["x + 1"] if t == "u8" else ["y.into()"]
        elif t == "bool":
            forms += ["true", "!b", "!None.unwrap()", "x.into() == 1_u16", "None == Some(x)"]
        elif t == "()":
            forms += ["()", "()", "{}"]
        elif t == "E":
            forms += ["E::P(1)", "E::Q", "E::U", "E::P"]
        elif t.startswith("Option"):
            inner = t[7:-1]
            forms += ["None", "None", "Some", "Option::Some", f"Some({self.value(inner, 0)})"]
            forms += ["y.try_into()"] if inner != "()" else []
        else:
            ok, err = t[7:-1].split(", ")
            forms += ["Ok", "Err", "Result::Ok", f"Ok({self.value(ok, 0)})",
                      f"Err({self.value(err, 0)})"]
        return rng.choice(forms)

    def use(self):
        rng = self.rng
        x, t = rng.choice(self.vars)
        forms = [f"{x} = {self.value(t)};", f"let _t: {t} = {x};",
                 f"let _t = {self.value(t)} {rng.choice(('==', '!='))} {self.value(t)};",
                 f"while {self.value(t)} == {x} {{ {x} = {self.value(t)}; break; }}"]
        if t in ("u8", "u16", "u64", "i16", "felt252"):
            op = rng.choice("+-*" if t == "felt252" else "+-*/%")
            other = rng.choice(("u16", "u64", "felt252"))
            forms += [f"{x} {op}= {self.value(t)};"] * 4 + [
                f"let _t = {self.value(t)} {op} {self.value(t)};",
                f"let _t: {other} = {x}.into();", f"let _t: Option<{other}> = {x}.try_into();",
                f"let _t = {self.value(t)} < {self.value(t)};",
                f"let _t = {x}.{rng.choice(('wrapping_add', 'wide_mul', 'overflowing_add'))}"
                f"({self.value(t)});"]
            if t == "u16":
                forms += [f"change(ref {x});", f"take({self.value('u8')}, {self.value(t)});"]
        elif t == "bool":
            forms += [f"let _t = {x} {rng.choice(('&&', '||', '&', '^'))} {self.value(t)};",
                      f"let _t = !{x};", f"assert({self.value(t)}, {self.value('felt252')});"]
        elif t.startswith("Option"):
            forms += [f"let _t = {x}.{rng.choice(('is_some()', 'is_none()', 'unwrap()'))};",
                      f"let _t = {x}.unwrap_or({self.value(t[7:-1])});",
                      f"if let Some(_z) = {x} {{ let _t: {t[7:-1]} = _z; }}",
                      f"if let Some(mut _z) = {x} {{ _z = {self.value(t[7:-1])}; }}"]
        elif t.startswith("Result"):
            forms += [f"match {x} {{ Ok(_z) => {{ let _t = _z; }}, Err(_) => {{}} }}"]
        return rng.choice(forms)

    def text(self):
        rng = self.rng
        lines = []
        for x in ("m", "n")[:rng.randint(1, 2)]:
            t = rng.choice(self.TYPES + ("u8", "u16", "u64") * 3)
            written = f": {t}" if rng.random() < 0.3 else ""
            lines.append(f"let mut {x}{written} = {self.value(t)};")
            self.vars.append((x, t))
            lines += [self.use() for _ in range(rng.randint(0, 2))]
        x, out = rng.choice(self.vars)
        if rng.random() < 0.4:
            out = rng.choice(self.TYPES)
        return (f"use {WAITING};\n#[derive(Copy, Drop, PartialEq)] enum E {{ P: u8, Q, U: () }}\n"
                "fn take(_a: u8, _b: u16) {}\nfn change(ref a: u16) { a = 3; }\n"
                f"fn f(x: u8, y: u16, b: bool) -> {out} {{\n    " + "\n    ".join(lines)
                + f"\n    {self.value(out)}\n}}\n")


def opened(rng):
    return Opened(rng).text()


def mutant(rng, text):
    """The text with one token removed, doubled, swapped or replaced."""
    tokens = TOKEN.findall(text)
    solid = [k for k, t in enumerate(tokens) if not t.isspace() and not t.startswith("//")]
    k = rng.choice(solid)
    kind = rng.randrange(5)
    if kind == 0:
        tokens[k] = " "
    elif kind == 1:
        tokens[k] += f" {tokens[k]}"
    elif kind == 2:
        other = rng.choice(solid)
        tokens[k], tokens[other] = tokens[other], tokens[k]
    elif kind == 3:
        operators = ("+", "-", "*", "/", "%", "&", "|", "^", "<", ">=", "==", "&&", "||")
        spots = [j for j in solid if tokens[j] in operators]
        if spots:
            tokens[rng.choice(spots)] = rng.choice(operators)
    else:
        words = [j for j in solid if re.fullmatch(r"\w+", tokens[j])]
        tokens[rng.choice(words)] = tokens[rng.choice(words)]
    return "".join(tokens)
