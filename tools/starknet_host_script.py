"""Scripts for conformance/starknet-host/script.cairo, and the frames that its reports show."""
import json
import random
import subprocess

PRIME = 2**251 + 17 * 2**192 + 1
GAS = 2**40
SETTERS = ("block_number", "block_timestamp", "sequencer_address", "version", "account_contract_address",
           "max_fee", "transaction_hash", "chain_id", "nonce", "signature")
CALLS = ("StorageRead", "StorageWrite", "EmitEvent", "SendMessageToL1", "GetExecutionInfo", "CallContract",
         "LibraryCall", "Deploy", "ReplaceClass", "GetClassHashAt", "GetBlockHash")
# Arguments by code: `f` a word, `s` a list with its length. Codes 11 to 14 are no system calls.
SHAPES = ("ff", "fff", "ss", "fs", "", "ffs", "ffs", "ffsf", "f", "f", "f", "", "s", "s", "")
REPORT, PANIC, RETURN, PUBLISH = 11, 12, 13, 14
PLAIN, FULL, OTHER = 101, 102, 103  # class hashes: first; first, second, constructor; second
NOWHERE, NOCLASS, NOENTRY = 11, 999, 77


def text(s):
    return int.from_bytes(s.encode(), "big")


BUDGETS = range(0, 20_000, 1_999)  # gas left after the price, with which a callee may run dry
FAILED, UNFINISHED = text("ENTRYPOINT_FAILED"), text("CONSTRUCTOR_FAILED")
EXHAUSTED = [text("Out of gas")]
# Failures without a frame. If one were misread as a frame, or the reverse, the replay would fail.
UNSTARTED = [[text(w) for w in words] for words in (
    ["Syscall out of gas"], ["CONTRACT_NOT_DEPLOYED", "ENTRYPOINT_FAILED"],
    ["ENTRYPOINT_NOT_FOUND", "ENTRYPOINT_FAILED"], ["CLASS_HASH_NOT_DECLARED"], ["CLASS_HASH_NOT_FOUND"],
    ["CONTRACT_ALREADY_DEPLOYED"], ["INVALID_CALLDATA_LEN"])]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def words(x):
    """Integers for the canonical decimal strings of the runner."""
    if isinstance(x, list):
        return [words(y) for y in x]
    require(isinstance(x, str) and x.isascii() and x.isdigit() and str(int(x)) == x and int(x) < PRIME,
            "expected a canonical word")
    return int(x)


def strings(x):
    return [strings(y) for y in x] if isinstance(x, list) else str(x)


def op(code, *args):
    """One instruction. A list argument gets its length in front."""
    out = [code]
    for kind, arg in zip(SHAPES[code], args, strict=True):
        out += [len(arg), *arg] if kind == "s" else [arg]
    return out


def wire(script):
    """A script as calldata: the length comes first."""
    return [len(script), *script]


def unwire(data):
    """The script in some calldata. The entry point refuses anything else before its first call."""
    return data[1:] if data and data[0] == len(data) - 1 else None


def call(to, entry, script):
    return op(5, to, entry, wire(script))


def library(cls, entry, script):
    return op(6, cls, entry, wire(script))


def create(cls, salt, script, zero):
    return op(7, cls, salt, wire(script), zero)


def parse(script):
    """Instructions up to the first one that ends the script."""
    at, out = 0, []
    while at < len(script):
        code, args = script[at], []
        at += 1
        for kind in SHAPES[code]:
            if kind == "s":
                size = script[at]
                args.append(script[at + 1:at + 1 + size])
                at += 1 + size
            else:
                args.append([script[at]])
                at += 1
        require(at <= len(script), "script ends inside an instruction")
        out.append((code, args))
        if code in (REPORT, PANIC, RETURN):
            break
    return out


class Runner:
    """The observation program, built from bench/host/runner."""

    def __init__(self, path, work):
        self.path, self.work, self.known = path, work, {}

    def __call__(self, *args):
        done = subprocess.run([self.path, *map(str, args)], stdout=subprocess.PIPE, check=True)
        return json.loads(done.stdout)

    def scenario(self, unit, scenario):
        path = self.work / "scenario.json"
        path.write_text(json.dumps(scenario))
        return self("run", unit, path)

    def address(self, salt, cls, data, deployer):
        key = (salt, cls, tuple(data), deployer)
        if key not in self.known:
            path = self.work / "tuples.json"
            path.write_text(json.dumps([strings([salt, cls, list(data), deployer])]))
            self.known[key] = int(self("addresses", path)[0])
        return self.known[key]


class Episode:
    """A sequence of transactions in one state."""

    def __init__(self, runner, name, tx=None, blocks=((3, 333),), keys=(1, 2, 3), differs=()):
        self.runner, self.name, self.keys, self.differs = runner, name, keys, list(differs)
        self.tx, self.blocks, self.steps = tx or {}, blocks, []
        self.derive, self.addresses = {}, {NOWHERE}

    def place(self, here, cls, salt, data, zero):
        """Register a deployment, and all that its constructor deploys."""
        if cls not in (PLAIN, FULL, OTHER):
            return
        key = (salt, cls, tuple(data), 0 if zero else here)
        address = self.runner.address(*key)
        fresh = key not in self.derive
        self.derive[key] = address
        self.addresses.add(address)
        if fresh and cls == FULL:
            self.visit(address, data)

    def visit(self, here, data):
        for code, args in parse(unwire(data) or []):
            if code == 5:
                self.visit(args[0][0], args[2])
            elif code == 6:
                self.visit(here, args[2])
            elif code == 7:
                self.place(here, args[0][0], args[1][0], args[2], args[3][0])

    def direct(self, here, name, gas, *args, caller=17):
        """One system call with chosen gas, as its own transaction."""
        if name in ("CallContract", "LibraryCall", "Deploy"):
            code = CALLS.index(name)
            self.visit(here, wire(op(code, *(a if k == "s" else a[0] for a, k in zip(args, SHAPES[code])))))
        self.addresses.add(here)
        self.steps.append(dict(address=str(here), caller=str(caller),
                               calls=[[name, str(gas), strings(list(args))]]))

    def run(self, here, entry, script, gas=GAS, caller=17):
        self.raw(here, entry, wire(script), gas, caller)

    def raw(self, here, entry, data, gas, caller=17):
        self.visit(here, data)
        self.addresses.add(here)
        self.steps.append(dict(address=str(here), caller=str(caller), entry=str(entry),
                               calldata=strings(data), gas=gas))

    def spec(self):
        return dict(
            name=self.name, differs=strings(self.differs),
            tx={f"set_{k}": strings(v) for k, v in self.tx.items()}, blocks=strings([list(b) for b in self.blocks]),
            derive=[strings([s, c, list(d), f, a]) for (s, c, d, f), a in self.derive.items()], steps=self.steps,
            watch=dict(addresses=strings(sorted(self.addresses)), keys=strings(list(self.keys))))


class Generator:
    """Random scripts. Every salt is new, so no random deployment meets the pinned difference."""

    def __init__(self, seed, first, second):
        self.rng, self.first, self.second, self.salt = random.Random(seed), first, second, 1000

    def word(self):
        return self.rng.choice((0, 1, 7, 2**128, PRIME - 1, self.rng.randrange(PRIME)))

    def some(self, limit=3):
        return [self.word() for _ in range(self.rng.randrange(limit + 1))]

    def child(self, depth):
        r = self.rng.random()
        if r < 0.1:
            return op(PANIC, self.some())
        if r < 0.2:
            return op(RETURN, self.some())
        return self.script(depth - 1) + (op(REPORT) if r < 0.45 else [])

    def script(self, depth):
        rng, out = self.rng, []
        for _ in range(rng.randrange(1, 5)):
            code = rng.choice([0, 0, 1, 1, 1, 2, 2, 3, 4, 8, 9, 10, PUBLISH] + [5, 5, 5, 6, 6, 7] * (depth > 0))
            domain = int(rng.random() < 0.1)
            to = rng.choice(self.targets + self.targets + [NOWHERE])
            entry = rng.choice((self.first, self.first, self.first, self.second, self.second, NOENTRY))
            cls = rng.choice((PLAIN, FULL, FULL, OTHER, NOCLASS))
            if code == 0:
                out += op(0, domain, rng.randrange(1, 4))
            elif code == 1:
                out += op(1, domain, rng.randrange(1, 4), self.word())
            elif code == 2:
                out += op(2, self.some(), self.some())
            elif code == 3:
                out += op(3, self.word(), self.some())
            elif code in (4, PUBLISH):
                out += op(code)
            elif code == 5:
                out += call(to, entry, self.child(depth))
            elif code == 6:
                out += library(cls, entry, self.child(depth))
            elif code == 7:
                self.salt += 1
                data = wire(self.child(depth)) if rng.random() < (0.95 if cls == FULL else 0.3) else []
                out += op(7, cls, self.salt, data, rng.randrange(2))
            elif code == 8:
                out += op(8, cls)
            elif code == 9:
                out += op(9, to)
            else:
                out += op(10, rng.choice((3, 4)))
        return out

    def episode(self, runner, name):
        rng = self.rng
        tx = dict(block_number=rng.randrange(2**64), block_timestamp=rng.randrange(2**64),
                  sequencer_address=rng.randrange(2**251), version=3, account_contract_address=rng.randrange(2**251),
                  max_fee=rng.randrange(2**128), transaction_hash=self.word(), chain_id=self.word(), nonce=self.word(),
                  signature=self.some())
        e = Episode(runner, name, {k: v for k, v in tx.items() if rng.random() < 0.5})
        self.targets = [deploy(e, cls, salt) for salt, cls in enumerate((PLAIN, FULL, OTHER), 1)]
        for _ in range(3):
            script = self.script(2) + (op(REPORT) if rng.random() < 0.15 else [])
            gas = GAS if rng.random() < 0.8 else rng.randrange(20_000, 1_000_000)
            e.run(rng.choice(self.targets), rng.choice((self.first, self.second)), script, gas, rng.choice((17, 18)))
        return e


def deploy(e, cls, salt):
    data = wire([]) if cls == FULL else []
    e.direct(0, "Deploy", 10**7, [cls], [salt], data, [1])
    return e.derive[(salt, cls, tuple(data), 0)]


def prices(runner, first):
    """Every system call one unit below its price, at its price and one above."""
    e = Episode(runner, "prices")
    a = deploy(e, PLAIN, 1)
    requests = dict(
        StorageRead=(5000, [0], [1]), StorageWrite=(5000, [0], [1], [5]), EmitEvent=(1000, [1], [2, 3]),
        SendMessageToL1=(5000, [9], [4]), GetExecutionInfo=(1000,), CallContract=(61000, [a], [first], []),
        LibraryCall=(61000, [PLAIN], [first], []), Deploy=(80000, [PLAIN], [2], [], [0]),
        ReplaceClass=(5000, [PLAIN]), GetClassHashAt=(5000, [a]), GetBlockHash=(5000, [3]))
    for name, (price, *args) in requests.items():
        for gas in (0, price - 1, price, price + 1):
            e.direct(a, name, gas, *args)
            if name in ("StorageWrite", "Deploy") and gas >= price:
                args[1] = [args[1][0] + 1]
    # The callee first pays 10000 out of its budget, and then runs out of gas or not.
    for gas in BUDGETS:
        e.direct(a, "CallContract", 61_000 + gas, [a], [first], [0])
        e.direct(a, "Deploy", 80_000 + gas, [FULL], [90 + gas], [0], [1])
    return e


def failures(runner, first, second):
    """Every failure of the host that a program can see, also with words outside the address range."""
    e = Episode(runner, "failures")
    a, b, c = (deploy(e, cls, salt) for salt, cls in enumerate((PLAIN, FULL, OTHER), 1))
    big = PRIME - 1
    for d in (1, big):
        e.direct(a, "StorageRead", 10**6, [d], [1])
        e.direct(a, "StorageWrite", 10**6, [d], [1], [5])
    for cls in (0, NOCLASS, 2**251, big):
        e.direct(a, "ReplaceClass", 10**6, [cls])
        e.direct(a, "LibraryCall", 10**6, [cls], [first], [0])
        e.direct(a, "Deploy", 10**6, [cls], [5], [0], [0])
    for to in (0, NOWHERE, 2**251, big):
        e.direct(a, "CallContract", 10**6, [to], [first], [0])
        e.direct(a, "GetClassHashAt", 10**6, [to])
    for to in (a, c):
        for entry in (first, second, NOENTRY):
            e.direct(b, "CallContract", 10**6, [to], [entry], [0])
    for cls in (PLAIN, OTHER):
        for entry in (first, second):
            e.direct(b, "LibraryCall", 10**6, [cls], [entry], [0])
    e.direct(a, "Deploy", 10**6, [PLAIN], [6], [1], [0])            # arguments without a constructor
    e.direct(a, "Deploy", 10**6, [PLAIN], [6], [], [0])             # the address is still free
    e.direct(a, "Deploy", 10**6, [PLAIN], [6], [], [0])             # now it is not; the class is the same
    e.direct(a, "Deploy", 10**6, [FULL], [7], wire(op(PANIC, [])), [0])
    e.direct(a, "Deploy", 10**6, [FULL], [8], wire(op(PANIC, [1, 2])), [0])
    e.direct(a, "Deploy", 10**6, [FULL], [9], [], [0])              # calldata that the constructor refuses
    e.direct(a, "CallContract", 10**6, [a], [first], [])
    e.direct(a, "GetBlockHash", 10**6, [2**64 - 1])
    for data in ([], [1], [1, 2, 3]):
        e.direct(a, "CallContract", 10**6, [b], [first], wire(op(PANIC, data)))
        e.direct(a, "CallContract", 10**6, [b], [first], wire(op(RETURN, data)))
    return e


def rollback(runner, first, second):
    """Everything a failed frame did is undone, and what its caller did before stays."""
    e = Episode(runner, "rollback")
    a, b, c = (deploy(e, cls, salt) for salt, cls in enumerate((FULL, FULL, OTHER), 1))
    salt = iter(range(100, 200))

    def busy(v):
        return op(1, 0, 1, v) + op(2, [v], [v]) + op(3, v, [v]) + op(8, PLAIN) + op(7, PLAIN, next(salt), [], 0)

    def look(to):
        return op(0, 0, 1) + op(9, to)
    for make in (lambda s: call(b, first, s), lambda s: library(FULL, second, s),
                 lambda s: create(FULL, next(salt), s, 1)):
        e.run(a, first, busy(10) + make(busy(20) + op(REPORT)) + look(a) + op(PUBLISH))
        e.run(a, first, make(busy(21) + make(busy(22) + op(REPORT)) + look(b)) + look(b))
        e.run(a, first, make(make(busy(23)) + busy(24) + op(REPORT)) + look(b))
        e.run(b, first, op(1, 0, 2, 5) + make(busy(25)) + op(REPORT))
    e.run(b, first, op(8, FULL) + call(b, second, op(4)) + op(8, PLAIN) + call(b, second, []) + look(b))
    # Callers and addresses through calls, library calls and constructors.
    e.run(a, first, op(8, FULL) + op(4) + call(b, first, op(4) + library(PLAIN, first, op(4) + call(a, first, op(4)))))
    e.run(a, first, create(FULL, next(salt), op(4) + op(1, 0, 3, 9) + library(OTHER, second, op(4) + op(0, 0, 3)), 0))
    # Events of one contract around a call that comes back to it.
    e.run(a, first, op(2, [1], []) + call(b, first, call(a, first, op(2, [2], []) + op(3, 2, []))) + op(2, [3], [])
          + op(3, 3, []))
    e.run(c, second, call(c, second, op(2, [4], []) + op(REPORT)) + op(2, [5], []))
    return e


def redeploy(runner):
    """The refused second deployment, which replaces the class in the runner but not in the model."""
    e = Episode(runner, "redeploy")
    a = deploy(e, PLAIN, 1)
    e.direct(a, "ReplaceClass", 10**6, [FULL])
    deploy(e, PLAIN, 1)
    e.differs = [a, FULL, PLAIN]
    return e


def episodes(runner, first, second, seed, count):
    """Targeted episodes, then `count` random ones."""
    fixed = [prices(runner, first), failures(runner, first, second), rollback(runner, first, second), redeploy(runner),
             costs(runner, first)]
    g = Generator(seed, first, second)
    return [e.spec() for e in fixed + [g.episode(runner, f"random {seed}.{k}") for k in range(count)]]


def costs(runner, first):
    """First frames for every ending that a nested frame may have, to learn what it costs."""
    e = Episode(runner, "costs")
    a = deploy(e, PLAIN, 1)
    salt = iter(range(5000, 6000))
    ops = [lambda: op(0, 0, 1), lambda: op(0, 1, 1), lambda: op(1, 0, 1, 2), lambda: op(1, 1, 1, 2),
           lambda: op(2, [1], [2]), lambda: op(3, 1, [2]), lambda: op(4), lambda: op(8, PLAIN), lambda: op(8, NOCLASS),
           lambda: op(9, a), lambda: op(10, 3), lambda: op(10, 4), lambda: op(PUBLISH), lambda: call(a, first, []),
           lambda: call(NOWHERE, first, []), lambda: library(PLAIN, first, []), lambda: library(NOCLASS, first, []),
           lambda: create(FULL, next(salt), [], 0), lambda: create(FULL, next(salt), [], 1),
           lambda: create(NOCLASS, next(salt), [], 0)]
    for make in ops:
        e.run(a, first, make())
        e.run(a, first, make() + op(REPORT))
    for size in range(4):
        e.run(a, first, op(PANIC, [1] * size))
        e.run(a, first, op(RETURN, [1] * size))
    e.run(a, first, [])
    e.run(a, first, op(REPORT))
    e.raw(a, first, [], GAS)
    for gas in BUDGETS:
        e.run(a, first, [], gas + 10_000)
    return e


class Costs:
    """Gas between what a report shows and the gas in a request, a reply, a budget and a result.

    Learned from first frames, where the runner shows both, and all first frames must agree. Nested
    frames run the same compiled code, so the same differences hold there.
    """

    WORD = 1570  # for each word that a report copies from a reply; any other value fails to fit

    def __init__(self):
        self.table, self.frames, self.unpriced = {}, 0, 0

    def learn(self, key, value):
        require(self.table.setdefault(key, value) == value, f"unsteady cost {key}")

    def __getitem__(self, key):
        require(key in self.table, f"unknown cost {key}")
        return self.table[key]

    @staticmethod
    def start(script):
        """Until the first call. The flag of a deployment is read in front of it."""
        code, args = parse(script)[0]
        return "start", code, args[3] != [0] if code == 7 else None

    @staticmethod
    def whole(data):
        """A frame without calls, or None. The words that it copies count, not their values."""
        script = unwire(data)
        if script is None:
            return "whole", tuple(data)
        ops = parse(script)
        if ops and ops[0][0] not in (REPORT, PANIC, RETURN):
            return None
        return "whole", ops[0][0] if ops else None, len(ops[0][1][0]) if ops and ops[0][1] else 0

    @staticmethod
    def finish(script, record):
        """After the last call, without the part that depends on the copied words."""
        code, *_, flag, data = record
        end = parse(script)[-1][0]
        return "finish", code, flag, len(data) if flag == "done" else None, end == REPORT

    @classmethod
    def copied(cls, record):
        flag, data = record[-2:]
        return cls.WORD * (sum(map(len, data)) if flag == "done" else len(data))

    def learn_from(self, data, gas, row):
        """Use a first frame, where the calls are known, and check that its report shows the same."""
        calls, left, out, script = words_of(row["calls"]), int(row["left"]), words(row["data"]), unwire(data)
        if out == EXHAUSTED:
            if script == []:
                self.learn(("exhausted", gas), left)
            return
        if self.whole(data):
            require(not calls, "a call before the script")
            self.learn(self.whole(data), gas - left)
            return
        self.learn(self.start(script), gas - calls[0][1])
        records = report(script, out)
        require(len(records) == len(calls), "report misses a call")
        for r, c in zip(records, calls):
            require([r[1], r[3], r[2], r[5], r[6]] == [c[0], c[1], c[2], c[4], c[5]], "report differs from the call")
            self.learn(("shift", r[0], r[5]), r[4] - c[3])
        self.learn(self.finish(script, records[-1]), calls[-1][3] - left - self.copied(records[-1]))


def report(script, log):
    """Records of one report: code, name, arguments, gas before, gas after, status, data."""
    at, out = 0, []
    for code, args in parse(script):
        if code == REPORT:
            break
        require(code not in (PANIC, RETURN) and log[at] == code, "report does not follow the script")
        so_far, before, after, failed, lists = log[:at], *log[at + 1:at + 5]
        at += 5
        data = []
        for _ in range(lists):
            data.append(log[at + 1:at + 1 + log[at]])
            at += 1 + log[at]
        if code == PUBLISH:
            args = [[text("report")], so_far]
        elif code == 7:
            args = [*args[:3], [int(args[3] != [0])]]
        out.append((code, CALLS[2 if code == PUBLISH else code], args, before, after,
                    "failed" if failed else "done", data[0] if failed else data))
    require(at == len(log), "report is longer than the script")
    return out


def words_of(calls):
    return [(name, int(gas), words(args), int(after), flag, words(data)) for name, gas, args, after, flag, data in calls]


def frame(gas, data, calls, ending, out, left):
    """A frame in the form that tools/check_starknet_host.lean reads."""
    return dict(gas=str(gas), data=strings(data), ending=ending, out=strings(out), left=str(left),
                calls=[[str(text(name)), str(g), strings(args), str(after), flag, strings(answer)]
                       for name, g, args, after, flag, answer in calls])


def nested(table, calls):
    """The frames below these calls. Budgets and results come from the reports, not from the host."""
    out = []
    for name, gas, args, after, flag, answer in calls:
        if name not in ("CallContract", "LibraryCall", "Deploy") or name == "Deploy" and args[0] != [FULL]:
            continue
        if flag == "failed" and answer in UNSTARTED:
            continue
        data, script = args[2], unwire(args[2])
        done = flag == "done"
        if not done:
            require(answer[-1] == (UNFINISHED if name == "Deploy" else FAILED), "unmarked failure")
        result = answer[-1] if done else answer[:-1]
        inner = []
        if not done and result == EXHAUSTED:
            # The report is lost. The budget is what the price list says, and calls are not shown.
            budget = gas - (80_000 if name == "Deploy" else 61_000) + 10_000
            left = after
            if script == []:
                left = table["exhausted", budget]
            else:
                table.unpriced += 1
        elif table.whole(data):
            budget, left = after + table[table.whole(data)], after
        else:
            records = report(script, result)
            inner = [(n, g, a, late - table["shift", code, f], f, x) for code, n, a, g, late, f, x in records]
            budget = records[0][3] + table[table.start(script)]
            left = inner[-1][3] - table[table.finish(script, records[-1])] - table.copied(records[-1])
        table.frames += 1
        out += [frame(budget, data, inner, "returned" if done else "panicked", result, left), *nested(table, inner)]
    return out


def replay(table, spec, seen, classes):
    """One episode for the Lean host."""
    steps = []
    for step, row in zip(spec["steps"], seen["steps"], strict=True):
        calls = words_of(row["calls"])
        if "calls" in step:
            gas, data, end = 2**64 - 1, [], ("returned", [], 0)
        else:
            gas, data = step["gas"], words(step["calldata"])
            end = row["ending"], words(row["data"]), int(row["left"])
        steps.append(dict(
            frame=dict(cls="1", caller=step["caller"], address=step["address"], selector="0", data=strings(data),
                       gas=str(gas)),
            frames=[frame(gas, data, calls, *end), *nested(table, calls)]))
    empty = {f"set_{k}": [] if k == "signature" else "0" for k in SETTERS}
    return dict(name=spec["name"], tx={**empty, **spec["tx"]}, blocks=spec["blocks"], derive=spec["derive"],
                differs=spec["differs"], steps=steps, world=seen["world"],
                declared=[[c["hash"], c["entries"], c["constructor"]] for c in classes])
