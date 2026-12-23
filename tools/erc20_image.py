"""Untrusted witness builder for the two pinned ERC20 images.

No runner trace is imported. Hints only propose assignments. The Lean
checker decodes the actual words and verifies the resulting memory.
"""
from check_token_storage import GAS, number, require

from stone_image import P, RET, Stone

BUILTINS = {"pedersen": 3, "range_check": 1, "poseidon": 6}


class Image(Stone):
    def __init__(self, program, call, row, hashes):
        self.program = program
        self.hashes = hashes
        self.call = call
        self.row = row
        self.effects = []
        self.mem = {}
        self.pc, self.ap, self.fp = 0, 0, 0
        self.start = len(program['words']) + 3
        self.stack = self.start + 8
        self.top = self.stack + 2048
        self.bases = {}
        self.ends = {}
        self.hints = {pc + 1: hs for pc, hs in program['hints']}
        _, offset, names = program['entries'][call['name']]
        self.pc = 1 + offset
        for name in names:
            self.bases[name] = self.top
            self.ends[name] = self.top + BUILTINS[name] * row['builtins'].get(name + '_builtin', 0)
            self.top = self.ends[name]
        self.system = self.cursor = self.top
        self.top += 256
        data = list(map(number, call['calldata']))
        self.data = self.alloc(data)
        self.write(1, *program['words'], RET, self.start)
        self.write(self.start, 4050, 0, 0, 491, 0, 0, 0, 0)
        args = [*self.bases.values(), GAS - 10000, self.system, self.data, self.data + len(data), 0, 0]
        self.write(self.stack, *args)
        self.fp = self.ap = self.stack + len(args)

    def alloc(self, cells):
        p = self.top
        self.top += max(1, len(cells))
        self.write(p, *cells)
        return p

    def get(self, p):
        if p not in self.mem:
            for name, n in [('pedersen', 2), ('poseidon', 3)]:
                if name in self.bases and self.bases[name] <= p < self.ends[name]:
                    start = p - (p - self.bases[name]) % BUILTINS[name]
                    if all(i in self.mem for i in range(start, start + n)):
                        xs = [self.mem[i] for i in range(start, start + n)]
                        out = self.hashes(name, xs)
                        self.write(start + n, *out)
        return self.mem.get(p)

    def address(self, x):
        return {'AP': self.ap, 'FP': self.fp}[x['register']] + x['offset']

    def value(self, arg):
        if 'Deref' in arg:
            return self.read(self.address(arg['Deref']))
        if 'Immediate' in arg:
            return int(arg['Immediate'], 16) % P
        b = arg['BinOp']
        require(b['op'] == 'Add', 'unexpected operand')
        return (self.read(self.address(b['a'])) + self.value(b['b'])) % P

    def syscall(self, p):
        require(p == self.cursor, 'noncontiguous system segment')
        e = self.row['effects'][len(self.effects)]
        tag = e[0]
        self.effects.append(p)
        header = [int.from_bytes(tag.encode(), 'big'), number(e[1])]
        if tag == 'GetExecutionInfo':
            inputs = []
            reply = [self.alloc([0, 0, self.call['caller'], self.call['address'],
                                 self.program['entries'][self.call['name']][0]])]
        elif tag == 'EmitEvent':
            inputs = []
            for j, part in enumerate(e[2:4]):
                a, b = self.read(p + 2 + 2*j), self.read(p + 3 + 2*j)
                require(b - a == len(part) and all(self.read(a+i) == number(x) for i, x in enumerate(part)),
                        'event mismatch')
                inputs.extend([a, b])
            reply = []
        else:
            require(tag in ('StorageRead', 'StorageWrite'), 'unsupported syscall')
            inputs = list(map(number, e[2:4 if tag == 'StorageRead' else 5]))
            reply = [number(e[6])] if tag == 'StorageRead' else []
        args = header + inputs
        require([self.read(p+i) for i in range(len(args))] == args,
                f'{tag} request at {self.pc-1} expected {args}, got {[self.read(p+i) for i in range(len(args))]}')
        # A span takes two ABI cells but one position in the effect log.
        gas_index = 4 if tag == 'EmitEvent' else len(args)
        ret = [number(e[gas_index]), 0] + reply
        self.write(p + len(args), *ret)
        self.cursor += len(args) + len(ret)

    def hint(self, hint):
        ((tag, h),) = hint.items()
        def val(k):
            return self.value(h[k])
        def put(k, x):
            self.write(self.address(h[k]), x)
        if tag == 'SystemCall':
            self.syscall(val('system'))
        elif tag == 'AllocSegment':
            put('dst', self.alloc([]))
            self.top += 63
        elif tag in ('TestLessThan', 'TestLessThanOrEqual'):
            x, y = val('lhs'), val('rhs')
            put('dst', int(x < y if tag == 'TestLessThan' else x <= y))
        elif tag == 'LinearSplit':
            x = min(val('max_x'), val('value') // val('scalar'))
            put('x', x)
            put('y', val('value') - x * val('scalar'))
        elif tag == 'DivMod':
            x, y = divmod(val('lhs'), val('rhs'))
            put('quotient', x)
            put('remainder', y)
        else:
            raise ValueError(f'unsupported hint {tag}')

    def run(self):
        steps = 0
        while self.pc:
            require(steps < 2000 and self.ap < self.stack + 2048, 'execution bound')
            self.step()
            steps += 1
        require(self.fp == 0 and len(self.effects) == len(self.row['effects']), 'incomplete return')
        result = [self.read(i) for i in range(self.ap - 5 - len(self.bases), self.ap)]
        a, b = result[-2:]
        require(result[:-2] == [*self.ends.values(), number(self.row['gas_counter']), self.cursor,
                                int(self.row['status'] == 'panic')], f'unexpected result {result}')
        require(b - a == len(self.row['values']) and all(self.read(a+i) == number(x)
                for i, x in enumerate(self.row['values'])), 'wrong payload')
        return dict(steps=steps, tail=[self.mem.get(i, 0) for i in range(self.stack, self.top)])


def images():
    from check_token_storage import ROOT, binding
    path = ROOT / 'conformance/host/erc20-images.json'
    require(binding.sha256_file(path) == '24abf65e2c5e294feca5af86dcb9faa6539cc9690ecdfe57fa06ed2a6e36c51c',
            'unreviewed class images')
    data = binding.decode(path.read_bytes())
    for program in data['images']:
        program['words'] = [data['words'][i] for i in program['words']]
        program['hints'] = [[pc, data['hints'][i]] for pc, i in program['hints']]
    return data['images'], data['answers']


def check_binding(programs, entries, compiled, bundle, pin):
    """Reconstruct every fixture word and entry from the independently checked artifacts."""
    from check_token_storage import binding
    manifest = binding.decode((bundle / 'manifest.json').read_bytes())
    require(binding.sha256_file(bundle / 'manifest.json') == pin['manifest'], 'bundle drift')
    stock = binding.decode(compiled.read_bytes())
    require(binding.sha256_file(compiled) == pin['compiled'], 'compiled class drift')
    for program, label in zip(programs, ['base', 'output'], strict=True):
        def product(suffix):
            name = label + suffix
            require(binding.sha256_file(bundle / name) == manifest['sha256'][name], 'image digest')
            return binding.decode((bundle / name).read_bytes())
        ir = product('.ir.json')
        casm = product('.casm.json')
        pcs = {x['entry_statement']: x['entry'] for x in ir['functions']}
        expected = {x['name']: [int(x['selector'], 16), pcs[x['statement']], x['builtins']] for x in entries}
        require(program['entries'] == expected, 'dispatch table')
        require(program['words'] == [int(x) % P for x in casm['bytecode']], 'bytecode words')
        require(program['hints'] == [[i['pc'], i['hints']] for i in ir['instructions'] if i['hints']], 'hint PCs')
    base = programs[0]
    require(base['words'] == [int(x, 16) for x in stock['bytecode']] and base['hints'] == stock['hints']
            and all(base['entries'][x['name']][1] == x['offset'] for x in entries), 'stock image')


def build_batch(checked, result):
    from check_token_storage import scenario
    programs, table = images()
    def hashes(name, xs):
        out = table[','.join(map(str, xs))]
        require(len(out) == (1 if name == 'pedersen' else 3), 'unexpected builtin instance')
        return out

    pairs = []
    for call, c, row in zip(scenario()['calls'], checked['calls'], result['calls'], strict=True):
        sizes = row['builtins']
        request = dict(c=c, gas=number(row['gas_counter']), before=[number(e[1]) for e in row['effects']],
                       ped=sizes.get('pedersen_builtin', 0), rc=sizes['range_check_builtin'],
                       pose=sizes.get('poseidon_builtin', 0))
        ref, opt = [Image(p, call, row, hashes).run() for p in programs]
        pairs.append(dict(request=request, ref=ref, opt=opt))
    def program(p):
        return dict(words=p['words'], entries=[dict(name=name, selector=s, offset=o, builtins=b)
                    for name, (s, o, b) in p['entries'].items()])
    return dict(keys=checked['keys'], answers=[list(map(int, k.split(','))) + v for k, v in table.items()],
                base=program(programs[0]), opt=program(programs[1]), pairs=pairs,
                families=families(programs, hashes, checked, result))


def families(programs, hashes, checked, result):
    """Propose layouts with distinct limb markers. Lean replaces the markers
    with independent variables and checks the whole execution again."""
    import copy
    from check_token_storage import scenario
    lo, hi = 314159265358979, 271828182845904
    rows = []
    for inp, c, original in zip(scenario()['calls'], checked['calls'], result['calls'], strict=True):
        name = inp['name']
        if name == 'balance_of':
            mode = 'read'
        elif name == 'transfer' and inp['calldata'] == [22, 125, 0]:
            mode = 'sweep'
        elif name == 'transfer' and inp['calldata'] == [11, 835, 0]:
            mode = 'self'
        elif name == 'transfer' and inp['calldata'] == [22, 0, 1]:
            mode = 'short'
        else:
            continue
        row, call, spec = copy.deepcopy((original, inp, c))
        limbs = [lo, 0 if mode == 'short' else hi]
        first = 0 if mode == 'read' else 1
        for j, limb in enumerate(limbs):
            row['effects'][first+j][6] = spec['effects'][first+j][2] = limb
            if mode == 'read':
                row['values'][j] = spec['output'][j] = limb
            elif mode != 'short':
                call['calldata'][1+j] = spec['args'][1+j] = limb
                row['effects'][3+j][4] = spec['effects'][3+j][2] = 0
                row['effects'][7+j][4] = spec['effects'][7+j][2] = limb
                row['effects'][9][3][j] = spec['effects'][9][4+j] = limb
        sizes = row['builtins']
        req = dict(c=spec, gas=number(row['gas_counter']), before=[number(e[1]) for e in row['effects']],
                   ped=sizes['pedersen_builtin'], rc=sizes['range_check_builtin'], pose=0)
        ref, opt = [Image(p, call, row, hashes).run() for p in programs]
        rows.append(["base", dict(request=req, ref=ref, opt=opt)])
        if mode in ('sweep', 'self'):
            for high in [0, 141421356237309]:
                remainder = [161803398874989, high]
                recipient = remainder if mode == 'self' else [173205080756887, 223606797749978]
                partial, proposal = copy.deepcopy((req, row))
                for j, amount in enumerate(limbs):
                    for index, col, value in [(1, 6, remainder[j]+amount), (3, 4, remainder[j]),
                                              (5, 6, recipient[j]), (7, 4, recipient[j]+amount)]:
                        proposal['effects'][index+j][col] = partial['c']['effects'][index+j][2] = value
                if high:
                    partial['rc'] -= 1
                    proposal['builtins']['range_check_builtin'] -= 1
                    partial['gas'] += 250
                    proposal['gas_counter'] = partial['gas']
                    for i, e in enumerate(proposal['effects'][3:], start=3):
                        e[1] = partial['before'][i] = number(e[1])+250
                        k = 4 if e[0] != 'StorageWrite' else 5
                        e[k] = number(e[k])+250
                ref, opt = [Image(p, call, proposal, hashes).run() for p in programs]
                rows.append(["high" if high else "low", dict(request=partial, ref=ref, opt=opt)])
    return rows
