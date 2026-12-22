"""Construct data assignments for the arithmetic outcome checker.

Only the pinned Stone subset is supported. No hint text is executable.
"""
import json
from math import gcd, isqrt
from pathlib import Path
import re

from stone_image import Stone, require, RET, P

RC = 4096
ALLOC = 5120
K = 2**128


class Oversized(ValueError):
    """The run does not fit in one trial. Nothing is wrong with its values."""


class Arithmetic(Stone):
    def __init__(self, casm, pc, args):
        self.mem = {}
        self.pc = pc + 1
        self.write(1, *(int(x) % P for x in casm['bytecode']))
        self.hints = {i['pc'] + 1: i['hints'] for i in casm['instructions'] if i['hints']}
        self.write(len(self.mem) + 1, *sum(args, []))
        self.ap = self.fp = self.frame = len(self.mem) + 3
        self.args = args
        self.allocated = False

    def get(self, p):
        return self.mem.get(p)

    def hint(self, hint):
        # Extract operands only. A mistaken proposal still has to pass VM replay.
        kind = hint.split(' {', 1)[0].removeprefix('Core(Core(')
        parts = re.findall(r'CellRef \{ register: (AP|FP), offset: (-?\d+) \}|BigIntAsHex \{ value: (-?\d+) \}', hint)
        operands = [int(v) % P if v else (self.ap if reg == 'AP' else self.fp) + int(off)
                    for reg, off, v in parts]
        outputs = operands.copy()

        if kind == 'AllocSegment':
            require(not self.allocated, 'second panic allocation')
            self.allocated = True
            values = [ALLOC]
        elif kind == 'LinearSplit':
            require([bool(n) for _, _, n in parts] == [False, True, True, False, False],
                    'unexpected split operands')
            require(0 < int(parts[1][2]) < P and 0 <= int(parts[2][2]) < K, 'bad split bounds')
            src, scalar, bound, *outputs = operands
            value = self.read(src)
            first = min(bound, value // scalar)
            values = [first, value - first * scalar]
        elif kind in ('TestLessThan', 'TestLessThanOrEqual', 'DivMod', 'WideMul128'):
            # Operand order is significant, including a negative field offset.
            count = 2 if kind in ('DivMod', 'WideMul128') else 1
            outputs = operands[-count:]
            data = [
                v if value else self.read(v) for v, (_, _, value) in zip(operands[:-count], parts[:-count], strict=True)]
            for i, arg in enumerate(('lhs', 'rhs')):
                if arg + ': BinOp' in hint:
                    require('op: Add' in hint, 'unexpected operation')
                    data[i:i+2] = [(data[i] + data[i+1]) % P]
            x, y = data
            if kind == 'DivMod':
                values = divmod(x, y)
            elif kind == 'WideMul128':
                values = divmod(x * y, K)
            else:
                values = [int(x < y if kind == 'TestLessThan' else x <= y)]
        elif kind == 'SquareRoot':
            values = [isqrt(self.read(outputs.pop(0)))]
        elif kind == 'Uint256SquareRoot':
            v = self.read(outputs.pop(0)) + K * self.read(outputs.pop(0))
            q = isqrt(v)
            r = v - q*q
            values = [q % 2**64, q >> 64, r % K, r // K, int(2*q - r >= K)]
        elif kind in ('Uint256DivMod', 'Uint512DivModByUint256'):
            limbs = 2 if kind == 'Uint256DivMod' else 4
            x = sum(self.read(outputs.pop(0)) * K**i for i in range(limbs))
            y = self.read(outputs.pop(0)) + K * self.read(outputs.pop(0))
            q, r = divmod(x, y)
            values = [q // K**i % K for i in range(limbs)] + [r % K, r // K]
        elif kind == 'U256InvModN':
            b, n = (self.read(outputs.pop(0)) + K * self.read(outputs.pop(0)) for _ in range(2))
            g = gcd(b, n)
            if n != 1 and g == 1:
                r = pow(b, -1, n)
                k = (r * b - 1) // n
                values = [0, r % K, r // K, k % K, k // K]
                outputs.pop(1)  # No divisor, so its high limb stays free.
            else:
                # The first cell doubles as a flag: a divisor needs a nonzero low limb.
                g = 2 if g % 2 == 0 else g
                values = [x // K**i % K for x in (g, b // g, n // g) for i in range(2)]
        else:
            raise ValueError(kind)
        for dst, x in zip(outputs, values, strict=True):
            self.write(dst, x)

    def build(self, index):
        steps = 0
        while not (self.fp == self.frame and self.read(self.pc) == RET):
            if steps >= 3000 or self.ap >= RC:
                raise Oversized(f'arithmetic bound {steps}, {self.pc}, {self.ap}, {index}')
            self.step()
            steps += 1
        if self.ap >= RC:
            raise Oversized('segment overlap')
        require(max(self.mem) <= ALLOC, 'segment overlap')
        self.write(self.frame - 2, self.ap, self.ap)
        return dict(index=index, args=self.args, steps=steps, cells=sorted(self.mem.items()))


def cases(name, count):
    k, m = K, K*K
    def pair(x):
        return [x % k, x // k]
    inputs = {
        'i128_math': [[x % P] for x in [0, 1, -1, -1234567890123, 987654321, 2**63, -(2**63),
                                         k//2-1, -(k//2)]],
        'i8_math': [[P-40, 23], [15, P-9], [0, 0], [P-127, 0], [63, 0], [64, 0],
                    [P-128, 0], [P-128, 1], [127, P-1]],
        'struct_option': [[[x % P, y % P]] for x, y in
                          [(0, 0), (-17, 25), (3, -4), (-1, -2), (2**63-1, 2**63-1),
                           (-2**63, 0), (0, -2**63), (-2**63, -2**63)]],
        'match_enum': [[shape] for shape in
                       ([5,0,0], [5,0,65535], [5,0,65536], [3,0,0], [3,3,5],
                        [3,1,2**32-1], [3,65536,65536], [1,0,0])],
        'storage_roundtrip': [[x] for x in (0, 0x11223344, K, 2**251-1, 2**251, P-1)],
        'u32_math': [[1, 2], [2**32-1, 0], [1000, 1]],
        'u64_math': [[2**64-1, 2], [2**64-1, 1], [0, 2**64-1]],
        'u128_math': [[5, k-1], [0, 2**120], [k-1, 5], [0, 0]],
        'integer_sqrt': [[1, 0, pair(m-1)], [0, 0, pair(m-1)], [0, 0, pair(0)]],
        'div_rem': [[2**32-1, 2**64-1, k-1], [1, 2, 3]],
        'panic_path': [[10, 0], [10, 2], [2**32-1, 1]],
        'wide_mul': [[0, 0, 0, 0], [2**64-1, 2**64-1, k-1, k-1]],
        'small_checks': [[60000, 210, 7, 7], [0, 0, 1, 1], [65535, 1, 1, 1], [0, 1, 1, 2], [65535, 0, 1, 2]],
        'tuple_struct': [[[0, 0], [0, 0]], [[P-3, 7], [10, P-2]], [[2**63-1, 1], [0, 0]],
                         [[P-2**63, 0], [0, 0]], [[0, 0], [P-2**63, 0]]],
        'u256_math': [[pair(a), pair(b)] for a,b in [(0, 0), (m-1, 1), (m-1, m-1), (k-1, 1)]],
        'u256_muldiv': [[pair(a), pair(b), pair(d), u] for a,b,d,u in
                        [(0,0,1,0), (1,1,2,1), (m-1,m-1,1,0), (m-2,m-2,m-3,1)]],
    }[name]
    for args in inputs:
        yield 0, [[RC]] + [v if isinstance(v, list) else [v] for v in args]
    yield 1, [] if name == 'panic_path' else [[RC]]
    for i in range(2, count-1):
        if i == 2 and name in ('u256_math', 'u256_muldiv'):
            yield i, [[RC], pair(m-1), pair(m-1)]
        elif i == 2 and name == 'i128_math':
            for x, y in [(0, -(k//2)), (-(k//2), 1), (-(k//2), -1), (k//2-1, 2)]:
                yield i, [[RC], [x % P], [y % P]]
        else:
            yield i, []
    for x in [0, 1, P-1]:
        yield count-1, [[x]]


def propose(name, base: Path, scratch: Path):
    code = json.loads((base / 'program.casm.json').read_bytes())
    cert = json.loads((scratch / 'cert.json').read_bytes())
    funcs = cert['functions']
    rows = [Arithmetic(code, funcs[i]['entry_pc'], args).build(i) for i, args in cases(name, len(funcs))]
    words = [int.from_bytes(x.encode(), "big") if x else None for x in ERRORS[name]] + [0, 1, P-1]
    for row, word in zip(rows, words, strict=True):
        row["word"] = word
    (scratch / 'outcome-runs.json').write_text(json.dumps(rows, separators=(',', ':')))
    return rows


# Expected error cells by test vector, in cases() order. A payload helper
# receives the literal argument and must return that exact word.
ERRORS = {
    'i128_math': [None, None, None, None, None, 'i128_mul Overflow', 'i128_mul Overflow',
                  'i128_mul Overflow', 'i128_mul Overflow', None, None, None,
                  'i128_mul Overflow', 'i128_mul Overflow', 'i128_add Underflow', 'i128_add Overflow',
                  'i128_sub Underflow', 'i128_sub Overflow', 'i128_mul Overflow'],
    'i8_math': [None, None, None, None, None, 'i8_mul Overflow', 'i8_neg Underflow',
                'i8_sub Underflow', 'i8_sub Overflow', None, 'i8_mul Overflow', 'i8_neg Underflow',
                'i8_sub Underflow', 'i8_sub Overflow', 'i8_add Underflow', 'i8_add Overflow'],
    'struct_option': [None, None, None, None, None, 'i64_neg Underflow', 'i64_neg Underflow',
                      'i64_neg Underflow', None, 'i64_neg Underflow', 'u64_add Overflow'],
    'match_enum': [None, None, 'u32_mul Overflow', None, None, None, 'u32_mul Overflow',
                   None, None, 'u32_mul Overflow', 'u32_add Overflow'],
    'storage_roundtrip': [None, None, None, None, 'Option::unwrap failed.', 'Option::unwrap failed.',
                          None, 'Option::unwrap failed.'],
    'u32_math': ['u32_sub Overflow', None, None, None, 'u32_add Overflow', 'u32_mul Overflow', 'u32_sub Overflow'],
    'u64_math': ['u64_mul Overflow', None, None, None, 'u64_sub Overflow', 'u64_mul Overflow'],
    'u128_math': ['u128_add Overflow', 'u128_mul Overflow', None, None, None, 'u128_mul Overflow', 'u128_add Overflow'],
    'integer_sqrt': ['u128_add Overflow', None, None, None, 'u128_add Overflow'],
    'div_rem': [None, None, None, 'u128_add Overflow'],
    'panic_path': ['division by zero', None, None, 'division by zero', 'division by zero', 'Division by 0'],
    'wide_mul': [None, None, None, 'u256_add Overflow'],
    'small_checks': [None, 'u16_sub Overflow', 'u16_add Overflow', 'u16_sub Overflow', 'u16_add Overflow',
                     None, 'u16_sub Overflow', 'u16_add Overflow'],
    'tuple_struct': [None, None, 'i64_add Overflow', 'i64_sub Overflow', 'i64_sub Overflow', None,
                     'i64_sub Underflow', 'i64_sub Overflow', 'i64_add Underflow', 'i64_add Overflow'],
    'u256_math': [None, 'u256_add Overflow', 'u256_mul Overflow', None, None, None,
                  'u256_add Overflow', 'u256_mul Overflow'],
    'u256_muldiv': [None, None, None, 'u256_add Overflow', None, None, 'u256_add Overflow', 'Option::unwrap failed.'],
}
