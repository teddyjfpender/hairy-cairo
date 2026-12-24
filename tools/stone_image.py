"""Common untrusted CPU assignment generator. Lean checks every instruction."""

P = 2**251 + 17 * 2**192 + 1
RET = 0x208b7fff7fff7ffe


def require(ok, why):
    if not ok:
        raise ValueError(why)


class Stone:
    def write(self, p, *cells):
        for i, v in enumerate(cells, p):
            require(0 <= i < 20000 and 0 <= v < P and self.mem.setdefault(i, v) == v,
                    f'conflicting assignment at {i} on pc {self.pc - 1}')

    def read(self, p):
        v = self.get(p)
        require(v is not None, f'unassigned {p} on pc {self.pc - 1}')
        return v

    def step(self):
        for hint in self.hints.get(self.pc, []):
            self.hint(hint)
        w = self.read(self.pc)
        d, a, b = [(w >> k & 65535) - 32768 for k in (0, 16, 32)]
        flags = w >> 48
        d += self.fp if flags & 1 else self.ap
        a += self.fp if flags & 2 else self.ap
        src, res, jump, inc, op = flags >> 2 & 7, flags >> 5 & 3, flags >> 7 & 7, flags >> 10 & 3, flags >> 12
        end = self.pc + 1 + (src == 1)
        if op == 1:
            self.write(d, self.fp)
            self.write(a, end)
        b += {1: self.pc, 2: self.fp, 4: self.ap}[src] if src else self.read(a)
        x, y, z = map(self.get, (d, a, b))
        if op == 4 and x is not None:
            if res and y is None:
                y = (x - z if res == 1 else x * pow(z, -1, P)) % P
                self.write(a, y)
            if z is None:
                z = (x if not res else x - y if res == 1 else x * pow(y, -1, P)) % P
                self.write(b, z)
        v = z if not res else (y + z if res == 1 else y * z) % P
        if op == 4:
            require(v is not None, 'an assertion reads a cell that nothing wrote')
            self.write(d, v)
        if jump == 4:
            require(x is not None, 'missing condition')
        if jump == 1:
            self.pc = v
        elif jump == 2 or (jump == 4 and x):
            self.pc = (self.pc + v) % P
        else:
            self.pc = end
        if op == 1:
            self.fp = self.ap + 2
            self.ap += 2
        elif op == 2:
            self.fp = x
        elif inc:
            self.ap += v if inc == 1 else 1
