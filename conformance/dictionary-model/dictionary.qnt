// Two linear dictionaries. An entry owns its dictionary until finalization.
// The two open entries may be interleaved. Squashing consumes each dictionary.
module dictionary {
  type Book = { base: int, pending: int, n: int, data: List[int],
                groups: List[List[int]], done: bool }
  type Cell = { addr: int, value: int }
  type Action = { kind: str, slot: int, ptr: int, writes: List[Cell],
                  indices: List[int], keys: List[int] }

  var books: List[Book]
  var remaining: int
  var solo: bool
  var occupied: Set[int]
  var fresh: bool
  var event: Action

  pure def cell(a: int, v: int): Cell = { addr: a, value: v }
  pure def triple(a: int, x: int, y: int, z: int): List[Cell] =
    [cell(a,x),cell(a+1,y),cell(a+2,z)]
  pure def row(k: str, d: int, p: int, ws: List[Cell]): Action =
    { kind: k, slot: d, ptr: p, writes: ws, indices: [], keys: [] }

  action init = {
    nondet one = Bool.oneOf()
    all {
      books' = [], remaining' = 6, solo' = one,
      occupied' = Set(10,11,12), fresh' = true, event' = row("init",0,0,[])
    }
  }

  action emit(updated: List[Book], r: int, e: Action): bool = {
    val addrs = e.writes.foldl(Set(), (s,w) => s.union(Set(w.addr)))
    all {
      books' = updated, remaining' = r, solo' = solo, event' = e,
      occupied' = occupied.union(addrs),
      fresh' = (addrs.size() == e.writes.length() and addrs.intersect(occupied) == Set())
    }
  }

  // Header at 10, successive arena snapshots at 13,16,19,22.
  // The two info records start at 40. Slot ids need not follow address order.
  action allocate = {
    nondet first = Set(100,118).oneOf()
    val d = books.length()
    val base = if (d == 0) first else 218-books[0].base
    val empty = { base: base, pending: -1, n: 0, data: [0,0,0], groups: [[],[],[]], done: false }
    val ws = triple(13+3*d,40,d+1,0).append(cell(40+3*d,base))
    emit(books.append(empty),remaining,row("alloc",d,base,ws))
  }

  action acquire = {
    nondet d = Set(0,1).filter(i => books[i].pending == -1 and (i == 0 or not(solo))).oneOf()
    nondet k = 0.to(2).oneOf()
    val b = books[d]
    val a = b.base+3*b.n
    val ws = [cell(a,k),cell(a+1,b.data[k])]
    emit(books.replaceAt(d,{ ...b, pending: k }),remaining-1,row("get",d,a,ws))
  }

  action finish = {
    nondet d = Set(0,1).filter(i => books[i].pending != -1).oneOf()
    nondet v = 0.to(5).oneOf()
    val b = books[d]
    val k = b.pending
    val p = b.base+3*(b.n+1)
    val updated = { ...b, pending: -1, n: b.n+1, data: b.data.replaceAt(k,v),
                 groups: b.groups.replaceAt(k,b.groups[k].append(b.n)) }
    emit(books.replaceAt(d,updated),remaining,row("close",d,p,[cell(p-1,v)]))
  }

  // Range-check witnesses at 60, summaries in disjoint nine-cell segments.
  action squash = {
    nondet d = Set(0,1).filter(i => not(books[i].done)).oneOf()
    val b = books[d]
    val closed = books.select(x => x.done).length()
    val p = b.base+3*b.n
    val ws = triple(19+3*closed,40,2,closed+1)
      .concat([cell(60+2*closed,d),cell(61+2*closed,1-d),cell(41+3*d,p),cell(42+3*d,closed)])
    val ks = [0,1,2].select(k => b.groups[k].length() > 0)
    val order = b.groups.foldl([], (ids,g) => ids.concat(g))
    val out = ks.foldl([], (xs,k) => xs.concat(triple(200+9*d+xs.length(),k,0,b.data[k])))
    val e = row("squash",d,p,ws.concat(out))
    emit(books.replaceAt(d,{ ...b, done: true }),remaining,{ ...e, keys: ks, indices: order })
  }

  action step =
    if (books.length() < 2) allocate
    else if (remaining > 0) any { acquire, finish }
    else if (books.indices().exists(i => books[i].pending != -1)) finish
    else if (books.indices().forall(i => books[i].done)) emit(books,0,row("done",0,0,[]))
    else squash

  invariant safe = all {
    fresh, remaining >= 0, books.length() <= 2,
    books.length() == 2 implies (books[0].base+18 <= books[1].base or books[1].base+18 <= books[0].base),
    books.foldl(remaining,(r,b) => r+b.n+(if (b.pending == -1) 0 else 1)) == 6,
    books.indices().forall(i => not(books[i].done) or (remaining == 0 and books[i].pending == -1)),
  }
}
