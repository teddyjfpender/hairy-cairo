// Host v1. A calls B, which calls back into A. Each transaction starts with
// the committed cells from the last transaction and a fresh gas budget.
module host {
  type Receipt = {
    mode: int, amount: int, a: int, b: int, budget: int, spent: int, held: int,
    trace: List[List[int]], published: List[List[int]]
  }
  var tx: Receipt
  var oldA: int
  var oldB: int

  action init = all {
    oldA' = 0, oldB' = 0,
    tx' = { mode: -1, amount: 0, a: 0, b: 0, budget: 0, spent: 0, held: 0,
            trace: [], published: [] }
  }

  // Trace tags are enter, read, write, event, message, info and leave.
  // The leave tag includes the result kind followed by its exact data.
  pure def exercise(a: int, b: int, m: int, n: int): Receipt = {
    val x = a + n
    val y = b + 1
    val first = [[0,9,11,101,1,m,n], [1,11,0,a], [2,11,0,x], [3,11,1,x]]
    val child = [[0,11,22,102,2,n], [5,11,22], [1,22,0,b], [2,22,0,y], [4,22,99,y]]
    val callback = [[0,22,11,101,3,x], [1,11,0,x], [2,11,0,x+2]]
    val completed = [[3,11,2,x+2], [6,11,1,x+2]]
    val failed = m == 1 or m == 2
    val last = if (failed) x else x+2
    val ab = first.concat(child).concat(callback)
    val back = ab.concat(completed).append(if (failed) [6,22,2,70,n] else [6,22,1,y])
    // The callback cannot pay for its event. The system call fails, the callback and B panic with
    // the reason, and A catches the panic. A cannot pay for its next read either.
    val broke = 0x53797363616c6c206f7574206f6620676173
    val done = back.concat([[1,11,0,last], [4,11,99,last]])
    val trace =
      if (m == 5) first.append([6,11,4])
      else if (m == 4) ab.concat([[6,11,2,broke], [6,22,2,broke], [6,11,2,broke]])
      else if (m == 6) back.append([6,11,4])
      else if (m == 2) back.append([6,11,2,70,n])
      else done.append(if (m == 3) [6,11,2,71] else [6,11,1,last])
    val published =
      if (m == 0) [[3,11,1,x], [4,22,99,y], [3,11,2,x+2], [4,11,99,last]]
      else if (m == 1) [[3,11,1,x], [4,11,99,last]]
      else []
    // Two calls cost 61000 each. A malformed class is rejected before entry.
    val spent = if (m == 5) 11000 else if (m == 4) 159000
                else if (m == 2 or m == 6) 160000 else 170000
    { mode: m, amount: n, a: if (m < 2) last else a, b: if (m == 0) y else b,
      budget: if (m == 4) 159037 else 172000, spent: spent,
      held: if (m == 2 or m >= 5) 37 else 0, trace: trace, published: published }
  }

  action step = {
    // success, caught panic, propagated panic, outer panic, unpaid system call,
    // wrong deployed class, excess gas redeposit
    nondet m = 0.to(6).oneOf()
    nondet n = 1.to(5).oneOf()
    all { oldA' = tx.a, oldB' = tx.b, tx' = exercise(tx.a, tx.b, m, n) }
  }

  invariant safe = all {
    tx.spent + tx.held <= tx.budget,
    tx.mode >= 2 implies (tx.a == oldA and tx.b == oldB and tx.published == []),
    tx.mode == 1 implies (tx.a == oldA + tx.amount and tx.b == oldB),
    tx.mode == 0 implies (tx.a == oldA + tx.amount + 2 and tx.b == oldB + 1),
  }
}
