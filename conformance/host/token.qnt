// Logical tokens. A and B hold 1000 units. C may spend A's approval.
// The final action is a two-payment batch. Failure of its second leg
// rolls back both legs but keeps the charge for the first.
module token {
  type Tx = { mode: int, n: int, budget: int, gas: int, code: int,
              a: int, b: int, allowed: int, logs: int }
  var tx: Tx
  var before: Tx
  pure val start = { mode: 0, n: 0, budget: 0, gas: 0, code: 0,
                     a: 1000, b: 0, allowed: 0, logs: 0 }
  action init = all { tx' = start, before' = start }

  pure def nextTx(x: Tx, m: int, n: int, g: int): Tx = {
    val two = m == 4
    val price = if (two) 5 else 2
    // status 1 exhausted, 2 allowance, 3 balance
    val code = if (g < 2) 1
      else if (m == 2 and n > x.allowed) 2
      else if (m != 1 and n > x.a) 3
      else if (two and g < price) 1
      else if (two and n + 1 > x.b + n) 3
      else 0
    val spent = if (g < 2) 0 else if (two and n <= x.a and g >= price) price else 2
    val delta = if (code != 0 or m == 1 or m == 3) 0 else if (two) -1 else n
    val nextAllowance = if (code != 0) x.allowed else if (m == 1) n
      else if (m == 2) x.allowed - n else x.allowed
    val added = if (code != 0) 0 else if (m == 2 or two) 2 else 1
    { mode: m, n: n, budget: g, gas: g - spent, code: code,
      a: x.a - delta, b: x.b + delta, allowed: nextAllowance, logs: x.logs + added }
  }

  action step = {
    nondet m = 0.to(4).oneOf()
    nondet n = Set(0, 1, 40, 125, 999, 1000, 1001).oneOf()
    nondet g = Set(1, 2, 3, 4, 5, 6).oneOf()
    all { before' = tx, tx' = nextTx(tx, m, n, g) }
  }

  val safe = all {
    tx.a + tx.b == 1000, tx.a >= 0, tx.b >= 0, tx.allowed >= 0,
    tx.gas >= 0, tx.gas <= tx.budget,
    tx.code != 0 implies (tx.logs == before.logs and tx.a == before.a
                          and tx.b == before.b and tx.allowed == before.allowed),
  }
}
