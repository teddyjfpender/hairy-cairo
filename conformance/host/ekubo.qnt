// Ekubo Core v1 challenge. One price-one pool per episode. An external lock
// fixture provides two saved balances. Prices, fees and deltas are obtained
// by integer arithmetic here, independently of the VM and the Lean evaluator.
module ekubo {
  pure val Q = 340282366920938463463374607431768211456
  pure val rate = Q / 100
  pure val L = 10000000
  pure val fund = 10000000
  // Q128.128 boundaries at -19900, -9950, 9950 and 19900. The Python oracle
  // derives all four from the tick base using integer square roots.
  pure val lo2 = 336913347720158848945395098951172491857
  pure val lo = 338593667113655301727428434399998770004
  pure val hi = 341979488938428412554101695816734290317
  pure val hi2 = 343685075171000415393788887805167131661
  pure val downLimit = 331922257163328430321508419504515906675
  pure val upLimit = 348853042356658160475738501995262032015
  pure def ceil(n: int, d: int): int = (n + d - 1) / d
  pure def gross(net: int): int = ceil(net * Q, Q - rate)

  type Book = { price: int, active: int, growth: int, fees: int,
                x: int, y: int, debtX: int, debtY: int, savedX: int, savedY: int }
  type Order = { up: bool, exactOut: bool, multi: bool, quantity: int }
  type Trade = { paid: int, received: int, cost: int, growth: int, price: int }

  var order: Order
  var book: Book
  var phase: str
  var amount: int
  var prior: Book

  pure val empty = { price: 0, active: 0, growth: 0, fees: 0,
                     x: 0, y: 0, debtX: 0, debtY: 0, savedX: fund, savedY: fund }

  action init = {
    nondet up = Bool.oneOf()
    nondet out = Bool.oneOf()
    nondet multi = Bool.oneOf()
    nondet n = 1000.to(4096).oneOf()
    all {
      order' = { up: up, exactOut: out, multi: multi,
                 quantity: if (multi) n * 1000 else n },
      phase' = "constructor", amount' = 0, book' = empty, prior' = empty
    }
  }

  // Signed pool receivables include input fees. The reserves x and y exclude fees.
  pure def post(p: Book, dx: int, dy: int, fx: int, fy: int): Book =
    { ...p, x: p.x + dx - fx, y: p.y + dy - fy, fees: p.fees + fx + fy,
      debtX: p.debtX + dx, debtY: p.debtY + dy }

  pure def partialFill(o: Order): Trade = {
    val amountNet = if (o.exactOut) o.quantity else (o.quantity * (Q-rate)) / Q
    val s = if (o.up and o.exactOut) ceil(L*Q, L-amountNet)
            else if (o.up) Q + amountNet*Q/L
            else if (o.exactOut) Q - ceil(amountNet*Q, L)
            else ceil(L*Q, L+amountNet)
    val input = if (not(o.exactOut)) amountNet
                else if (o.up) ceil(L*(s-Q), Q) else ceil(L*(Q-s), s)
    val paid = if (o.exactOut) gross(input) else o.quantity
    val output = if (o.exactOut) o.quantity
                 else if (o.up) L*(s-Q)/s else L*(Q-s)/Q
    { paid: paid, received: output, cost: paid-input, growth: (paid-input)*Q/L, price: s }
  }

  // Large input or output consumes both consecutive bands and reaches the
  // supplied price limit. Charges round per band, before adding the amounts.
  pure def crossBands(o: Order): Trade = {
    val n1 = if (o.up) ceil(L*(hi-Q), Q) else ceil(L*(Q-lo), lo)
    val n2 = if (o.up) ceil(L*(hi2-hi), Q) else ceil(L*Q*(lo-lo2), lo*lo2)
    val got = if (o.up) L*(hi-Q)/hi + L*Q*(hi2-hi)/(hi*hi2)
              else L*(Q-lo)/Q + L*(lo-lo2)/Q
    val f1 = gross(n1) - n1
    val f2 = gross(n2) - n2
    { paid: gross(n1) + gross(n2), received: got, cost: f1+f2,
      growth: f1*Q/L + f2*Q/L, price: if (o.up) upLimit else downLimit }
  }

  pure def trade(p: Book, o: Order): Book = {
    val t = if (o.multi) crossBands(o) else partialFill(o)
    val updated = if (o.up) post(p,-t.received,t.paid,0,t.cost)
               else post(p,t.paid,-t.received,t.cost,0)
    { ...updated, price: t.price, growth: t.growth, active: if (o.multi) 0 else L }
  }

  action commit(label: str, updated: Book, value: int): bool = all {
    order' = order, phase' = label, prior' = book, book' = updated, amount' = value
  }

  action withdraw = {
    nondet partial = Set(L / 4, L / 2, 3 * L / 4).oneOf()
    val s = book.price
    val dx = partial*Q*(hi-s)/(hi*s)
    val dy = partial*(s-lo)/Q
    commit("withdraw", { ...post(book,-dx,-dy,0,0), active: L-partial }, partial)
  }

  action collect = {
    val rebate = book.growth * L / Q
    val updated = if (order.up) post(book,0,-rebate,0,-rebate)
               else post(book,-rebate,0,-rebate,0)
    commit("collect", updated, rebate)
  }

  action payX = commit("payX", { ...book, debtX: 0, savedX: book.savedX-book.debtX }, book.debtX)
  action payY = commit("payY", { ...book, debtY: 0, savedY: book.savedY-book.debtY }, book.debtY)

  action step = any {
    all { phase == "constructor", commit("initialize", { ...book, price: Q }, 0) },
    all { phase == "initialize", commit("deposit", {
      ...post(book,ceil(L*(hi-Q),hi),ceil(L*(Q-lo),Q),0,0), active: L }, L) },
    all { phase == "deposit", order.multi,
          commit("left", post(book,0,ceil(L*(lo-lo2),Q),0,0), L) },
    all { phase == "left",
          commit("right", post(book,ceil(L*Q*(hi2-hi),hi*hi2),0,0,0), L) },
    all { (phase == "deposit" and not(order.multi)) or phase == "right",
          commit("exhaust", book, if (order.multi) 3550000 else 750000) },
    all { phase == "exhaust",
          commit("swap", trade(book,order), order.quantity) },
    all { phase == "swap", not(order.multi), commit("owedFees", book, L) },
    all { phase == "owedFees", collect },
    all { phase == "collect", withdraw },
    all { phase == "withdraw" or (phase == "swap" and order.multi),
          commit("failedPayment", book, fund + 1) },
    all { phase == "failedPayment", any { payX, payY } },
    all { phase == "payX", book.debtY > 0, payY },
    all { phase == "payY", book.debtX > 0, payX },
    all { phase == "payX" or phase == "payY" or phase == "settled",
          book.debtX == 0, book.debtY == 0, commit("settled", book, 0) },
  }

  invariant safe = all {
    book.savedX + book.x + (if (order.up) 0 else book.fees) == fund + book.debtX,
    book.savedY + book.y + (if (order.up) book.fees else 0) == fund + book.debtY,
    book.x >= 0, book.y >= 0, book.fees >= 0, book.savedX >= 0, book.savedY >= 0,
    book.debtX >= 0, book.debtY >= 0, book.active >= 0, book.active <= L,
    (phase == "failedPayment" or phase == "owedFees" or phase == "exhaust") implies book == prior,
    phase == "settled" implies (book.debtX == 0 and book.debtY == 0),
    phase == "swap" implies ((book.active == 0) == order.multi),
  }
}
