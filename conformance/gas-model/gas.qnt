// Const-only gas paths in two pinned Sierra functions. The caller has
// already prepaid the entry wallet. Calls are charged at their entry cost.
module gas {
  pure val unit = 100
  pure val rangeCheck = 70
  pure val successCost = 3*unit + rangeCheck
  pure val failureCost = 4*unit + rangeCheck
  pure val panicCall = (2+7)*unit
  pure val stores = 5*unit
  pure val entry = failureCost + panicCall + stores
  pure val recursiveCall = 2*unit + entry
  pure val continuation = (2+1+6+5)*unit + recursiveCall
  pure val takeAmount = successCost + continuation - entry
  pure val rebate = continuation - 2*unit - stores

  type Accounts = {
    pc: int, caller: int, wallet: int, spent: int, exhausted: bool,
    fee: int, transfer: int, observed: int
  }
  var ledger: Accounts
  var route: int
  var total: int

  // Route 0 is gas_balance. The other routes select the data branches of
  // felt_div's loop body. Funds alone select the withdrawal branch.
  action init = {
    nondet choice = 0.to(3).oneOf()
    nondet delta = Set(-takeAmount,-1,0,1,1970).oneOf()
    val reserved = if (choice == 0) 3*unit else entry
    val free = if (choice != 0) takeAmount+delta
               else if (delta < 0) 0 else 1099511627776-reserved
    all {
      route' = choice,
      total' = reserved + free,
      ledger' = { pc: if (choice == 0) 0 else 36, wallet: reserved, caller: free,
                  spent: 0, fee: 0, transfer: 0, observed: -1, exhausted: false }
    }
  }

  pure def cost(pc: int, enough: bool): int =
    if (pc == 37) { if (enough) successCost else failureCost }
    else if (pc == 4) 2*unit
    else if (Set(53,67,94).contains(pc)) 3*unit
    else if (Set(63,90).contains(pc)) panicCall
    else if (pc == 75) 5*unit
    else if (pc == 84) recursiveCall
    else if (Set(3,43,44,51,52,58,65,66,74,79,80,81,82,83,92,93).contains(pc)) unit
    else 0

  pure def advance(a: Accounts, choice: int): Accounts = {
    val enough = a.caller >= takeAmount
    val i = a.pc
    val move = if (i == 37 and enough) takeAmount else if (i == 47) -rebate else 0
    val charge = cost(i,enough)
    val dest = if (i == 37 and not(enough)) 86
               else if (i == 44 and choice != 1) 55
               else if (i == 58 and choice == 3) 69
               else i+1
    { pc: dest, caller: a.caller - move, wallet: a.wallet + move - charge,
      spent: a.spent + charge, fee: charge, transfer: move,
      observed: if (i == 0) a.caller else if (i == 1) a.caller+a.wallet else -1,
      exhausted: a.exhausted or (i == 37 and not(enough)) }
  }

  action step = all {
    ledger' = if (Set(5,54,68,85,95).contains(ledger.pc)) ledger else advance(ledger,route),
    route' = route,
    total' = total
  }

  invariant safe = all {
    ledger.caller >= 0, ledger.wallet >= 0, ledger.spent >= 0,
    ledger.caller + ledger.wallet + ledger.spent == total,
    ledger.exhausted implies (ledger.pc >= 86 and ledger.transfer == 0),
    ledger.pc == 68 implies ledger.wallet == 1770,
    ledger.pc == 2 implies ledger.observed == total,
  }
}
