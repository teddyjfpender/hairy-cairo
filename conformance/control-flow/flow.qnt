// Small-step model for the two functions of flow.cairo under Cairo 2.22.
// Variables are local to one frame. -1 denotes an absent binding.
module flow {
  pure val P = 3618502788666131213697322783095070105623107215331596699973092056135872020481
  pure val blank = [-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
  type Binding = { id: int, value: int }
  type Machine = { pc: int, live: List[int], saved: List[int], resume: int,
                   dest: int, answer: int, legal: bool }
  var machine: Machine
  var arm: int
  var x: int
  var y: int

  pure def arg(i: int, val_: int): Binding = { id: i, value: val_ }
  pure def params(a: int, b: int): List[int] = blank.replaceAt(0,a).replaceAt(1,b)
  pure def valid(vs: List[int]): bool =
    vs.indices().forall(i => -1 <= vs[i] and vs[i] < P)

  action init = {
    nondet a = Set(0,1,17,P-1).oneOf()
    nondet b = Set(0,1,P-8,P-1).oneOf()
    all {
      x' = a, y' = b, arm' = 0,
      machine' = { pc: 15, live: params(a,b), saved: blank, resume: 0,
                   dest: 0, answer: -1, legal: true }
    }
  }

  // Consume before assigning. A store may rebind its own argument.
  pure def transfer(m: Machine, t: int, ins: List[int], outs: List[Binding]): Machine = {
    val left = ins.foldl(m.live,(vs,i) => vs.replaceAt(i,-1))
    val vs = outs.foldl(left,(acc,b) => acc.replaceAt(b.id,b.value))
    val canRead = ins.indices().forall(i => m.live[ins[i]] >= 0 and
        ins.indices().forall(j => i == j or ins[i] != ins[j]))
    val canBind = outs.indices().forall(i => left[outs[i].id] == -1 and
        outs.indices().forall(j => i == j or outs[i].id != outs[j].id))
    { ...m, pc: t, live: vs, legal: m.legal and canRead and canBind }
  }

  pure def enter(m: Machine, a: int, b: int, d: int): Machine = {
    val caller = transfer(m,0,[a,b],[])
    { ...caller, live: params(m.live[a],m.live[b]), saved: caller.live,
      resume: m.pc+1, dest: d, legal: caller.legal and m.resume == 0 }
  }

  pure def leave(m: Machine, i: int): Machine = {
    val consumed = transfer(m,26,[i],[])
    val legal = consumed.legal and consumed.live == blank
    val caller = { pc: m.resume, live: m.saved, resume: 0, dest: 0,
                   saved: blank, legal: legal, answer: -1 }
    if (m.resume == 0) { ...consumed, legal: legal, answer: m.live[i] }
    else transfer(caller,m.resume,[],[arg(m.dest,m.live[i])])
  }

  pure def advance(m: Machine): Machine = {
    val pc = m.pc
    val v = m.live
    if (pc == 0) {
      if (v[0] == 0) transfer(m,1,[0],[])
      else transfer(m,6,[0],[arg(2,v[0])])
    }
    else if (pc == 1 or pc == 6) transfer(m,pc+1,[],[])
    else if (pc == 2) transfer(m,3,[],[arg(3,1)])
    else if (pc == 3) transfer(m,4,[1,3],[arg(4,(v[1]+v[3])%P)])
    else if (pc == 4) transfer(m,5,[4],[arg(5,v[4])])
    else if (pc == 5) transfer(m,11,[],[])
    else if (pc == 7) transfer(m,8,[2],[])
    else if (pc == 8) transfer(m,9,[],[arg(6,2)])
    else if (pc == 9) transfer(m,10,[1,6],[arg(7,(v[1]*v[6])%P)])
    else if (pc == 10) transfer(m,11,[7],[arg(5,v[7])])
    else if (pc == 11) transfer(m,12,[],[arg(8,7)])
    else if (pc == 12) transfer(m,13,[5,8],[arg(9,(v[5]+v[8])%P)])
    else if (pc == 13) transfer(m,14,[9],[arg(9,v[9])])
    else if (pc == 14) leave(m,9)
    else if (pc == 15) transfer(m,16,[0],[arg(0,v[0])])
    else if (pc == 16) transfer(m,17,[1],[arg(1,v[1]),arg(2,v[1])])
    else if (pc == 17) transfer(m,18,[2],[arg(2,v[2])])
    else if (pc == 18) enter(m,0,2,3)
    else if (pc == 19) transfer(m,20,[1],[arg(1,v[1])])
    else if (pc == 20) transfer(m,21,[3],[arg(3,v[3]),arg(4,v[3])])
    else if (pc == 21) transfer(m,22,[4],[arg(4,v[4])])
    else if (pc == 22) enter(m,1,4,5)
    else if (pc == 23) transfer(m,24,[3,5],[arg(6,(v[3]+v[5])%P)])
    else if (pc == 24) transfer(m,25,[6],[arg(6,v[6])])
    else if (pc == 25) leave(m,6)
    else m
  }

  action step = {
    val n = advance(machine)
    all { x' = x, y' = y, machine' = n,
          arm' = if (n.pc == 0 and n.live[0] != 0) 1 else 0 }
  }

  pure def choose(a: int,b: int): int =
    if (a == 0) (b+8)%P else (b*2+7)%P

  invariant safe = all {
    machine.legal, valid(machine.live), valid(machine.saved),
    (machine.pc < 15) == (machine.resume != 0),
    machine.resume == 0 implies (machine.dest == 0 and machine.saved == blank),
    machine.resume == 19 implies machine.dest == 3,
    machine.resume == 23 implies machine.dest == 5,
    machine.pc == 11 implies (machine.live[5] >= 0 and machine.live.replaceAt(5,-1) == blank),
    machine.pc == 26 implies (machine.live == blank and
      machine.answer == (choose(x,y) + choose(y,choose(x,y)))%P)
  }
}
