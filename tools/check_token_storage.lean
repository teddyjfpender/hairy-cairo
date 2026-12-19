import HairyCairoChecker.TokenTrace

open HairyCairoSpec.Host.Token HairyCairoSpec.Host.Token.Cells
open HairyCairoSpec.Host.Token.ERC20 HairyCairoChecker.TokenTrace

private def check (ok : Bool) (reason : String) : Except String Unit := do
  unless ok do throw reason

-- Three holders and a spender outside the fixture, including an aliased
-- self-transfer, a cross-contract transfer and a rollback after approval.
private def probes : Except String Unit := do
  let f : Footprint.Resolve := fun _ k => match k with
    | .balance a => 2*a
    | .allowance .. => 50
  let p : List (Nat × Action) :=
    [(2,.approve 1 1 4 7), (3,.delegated 1 4 1 2 7), (1,.transfer 1 2 2 6),
     (1,.transfer 1 2 3 5), (1,.transfer 2 1 3 1)]
  let ks := Footprint.paths p
  let l := Footprint.layout f ks
  let s := write l (write l (put ERC20.empty 1 99 41) 1 (.balance 1) 10) 2 (.balance 1) 8
  let some r := Footprint.checked 52 f s p 8 | throw "valid batch refused"
  let v := view l r.world
  check (r.failure.isNone && r.gas == 0 && v.balance 1 1 == 3 && v.balance 1 2 == 2 &&
    v.balance 1 3 == 5 && v.balance 2 1 == 7 && v.balance 2 3 == 1 && v.allowance 1 1 4 == 0 &&
    r.world.mem 1 99 == 41) "multi-contract projection"
  let some failed := Footprint.checked 52 f s p 7 | throw "exhausted batch refused"
  check (failed.failure == some .exhausted && failed.world.events == s.events &&
    (List.range 100).all fun i => [1,2].all fun t => failed.world.mem t i == s.mem t i) "rollback"
  let overlap : Footprint.Resolve := fun t k => if k = .balance 2 then 3 else f t k
  check ((Footprint.checked 52 overlap s p 8).isNone &&
    (Footprint.checked 52 (fun _ _ => 2) s p 8).isNone &&
    (Footprint.checked 51 f s p 8).isNone) "overlap or upper bound"
  for i in [2,3,50,51] do
    check ((Footprint.checked 52 f (put s 1 i (2^128)) p 8).isNone) "noncanonical limb"
  check ((Footprint.checked 52 f s [] 0).isSome) "empty batch"

private def verify (j : Lean.Json) : Except String Unit := do
  probes
  let k ← j.getObjValAs? Keys "keys"
  let rows ← j.getObjValAs? (List Call) "calls"
  let slots ← j.getObjValAs? (List Nat) "slots"
  check (slots == [layout.base 12345 (.balance 11),layout.base 12345 (.balance 22),
    layout.base 12345 (.allowance 11 33)]) "layout mismatch"
  let mut s := ERC20.empty
  let mut j : Journal := ⟨s.mem,[]⟩
  let mut reads := 0
  let mut revertedWrites := 0
  for c in rows do
    let next ← call k s c
    let some tentative := j.run k c.t c.effects | throw "unexpected syscall"
    let some committed := j.commit k c | throw "inconsistent syscall"
    check (committed.agrees k next) "physical state mismatch"
    if !c.ok && tentative.events != j.events then
      check (committed.events == j.events && committed.agrees k s && !tentative.agrees k s)
        "tentative effects leaked"
      revertedWrites := revertedWrites + 1
    for i in [0:c.effects.length] do
      if let some [0,p,v] := c.effects[i]? then
        let bad := c.effects.set i [0,p,v+1]
        check ((j.run k c.t bad).isNone) "changed read accepted"
        reads := reads + 1
    j := committed
    if c.name == "constructor" then
      check ((call k next c).isOk == false) "duplicate constructor"
      for (key,label,n) in [(k.nameData,"name",5),(k.symbolData,"symbol",3)] do
        let value := next.mem c.t key
        let field := if label == "name" then k.name else k.symbol
        let get : Call := ⟨label,[],c.t,c.caller,true,[0,value,n],[[0,field,n],[0,key,value]]⟩
        let _ ← call k next get
        for dirty in [s,put next c.t field 0,put next c.t key (value+1)] do
          check (!(call k dirty get).isOk) "stale metadata"
      for label in ["transferOwnership","transfer_ownership"] do
        for actor in [11,22] do
          let denied : Call := ⟨label,[0],c.t,actor,false,[short "New owner is the zero address"],[]⟩
          let _ ← call k next denied
          let wrong := {denied with output := [short "Caller is not the owner"], effects := [[0,k.owner,11],[3]]}
          check (!(call k next wrong).isOk) "ownership check order"
      for label in ["balanceOf","balance_of"] do
        let bad : Call := ⟨label,[99],c.t,11,true,[0,0],[[0,slots[2]!,0],[0,slots[2]!+1,0]]⟩
        check (!(call k next bad).isOk) "unlisted key projected to zero"
    for i in [0:c.effects.length] do
      let error := s!"{c.name} effects"
      let changed := c.effects.modify i fun e => e.reverse.modify 0 (·+1) |>.reverse
      for bad in [changed, c.effects.eraseIdx i] do
        let .error e := call k s {c with effects := bad} | throw "altered syscall accepted"
        check (e == error) "wrong syscall rejection"
    let .error e := call k s {c with output := c.output ++ [0]} | throw "altered ABI accepted"
    check (e == s!"{c.name} return") "wrong ABI rejection"
    s := next
  check (reads == 110 && revertedWrites == 1 && j.events.length == 22) "journal coverage"
  check (s.mem 12345 k.owner == 0 && s.mem 12346 k.owner == 11) "owner isolation"
  for t in [12345,12346] do
    let x := view layout s
    check (x.balance t 11 + x.balance t 22 == s.mem t k.supply + s.mem t (k.supply+1)*2^128)
      "fixed supply"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected trace")
  IO.ofExcept (verify (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))))
  IO.println "ERC20 storage, 110 altered reads rejected, 22 events committed, one tentative event reverted"
