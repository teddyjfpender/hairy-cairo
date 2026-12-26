import HairyCairoChecker.SierraCasm.AutomaticSafe
import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.Sha256
import HairyCairoChecker.Math.Redeposit

/-! A concrete client of the prefix condition. Check the metered Sizes
storage helper in the generated program, including every permitted
continuation of the two reads. No new execution rule enters the checker. -/

open HairyCairoChecker
open HairyCairoSpec HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.TypedFlow.Safe

namespace Sizes

private abbrev Claimed := OnPrefixes StorageReply

/-- Either a proof of the prefix condition and the value of any return, or a
reachable gas violation. Rejection by this test driver is a separate error. -/
private inductive Visit (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value) where
  | good (values : List Value) (gas : Claimed P H i V)
      (only : ∀ vs, Returns P H i V vs → vs = values)
  | bad (violation : ¬ Claimed P H i V)

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

private def done {args : List Nat} {vs : List Value}
    (code : P i = some (.ret args)) (get : V.get args = some vs) : Visit P H i V :=
  .good vs (by
    intro j W sem xs brs vals path next
    cases path <;> simp [code] at *) (by
    intro ys run
    cases run with
    | ret src bound =>
      cases Option.some.inj (src.symm.trans code)
      exact Option.some.inj (bound.symm.trans get)
    | invoke src | call src => simp [code] at src)

private structure Answer (sem : ExecSem) (H : RunContext) (vs : List Value) where
  ys : List Value
  pre : (sem H).pre vs
  rel : (sem H).rel 0 vs ys
  only : ∀ b zs, (sem H).rel b vs zs → b = 0 ∧ zs = ys
  gas : StorageReply sem vs H

private def advance {args xs : List Nat} {vs : List Value} {sem : ExecSem}
    {brs : List (Nat × List Nat)} {t : Nat}
    (code : P i = some (.invoke sem args brs)) (get : V.get args = some vs)
    (a : Answer sem H vs) (br : brs[0]? = some (t,xs)) (size : a.ys.length = xs.length) :
    Visit P H t ((V.drop args).setAll xs a.ys) → Visit P H i V
  | .bad h => .bad fun good => h (good.after (.step code get a.pre a.rel br size))
  | .good values gas only =>
    .good values (by
      intro j W op ins arms vals path next read
      cases path with
      | here =>
        cases Option.some.inj (next.symm.trans code)
        cases Option.some.inj (read.symm.trans get)
        exact a.gas
      | invoke src used _ relation branch _ tail =>
        cases Option.some.inj (src.symm.trans code)
        cases Option.some.inj (used.symm.trans get)
        obtain ⟨rfl,rfl⟩ := a.only _ _ relation
        cases Option.some.inj (branch.symm.trans br)
        exact gas tail next read
      | callIn src | callRet src => simp [code] at src)
      (by
        intro ys run
        cases run with
        | invoke src used _ relation branch _ tail =>
          cases Option.some.inj (src.symm.trans code)
          cases Option.some.inj (used.symm.trans get)
          obtain ⟨rfl,rfl⟩ := a.only _ _ relation
          cases Option.some.inj (branch.symm.trans br)
          exact only ys tail
        | ret src | call src => simp [code] at src)

/-- A non-storage instruction here takes strictly fewer than four inputs. -/
private def ordinary {vs : List Value} {sem : ExecSem} (ys : List Value)
    (pre : (sem H).pre vs) (rel : (sem H).rel 0 vs ys)
    (det : (sem H).Deterministic) (short : vs.length < 4) : Answer sem H vs :=
  ⟨ys,pre,rel,fun _ _ r => det _ _ _ _ _ pre r rel, by
    intro op member _ g ptr args eq a r _ input
    have n := congrArg List.length input.1
    simp only [eq,List.length_cons] at short
    simp [storageOps] at member
    rcases member with rfl | rfl <;> simp at n <;> omega⟩

private def readOp : SystemCall := ⟨"StorageRead",[1,1],[1]⟩

/-- The fixture places System high enough that a field pointer reached
by wrapping a short offset cannot be mistaken for the witness address. -/
private theorem position {ptr : Felt} (hi : 2^15 ≤ ptr.val) {a : Nat}
    (h : readOp.Address ptr a) : a = ptr.val := by
  obtain ⟨base,k,rfl,rfl,size⟩ := h
  have small : k < PRIME := Nat.lt_of_le_of_lt (show k ≤ 2^15 by omega) (by decide)
  have bound := base.isLt
  rw [Felt.val_add,Felt.ofInt_natCast,Felt.val_ofNat',Nat.mod_eq_of_lt small] at hi ⊢
  simp only [PRIME_eq] at *
  omega

private def frame {g ptr d k : Felt} {r : SystemCall.Reply}
    (hi : 2^15 ≤ ptr.val)
    (input : readOp.InputAt H.heap ptr.val g [[d],[k]])
    (output : readOp.OutputAt H.heap ptr.val r) (flag : r.flag = 0) :
    Except (PLift (¬ StorageReply (syscallFrame readOp).atRun [[g],[ptr],[d],[k]] H))
      (Answer (syscallFrame readOp).atRun H [[g],[ptr],[d],[k]]) :=
  have addr : readOp.Address ptr ptr.val :=
    ⟨ptr,0,by apply Fin.ext; simp [Felt.val_add,Felt.val_ofInt,Nat.mod_eq_of_lt ptr.isLt],rfl,by decide⟩
  if paid : r.gas.val ≤ g.val then
    .ok ⟨readOp.results ptr r,⟨g,ptr,_,rfl,rfl⟩,
      ⟨g,ptr,_,_,r,rfl,addr,input,output,by simp [SystemCall.Reply.branch,flag],rfl⟩,
      by
        rintro b zs ⟨x,y,us,a,s,e,pos,_,out,rfl,rfl⟩
        simp only [List.cons.injEq,and_true] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        rw [position hi pos] at out
        rw [output.unique out]
        simp [SystemCall.Reply.branch,(output.unique out).symm,flag],
      by
        intro op member _ x y us e a s pos req out
        simp only [List.cons.injEq,and_true] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        simp [storageOps] at member
        rcases member with rfl | rfl
        · rw [position hi pos] at out
          rw [← output.unique out]
          exact paid
        · have := req.1
          simp at this⟩
  else .error ⟨fun law => paid (law readOp (by decide) rfl g ptr _ rfl _ r addr input output)⟩

private abbrev Trial (sem : ExecSem) (H : RunContext) (vs : List Value) :=
  Except (PLift (¬ StorageReply sem vs H)) (Answer sem H vs)

private def read (H : RunContext) (g ptr d k : Felt) :
    Option (Trial (syscallFrame readOp).atRun H [[g],[ptr],[d],[k]]) := do
  let a := ptr.val
  let some ⟨gas,credit⟩ := (H.heap (a+4)).attach | none
  let some ⟨value,cell⟩ := (H.heap (a+6)).attach | none
  if h : 2^15 ≤ ptr.val ∧ H.heap a = some (Felt.ofInt readOp.selector) ∧
      H.heap (a+1) = some g ∧ H.heap (a+2) = some d ∧ H.heap (a+3) = some k ∧
      H.heap (a+5) = some 0 then
    return frame (r := ⟨gas,0,[[value]]⟩) h.1
      ⟨rfl,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,trivial⟩
      ⟨credit,h.2.2.2.2.2,rfl,⟨cell,trivial⟩,trivial⟩ rfl
  else none

/-- Only the operations and branches used by this example. Each accepted
step includes a proof of its result and uniqueness at its actual inputs. -/
private def result (H : RunContext) : (op : Impl) → (vs : List Value) → Option (Trial op.sem H vs)
  | .structDeconstruct [1], [[v]] =>
    some (.ok (ordinary [[v]] ⟨_,rfl,rfl⟩ ⟨rfl,_,rfl,rfl⟩ (structDeconstruct_det [1]) (by simp)))
  | .rename, [v] | .storeTemp, [v] =>
    some (.ok (ordinary [v] ⟨v,rfl⟩ ⟨rfl,v,rfl,rfl⟩ identity_det (by simp)))
  | .dup, [v] => some (.ok (ordinary [v,v] ⟨v,rfl⟩ ⟨rfl,v,rfl,rfl⟩ duplicate_det (by simp)))
  | .passthrough, [v] => some (.ok (ordinary [v] trivial ⟨rfl,rfl⟩ passthrough_det (by simp)))
  | .const k, [] =>
    some (.ok (ordinary [[Felt.ofInt k]] rfl ⟨rfl,rfl,rfl⟩ (felt252Const_det k) (by decide)))
  | .branchAlign _, [] =>
    some (.ok (ordinary [] rfl ⟨rfl,rfl,rfl⟩ nothing_det (by decide)))
  | .uint128sFromFelt, [[rc],[v]] =>
    if small : v.val < 2^128 then
      some (.ok (ordinary [[rc+1],[v]] ⟨rc,v,rfl⟩ ⟨rc,v,rfl,.inl ⟨rfl,rfl,small⟩⟩
        uint128sFromFelt_det (by simp)))
    else none
  | .feltBinOp .add, [[x],[y]] =>
    some (.ok (ordinary [[x+y]] ⟨x,y,rfl⟩ ⟨rfl,x,y,rfl,rfl⟩ (felt252BinOp_det (·+·)) (by simp)))
  | .redepositGas k, [[g]] =>
    some (.ok (ordinary [[g + Felt.ofNat' k]] ⟨_,rfl⟩ ⟨rfl,g,rfl,rfl⟩ (redepositGas_det k) (by simp)))
  | .structConstruct, xs =>
    if small : xs.length < 4 then
      some (.ok (ordinary [xs.flatten] trivial ⟨rfl,rfl⟩ structConstruct_det small))
    else none
  | .enumInit k n, [v] =>
    some (.ok (ordinary [Felt.ofInt k :: (List.replicate n 0 ++ v)] ⟨_,rfl⟩
      ⟨rfl,v,rfl,rfl⟩ (enumInit_det k n) (by simp)))
  | .syscallFrame op, [[g],[ptr],[d],[k]] =>
    if ok : op = readOp then ok.symm ▸ read H g ptr d k else none
  | _, _ => none

private def walk (p : V1.Sierra) (md : V1.Meta) (H : RunContext) :
    Nat → (i : Nat) → (V : Env Value) → Except String (Visit (V1.strictMeaning p md) H i V)
  | 0, _, _ => .error "OBL-AUTO-SAFE: unexpected path length"
  | fuel+1, i, V => do
    match h : p.stmts[i]? with
    | some (.ret args) =>
      let some ⟨_vs,bindings⟩ := (V.get args).attach | throw "OBL-AUTO-SAFE: missing return"
      return done (V1.strictRet h) bindings
    | _ =>
      let some ⟨(op,args,branches),src⟩ := (V1.sourceAt p md i).attach | throw "OBL-AUTO-SAFE: unknown operation"
      let some ⟨vs,bindings⟩ := (V.get args).attach | throw "OBL-AUTO-SAFE: missing arguments"
      if hd : V1.deferredAt p md i = none ∧ op ≠ .inverse then
        let code := V1.Automatic.ordinary src hd.1 hd.2
        let some outcome := result H op vs | throw s!"OBL-AUTO-SAFE: unsupported statement {i}"
        match outcome with
        | .error bad => return .bad fun gas => bad.down (gas .here code bindings)
        | .ok answer =>
          let some ⟨(t,xs),br⟩ := ((V1.branchTargets i branches)[0]?).attach | throw "OBL-AUTO-SAFE: branch"
          if size : answer.ys.length = xs.length then
            let tail ← walk p md H fuel t ((V.drop args).setAll xs answer.ys)
            return advance code bindings answer br size tail
          else throw "OBL-AUTO-SAFE: result count"
      else throw "OBL-AUTO-SAFE: deferred"

private theorem law (gas : Claimed P H i V) : StorageGas P H i V := by
  intro op member j W args brs g ptr xs path code inputs
  exact gas path code inputs op member rfl g ptr xs rfl

-- The generated getter uses the public key of the two-limb size.
private def slot : Felt :=
  393401968429991759897987735220533723522214220804432986051134242078806147980

private def params : List Value := [[30000],[50000],[40000],[slot]]

private def fits (p : V1.Sierra) (f : V1.SFunc) :
    Option (PLift (V1.AutomaticSafe.Admissible p f params)) := do
  let some ⟨[rc,.gas 0,sys,key],hi⟩ := (V1.AutomaticSafe.inputs p f).attach | none
  if h : rc.holds [30000] ∧ sys.holds [40000] ∧ key.holds [slot] then
    return ⟨_,hi,.cons (Shape.holds_valid h.1) (.cons ⟨_,rfl,by decide⟩
      (.cons (Shape.holds_valid h.2.1) (.cons (Shape.holds_valid h.2.2) .nil)))⟩
  else none

private def expected (paid : Felt) : List Value :=
  [[30002],[paid+2080],[40014],[0,4,1]]

-- The exact generated code, the AP stack up to the final RET, the two
-- range checks, and both read records. The stack tracks the gas refund.
private def image (c : V1.Casm) (paid : Felt) : Array Felt :=
  let sel := Felt.ofInt readOp.selector
  let body : Array Felt := #[0,sel,0,4,1,49000,0,slot+1,sel,0,1,1] ++
    Array.replicate 16 0 ++ #[paid] ++ (expected paid).flatten.toArray
  let ap := Felt.ofNat' (c.bytecode.size + 7 + body.size)
  let stack := #[0] ++ c.bytecode.map Felt.ofInt ++ params.flatten.toArray ++ #[ap,ap] ++ body
  stack ++ Array.replicate (30000 - stack.size) 0 ++ #[4,1] ++
    Array.replicate 9998 0 ++ #[sel,50000,0,slot,49000,0,4,sel,49000,0,slot+1,paid,0,1]

private def context (c : V1.Casm) (paid : Felt) : RunContext :=
  ⟨V1.Automatic.memoryAt (image c paid),1+c.bytecode.toList.length⟩

private def inputs (f : V1.SFunc) : Env Value :=
  Env.ofList (f.params.map (·.1)) params

-- A negative control for a policy that scans the whole heap instead of
-- reachable actions. An immediate and seven subsequent words resemble
-- an error response refunding more gas than the request supplied.
private def misleading (H : RunContext) (a : Nat) : Prop :=
  ∃ g args r, readOp.InputAt H.heap a g args ∧ readOp.OutputAt H.heap a r ∧ g.val < r.gas.val

private def literal (H : RunContext) (a : Nat) : Option (PLift (misleading H a)) := do
  let some ⟨g,c1⟩ := (H.heap (a+1)).attach | none
  let some ⟨d,c2⟩ := (H.heap (a+2)).attach | none
  let some ⟨k,c3⟩ := (H.heap (a+3)).attach | none
  let some ⟨paid,c4⟩ := (H.heap (a+4)).attach | none
  let some ⟨flag,c5⟩ := (H.heap (a+5)).attach | none
  let some ⟨b,c6⟩ := (H.heap (a+6)).attach | none
  let some ⟨e,c7⟩ := (H.heap (a+7)).attach | none
  if h : H.heap a = some (Felt.ofInt readOp.selector) ∧ g.val < paid.val ∧ flag ≠ 0 then
    return ⟨g,[[d],[k]],⟨paid,flag,[[b,e]]⟩,⟨rfl,h.1,c1,c2,c3,trivial⟩,
      ⟨c4,c5,by simp [SystemCall.widths,SystemCall.Reply.branch,h.2.2],⟨c6,c7,trivial⟩,trivial⟩,h.2.1⟩
  else none

private def machine (p : V1.Sierra) (c : V1.Casm) (t : V1.Cert) (md : V1.Meta)
    (f : V1.SFunc) (r : V1.Report) (paid : Felt) : Prop :=
  ∃ e s, V1.Automatic.Machine p c t md f params (image c paid) 32 r e s

/-- Exact Sierra and CASM evidence plus the two controls on the same loaded class. -/
private def checked (p : V1.Sierra) (c : V1.Casm) (t : V1.Cert) (md : V1.Meta)
    (f : V1.SFunc) (r : V1.Report) : Prop :=
  let P := V1.strictMeaning p md
  let H := context c 48000
  let V := inputs f
  p.funcs[3]? = some f ∧ f.entry = 203 ∧ 281 ≤ c.bytecode.size ∧
  V1.AutomaticSafe.Admissible p f params ∧
  misleading H 274 ∧ StorageGas P H f.entry V ∧ Returns P H f.entry V (expected 48000) ∧
  V1.AutomaticSafe.Declared p f (expected 48000) ∧
  (∃ e s, V1.Automatic.Machine p c t md f params (image c 48000) 32 r e s ∧
    (stackRef (expected 48000).flatten.length).eval H.heap s = some (expected 48000).flatten) ∧
  machine p c t md f r 49001 ∧
  ¬ StorageGas P (context c 49001) f.entry V

private def exercise (p : V1.Sierra) (c : V1.Casm) (t : V1.Cert) (md : V1.Meta)
    (r : V1.Report) (grant : V1.AutomaticSafe.checkUnder true p c t md = .ok r) :
    Except String {f // checked p c t md f r} := do
  let some ⟨f,member⟩ := (p.funcs[3]?).attach | throw "OBL-AUTO-SAFE: missing storage helper"
  if entry : f.entry = 203 ∧ 281 ≤ c.bytecode.size then
    let some ⟨ha⟩ := fits p f | throw "OBL-AUTO-SAFE: incorrect input types"
    let ⟨_,run⟩ ← V1.Automatic.machineRun p c t md f (image c 48000) 32 params r
    let ⟨_,badRun⟩ ← V1.Automatic.machineRun p c t md f (image c 49001) 32 params r
    let some ⟨trap⟩ := literal (context c 48000) 274 | throw "OBL-AUTO-SAFE: selector trap missing from code"
    let .good vs gas only ← walk p md (context c 48000) 32 f.entry (inputs f)
      | throw "OBL-AUTO-SAFE: refused honest storage frames"
    let .bad overpaid ← walk p md (context c 49001) 32 f.entry (inputs f)
      | throw "OBL-AUTO-SAFE: accepted a one-unit overpayment"
    if h : vs = expected 48000 then
      return ⟨f,by
        obtain ⟨out,ret,typed,stack,_⟩ := V1.AutomaticSafe.machineUnder grant ha (law gas) run.run
        have exactValue := (only _ ret).trans h
        subst out
        exact ⟨member,entry.1,entry.2,ha,trap,law gas,ret,typed,⟨_,_,run,stack⟩,
          ⟨_,_,badRun⟩,fun yes => overpaid yes.onPrefixes⟩⟩
    else throw s!"OBL-AUTO-SAFE: unexpected return {reprStr vs}"
  else throw "OBL-AUTO-SAFE: unexpected storage helper or missing code"

#print axioms exercise

end Sizes

open Lean (Json)

#print axioms HairyCairoSpec.Refine.TypedFlow.Safe.StorageGas.onPrefixes
#print axioms HairyCairoSpec.Refine.TypedFlow.Safe.storageCall
#print axioms V1.AutomaticSafe.soundUnder
#print axioms V1.AutomaticSafe.machineUnder
#print axioms V1.AutomaticSafe.nonvacuous

private def read (dir : System.FilePath) (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (dir / name)))

/-- Exercise both policies against an exact metered Sizes class. -/
def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "OBL-AUTO-SAFE: expected the Sizes certificate directory")
  let dir := System.FilePath.mk folder
  let p ← IO.ofExcept (V1.Sierra.parse (← read dir "sierra.json"))
  let c ← IO.ofExcept (V1.Casm.parse (← read dir "casm.json"))
  let t ← IO.ofExcept (V1.Cert.parse (← read dir "cert.json"))
  let table ← IO.ofExcept (Gas.Costs.parse (← read dir "costs.json") t.upstream)
  let digest := Sha256.hexDigest (← IO.FS.readBinFile (dir / "sierra.json"))
  let ⟨md, _⟩ ← IO.ofExcept (Math.Redeposit.price p table digest)
  let ⟨r,grant⟩ ← IO.ofExcept (V1.Automatic.attach (V1.AutomaticSafe.checkUnder true p c t md))
  let _ ← IO.ofExcept (Sizes.exercise p c t md r grant)
  IO.println "Sizes: both 32-step traces and RET checked. Honest stack [30002,50080,40014,0,4,1]."
  IO.println "StorageGas proved for 50000 to 49000 to 48000, disproved for 50000 to 49000 to 49001."
  match V1.AutomaticSafe.check p c t md with
  | .ok _ => throw (IO.userError "OBL-AUTO-SAFE: unconditional check accepted unrestricted reply gas")
  | .error why =>
    unless why.contains "statement 121: incorrect inputs for redeposit_gas" do
      throw (IO.userError s!"OBL-AUTO-SAFE: unexpected obligation {why}")
    IO.println why
