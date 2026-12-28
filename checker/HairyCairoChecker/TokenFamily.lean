import HairyCairoChecker.TokenMachine
import HairyCairoSpec.Refine.SymbolicStep

/-! # Symbolic families of token calls

Symbolic constructions for stateful calls. A witness is an untrusted
proposal for immutable cells. No instruction path is supplied. -/

namespace HairyCairoChecker.TokenTrace.Family

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine.Symbolic
open HairyCairoSpec.Host.Token.ERC20

/-- A transfer can sweep the full balance or leave a remainder. On failure only the low limb
is variable and the request is exactly 2^128. -/
inductive Scenario where
  /-- Read both limbs for the selected owner. -/
  | balance (owner : Nat)
  /-- Transfer both limbs, including the self-transfer case. -/
  | sweep (recipient : Nat)
  /-- Any amount, sender remainder and recipient balance with no limb carry or borrow. -/
  | send (recipient : Nat)
  /-- Transfer leaving a low-only remainder. -/
  | sendLow (recipient : Nat)
  /-- One high limb requested against a low-only balance. -/
  | insufficient
  deriving DecidableEq

/-- A consumer-selected contract interface. Both styles share the same
storage and machine obligations. Only the ABI, prices and keys vary. -/
inductive Interface where
  /-- OpenZeppelin returns a boolean and indexes both addresses. -/
  | preset
  /-- Component contracts return unit and include addresses in event data. -/
  | component (gasAtInfo gasAtPanic : Nat) (eventPrefix : List Nat)

private def Interface.gas : Interface → Nat
  | .preset => 1099511469006
  | .component gas _ _ => gas

-- The component uses the balances storage domain. These are external
-- Pedersen answers for the two owners in the independently reviewed table.
private def Interface.slot (token owner : Nat) : Interface → Nat
  | .preset => layout.base token (.balance owner)
  | .component .. =>
    if owner = 11 then 1118994648577487846009015800113346904264199550682836122339826182666443777326
    else 1632080829842339107731745306002228038552842356843646059685476685594605025747

-- The preset skips the low comparison precisely when the remainder
-- has a nonzero high limb. The component always uses the same path.
private def strictHigh : Interface → Scenario → Bool
  | .preset, .send _ => true
  | _, _ => false

private def count (iface : Interface) : Scenario → Nat
  | .balance _ => 9
  | .insufficient => match iface with | .preset => 12 | .component .. => 13
  | a => match iface with | .preset => if strictHigh iface a then 27 else 28 | .component .. => 26

private def lit (v : Nat) := Term.lit (Felt.ofNat' v)
private def lo := Term.atom 0
private def hi := Term.atom 1

-- The owner starts with the amount plus the intended remainder. For a
-- self-transfer the credit reads precisely that remainder after the debit.
private def credit (to : Nat) := if to == 11 then 2 else 4

private def sums : Scenario → List Term
  | .send to => [(.plus (.atom 2) lo),(.plus (.atom 3) hi),
      (.plus (.atom (credit to)) lo),(.plus (.atom (credit to+1)) hi)]
  | .sendLow to => [.plus (.atom 2) lo] ++
      (if to == 11 then [] else [.plus (.atom 4) lo,.plus (.atom 5) hi])
  | _ => []

/-- Six free limbs for a general transfer without carry or borrow. The
additional bounds are empty for reads, sweeps and the panic family. -/
def Admitted (iface : Interface) (a : Scenario) (e : Valuation) : Prop :=
  (∀ i, (e i).val < 2^128) ∧ (∀ x ∈ sums a, (x.eval e).val < 2^128) ∧
  (strictHigh iface a → e 3 ≠ 0)

/-- Both gas paths together cover every transfer whose source and
destination limb sums fit naturally. The component needs just one path.
The first two variables are the amount, the next two the remainder and
the last two the recipient's prior balance for a distinct recipient. -/
theorem transfer_domain (iface : Interface) (to : Nat) (e : Valuation)
    (bound : ∀ i, (e i).val < 2^128)
    (debitLo : (e 2).val + (e 0).val < 2^128)
    (debitHi : (e 3).val + (e 1).val < 2^128)
    (creditLo : to ≠ 11 → (e 4).val + (e 0).val < 2^128)
    (creditHi : to ≠ 11 → (e 5).val + (e 1).val < 2^128) :
    Admitted iface (.send to) e ∨
      (e 3 = 0 ∧ Admitted iface (.sendLow to) e) := by
  have add (i j : Nat) : (e i + e j).val = (e i).val + (e j).val :=
    Felt.val_add_of_lt (by have := bound i; have := bound j; have := two_pow_251_lt_PRIME; omega)
  by_cases high : strictHigh iface (.send to) ∧ e 3 = 0
  · right
    refine ⟨high.2,bound,?_,by simp [strictHigh]⟩
    by_cases same : to = 11
    · simp [sums,same,Term.eval,lo,add,debitLo]
    · simp [sums,same,Term.eval,lo,hi,add,debitLo,creditLo same,creditHi same]
  · left
    refine ⟨bound,?_,fun h eq => high ⟨h,eq⟩⟩
    by_cases same : to = 11
    · simp [sums,credit,same,Term.eval,lo,hi,add,debitLo,debitHi]
    · simp [sums,credit,same,Term.eval,lo,hi,add,debitLo,debitHi,creditLo same,creditHi same]

-- These markers only select a substitution in proposed data. The interface
-- and code below are checked independently, without any such substitution.
private def liftCell (v : Nat) : Term :=
  if v = 314159265358979 then lo else if v = 271828182845904 then hi
  else if v = 161803398874989 then .atom 2 else if v = 141421356237309 then .atom 3
  else if v = 173205080756887 then .atom 4 else if v = 223606797749978 then .atom 5
  else if v = 314159265358979+161803398874989 then .plus (.atom 2) lo
  else if v = 271828182845904+141421356237309 then .plus (.atom 3) hi
  else if v = 314159265358979+173205080756887 then .plus (.atom 4) lo
  else if v = 271828182845904+223606797749978 then .plus (.atom 5) hi
  else lit v

private def identities (x : Term) : List Fact :=
  [.same (.plus x (.lit 0)) x, .same (.plus (.lit 0) x) x]

private def swap (i : Nat) (x : Term) : Fact :=
  .same (.plus x (.atom i)) (.plus (.atom i) x)

private def symbolic (iface : Interface) (a : Scenario) (p : Program) (w : Witness) : Image :=
  ⟨(image p w).map liftCell, identities lo ++ identities hi ++
    [swap 2 lo,swap 3 hi,swap 4 lo,swap 5 hi] ++
    (if strictHigh iface a then [.nonzero (.atom 3)] else [])⟩

private theorem valid (iface : Interface) (a : Scenario) (p : Program) (w : Witness)
    (e : Valuation) (h : Admitted iface a e) : Valid (symbolic iface a p w).facts e := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  case inr =>
    split at hf
    · simp at hf
      subst f
      exact h.2.2 (by assumption)
    · contradiction
  simp [identities] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [swap,Fact.Holds,Term.eval]
  all_goals apply Fin.ext; simp [Felt.val_add,Nat.add_comm]

private def walk (p : Program) (m : Image) :
    (n : Nat) → (s : Registers) →
    Except String {t // ∀ e, Valid m.facts e → RunIn (m.memory e) (inside p) n s t}
  | 0,s => pure ⟨s,fun _ _ => .done s⟩
  | n+1,s => do
    if live : inside p s.pc then
      let some ⟨u,step⟩ := m.hop s | throw s!"symbolic CPU at PC {s.pc-1}"
      let ⟨t,rest⟩ ← walk p m n u
      return ⟨t,fun e h => .step live (step e h) (rest e h)⟩
    else throw "outside class"

private abbrev Block := Nat × List Term

private def storage (op : Bool) (g k : Nat) (v : Term) : List Term :=
  if op then [lit (short "StorageWrite"),lit g,lit 0,lit k,v,lit (g-5000),lit 0]
  else [lit (short "StorageRead"),lit g,lit 0,lit k,lit (g-5000),lit 0,v]

private def two (op : Bool) (g k : Nat) (x y : Term) :=
  storage op g k x ++ storage op (g-5000) (k+1) y

/-- Complete entry and exit frames, caller info, calldata, emitted data,
ordered system segment and returned span for a single allocation policy. -/
def ports (iface : Interface) (p : Program) (topic : Nat) (token : Nat) (a : Scenario)
    (entry : Entry) (t : Registers) : List Block :=
  let stack := p.words.size + 11
  let ped := stack+2048
  let rc := ped + (match a with | .sweep _ | .send _ | .sendLow _ => 12 | _ => 3)
  let sys := rc + count iface a
  let data := sys+256
  let slot := fun x => iface.slot token x
  let abi := fun (args syscalls : List Term) (gas tag start : Nat) (out : List Term) =>
    [(stack,[ped,rc,2^40-10000,sys,data,data+args.length,0,0].map lit),
     (data,args),(sys,syscalls),(start,out),
     (t.ap-7,[rc,sys,gas,sys+syscalls.length,tag,start,start+out.length].map lit)]
  let g := iface.gas
  let info := [short "GetExecutionInfo",g,g-1000,0,data+3].map lit
  let ctx := (data+3,[0,0,11,token,entry.selector].map lit)
  match a with
  | .balance owner =>
    abi [lit owner] (two false 1099511592156 (slot owner) lo hi) 1099511584236 0 (data+1) [lo,hi]
  | .insufficient =>
    let (gas,reason) := match iface with
      | .preset => (1099511564836,"ERC20: insufficient balance")
      | .component _ panicGas _ => (panicGas,"u256_sub Overflow")
    ctx :: abi [lit 22,lit 0,lit 1] (info ++ two false (g-1000) (slot 11) lo (lit 0))
      gas 1 (data+8) [lit (short reason)]
  | .sweep to | .send to | .sendLow to =>
    let (before,after,recipient,updated) := match a with
      | .send _ =>
        let j := credit to
        ((Term.plus (.atom 2) lo,Term.plus (.atom 3) hi),(Term.atom 2,Term.atom 3),
          (Term.atom j,Term.atom (j+1)),(Term.plus (.atom j) lo,Term.plus (.atom (j+1)) hi))
      | .sendLow _ =>
        let debit := (Term.atom 2,lit 0)
        let initial := (Term.plus (.atom 2) lo,hi)
        if to == 11 then (initial,debit,debit,initial)
        else (initial,debit,(.atom 4,.atom 5),(.plus (.atom 4) lo,.plus (.atom 5) hi))
      | _ => ((lo,hi),(lit 0,lit 0),(lit 0,lit 0),(lo,hi))
    let (keys,fields,result) := match iface with
      | .preset => ([topic,11,to],[lo,hi],[lit 1])
      | .component _ _ tag => (tag ++ [topic],[lit 11,lit to,lo,hi],[])
    let charged := if strictHigh iface a then g+250 else g
    let event := [short "EmitEvent",charged-36570,data+8,data+8+keys.length,
      data+72,data+72+fields.length,charged-37570,0].map lit
    let syscalls := info ++ two false (g-1000) (slot 11) before.1 before.2 ++
      two true (charged-8830) (slot 11) after.1 after.2 ++
      two false (charged-18830) (slot to) recipient.1 recipient.2 ++
      two true (charged-26570) (slot to) updated.1 updated.2 ++ event
    ctx :: (data+8,keys.map lit) :: (data+72,fields) ::
      abi [lit to,lo,hi] syscalls (charged-37560) 0 (data+136) result

private def agrees (m : Image) (b : Block) :=
  b.2.zipIdx.all fun (x,i) => m.cells[b.1+i]? == some x

/-- Every specified cell is read from the very memory used to step the CPU. -/
def Sees (mem : Memory) (e : Valuation) (b : Block) :=
  ∀ i (h : i < b.2.length), mem (b.1+i) = some (b.2[i].eval e)

private theorem observe {m : Image} {b : Block} (h : agrees m b) (e : Valuation) :
    Sees (m.memory e) e b := by
  intro i hi
  apply m.read
  have z := List.all_eq_true.mp h _ (List.getElem_mem (l := b.2.zipIdx) (n := i) (by simpa using hi))
  simpa using z

private def small (a : Scenario) (x : Term) : Bool :=
  match x with
  | .atom _ => true
  | .lit v => decide (v.val < 2^128)
  | _ => decide (x ∈ sums a)

private def base (p : Program) (a : Scenario) :=
  p.words.size + 11 + 2048 + (match a with | .sweep _ | .send _ | .sendLow _ => 12 | _ => 3)

private def ranges (iface : Interface) (m : Image) (p : Program) (a : Scenario) :=
  (List.range (count iface a)).all fun i => m.cells[base p a + i]?.any (small a)

private theorem bounded {iface : Interface} {m : Image} {p : Program} {a : Scenario} (ok : ranges iface m p a)
    {e : Valuation} (h : Admitted iface a e) (i : Nat) (hi : i < count iface a) :
    ∃ v, m.memory e (base p a+i) = some v ∧ v.val < 2^128 := by
  have b := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  cases he : m.cells[base p a+i]? with
  | none => simp [he] at b
  | some x =>
    refine ⟨_,m.read he e,?_⟩
    cases x <;> simp [he,small] at b
    · exact b
    · exact h.1 _
    all_goals exact h.2.1 _ b

/-- One checked execution family. Builtin hashes still depend on an external
table. No successful VM execution or arithmetic side condition is an input. -/
structure Runs (iface : Interface) (answers : List (List Nat)) (p : Program) (topic token : Nat)
    (a : Scenario) (entry : Entry) (t : Registers) (n : Nat) (hashes : List (List Nat)) : Prop where
  /-- Resolve the requested method through the class entry table. -/
  dispatch : p.entries.find? (fun x => x.name == (match a with | .balance _ => "balance_of" | _ => "transfer")) = some entry
  /-- Every consumed hash instance occurs in the external table. -/
  instances : hashes.length = (match a with | .sweep _ | .send _ | .sendLow _ => 4 | _ => 1) ∧
    ∀ xs ∈ hashes, xs.length = 3 ∧ xs ∈ answers
  /-- The terminal state restores both caller sentinels. -/
  exit : t.pc = 0 ∧ t.fp = 0
  /-- Construct one immutable memory and CPU run for every assignment of small limbs. -/
  run : ∀ e : Valuation, Admitted iface a e → ∃ mem,
    Loaded mem 1 (p.words.toList.map Int.ofNat) ∧
    RunIn mem (inside p) n (startAt p entry) t ∧
    (∀ b ∈ ports iface p topic token a entry t, Sees mem e b) ∧
    Sees mem e (p.words.size+11+2048, hashes.flatten.map lit) ∧
    ∀ i, i < count iface a → ∃ v, mem (base p a+i) = some v ∧ v.val < 2^128

/-- Recompute the CPU path from dispatch, without reading a trace or a PC list. -/
def checkWith (iface : Interface) (answers : List (List Nat)) (p : Program) (topic token : Nat)
    (a : Scenario) (w : Witness) :
    Except String (PLift (∃ entry t hashes, Runs iface answers p topic token a entry t w.steps hashes)) := do
  match a with
  | .balance x | .sweep x | .send x | .sendLow x => unless x == 11 || x == 22 do throw "outside holder footprint"
  | .insufficient => pure ()
  if let .component _ panicGas tag := iface then
    unless panicGas ≤ 2^40 do throw "panic gas domain"
    unless tag.length ≤ 1 && tag.all (· < PRIME) && iface.gas ≥ 37570 && iface.gas ≤ 2^40 do
      throw "component event or gas domain"
  let some ⟨entry,dispatch⟩ := (p.entries.find? (fun x => x.name ==
    (match a with | .balance _ => "balance_of" | _ => "transfer"))).attach | throw "entry"
  unless entry.builtins == ["pedersen","range_check"] && w.steps ≤ 2000 do throw "ABI or steps"
  let m := symbolic iface a p w
  let ⟨t,run⟩ ← walk p m w.steps (startAt p entry)
  let n := match a with | .sweep _ | .send _ | .sendLow _ => 4 | _ => 1
  let start := p.words.size+11+2048
  let hashes := (List.range n).map fun i => ((image p w).extract (start+3*i) (start+3*i+3)).toList
  if hs : hashes.length = n ∧ ∀ xs ∈ hashes, xs.length = 3 ∧ xs ∈ answers then
    if hb : agrees m (start,hashes.flatten.map lit) then
      if hr : ranges iface m p a then
        if done : t.pc = 0 ∧ t.fp = 0 then
          if hc : agrees m (1,p.words.toList.map lit) then
            if obs : (ports iface p topic token a entry t).all (agrees m) then
              return ⟨entry,t,hashes,dispatch,hs,done,by
                intro e bound
                refine ⟨_,?_,run e (valid iface a p w e bound),fun b h => observe (List.all_eq_true.mp obs b h) e,
                  observe hb e,bounded hr bound⟩
                intro i hi
                have hw := observe hc e i (by simpa using hi)
                simpa [lit,Term.eval,Felt.ofInt_natCast] using hw⟩
            else throw "ordered effects, calldata or return"
          else throw "class words"
        else throw "exit"
      else throw "ranges"
    else throw "hash cells"
  else throw "hash table"

/-- Specialize the shared verifier to the preset's ABI and gas policy. -/
def check (answers : List (List Nat)) (p : Program) (k : Keys) (token : Nat)
    (a : Scenario) (w : Witness) :=
  checkWith .preset answers p k.transfer token a w

end HairyCairoChecker.TokenTrace.Family
