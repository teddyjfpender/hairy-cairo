import HairyCairoSpec.Host.Footprint
import Lean.Data.Json

/-! # Recorded token calls against the ERC20 model

`call` derives the storage requests and events that one specified call must make from the state before
it, and compares them with the record. `Journal` replays a record cell by cell. Its theorems relate
the journal to the state, and `balanceOf` and `transfer` are the results for one call.
-/

namespace HairyCairoChecker.TokenTrace

open HairyCairoSpec.Host.Token HairyCairoSpec.Host.Token.Cells
open HairyCairoSpec.Host.Token.ERC20

/-- Resolved storage keys and event identifiers. -/
structure Keys where
  /-- Owner slot. -/
  owner : Nat
  /-- Pending owner slot. -/
  pending : Nat
  /-- Ownership transfer event selector. -/
  ownerEvent : Nat
  /-- Transfer selector. -/
  transfer : Nat
  /-- Approval selector. -/
  approval : Nat
  /-- Supply slot. -/
  supply : Nat
  /-- Name. -/
  name : Nat
  /-- Name data slot. -/
  nameData : Nat
  /-- Symbol slot. -/
  symbol : Nat
  /-- Symbol data slot. -/
  symbolData : Nat
  deriving Lean.FromJson

/-- One specified call, including ordered effects and output cells. -/
structure Call where
  /-- Name. -/
  name : String
  /-- Raw calldata. -/
  args : List Nat
  /-- Token address. -/
  t : Nat
  /-- Caller address. -/
  caller : Nat
  /-- True on success. -/
  ok : Bool
  /-- Return or panic data. -/
  output : List Nat
  /-- Ordered host observations. -/
  effects : List (List Nat)
  deriving Lean.FromJson

private abbrev Trace := List (List Nat)

/-- A low and high limb request in storage order. -/
def pair (op p n : Nat) : Trace :=
  [[op,p,n % 2^128],[op,p+1,n / 2^128]]

/-- Encode short Starknet identifiers in big-endian order. -/
def short (s : String) : Nat :=
  s.toUTF8.data.foldl (fun x b => 256*x+b.toNat) 0

private def check (ok : Bool) (reason : String) : Except String Unit :=
  unless ok do throw reason

private def expected (c : Call) (ok : Bool) (ret : List Nat) (trace : Trace) : Except String Unit := do
  check (ok == c.ok && ret == c.output) s!"{c.name} return"
  check (trace == c.effects) s!"{c.name} effects"

private def ownership (k : Keys) (a b : Nat) : Trace :=
  [[1,k.pending,0],[0,k.owner,a],[1,k.owner,b],[2,k.ownerEvent,a,b]]

private def issuedTrace (k : Keys) (t n : Nat) : Trace :=
  let base := layout.base t (.balance 11)
  ownership k 0 11 ++
    [[1,k.name,5],[1,k.nameData,short "Token"],[1,k.symbol,3],[1,k.symbolData,short "TKN"]] ++
    pair 0 k.supply 0 ++ pair 1 k.supply n ++
    pair 0 base 0 ++ pair 1 base n ++ [[2,k.transfer,0,11] ++ limbs n]

private def grantTrace (k : Keys) (t n : Nat) : Trace :=
  pair 1 (layout.base t (.allowance 11 33)) n ++ [[2,k.approval,11,33] ++ limbs n]

-- The exact read after the debit matters when both addresses are the same.
/-- Derive tentative storage requests and an event from current balances. -/
def moveTrace (k : Keys) (s : State) (t a b n : Nat) : Trace :=
  let x := layout.base t (.balance a)
  let y := layout.base t (.balance b)
  let debit := Cells.read layout s t (.balance a)
  let debited := write layout s t (.balance a) (debit - n)
  let credit := Cells.read layout debited t (.balance b)
  let reads := pair 0 x debit
  if a = 0 ∨ b = 0 then [] else if debit < n then reads else
  reads ++ (pair 1 x (debit - n) ++ (pair 0 y credit ++
    if credit + n < 2^256 then
      pair 1 y (credit + n) ++ [[2,k.transfer,a,b] ++ limbs n]
    else []))

private def panicWord (a : Action) : Fault → String
  | .denied => "ERC20: insufficient allowance"
  | .funds => "ERC20: insufficient balance"
  | .zero => match a with
    | .approve .. => "ERC20: approve to 0"
    | _ => "ERC20: transfer to 0"
  | _ => ""

private def applyCall (c : Call) (s : State) (a : Action) (trace : Trace) :
    Except String State := do
  let log := [[3]] ++ trace
  -- A zero destination fails at the first check, before resolving any cells.
  -- Every other action must bind all its paths to the independently derived keys.
  let plan := [(0, a)]
  let touched := Footprint.paths plan
  let resolved := touched.all fun k => layout.listed k.1 k.2
  let result ← if resolved then do
      let some r := Footprint.checked (2^251) layout.base s plan 0
        | throw "invalid storage footprint"
      pure (match r.failure with | none => Except.ok r.world | some e => Except.error e)
    else do
      match a with
      | .transfer _ _ 0 _ | .approve _ _ 0 _ =>
        let .error .zero := run layout s (lower a) | throw "expected immediate zero rejection"
        pure (.error .zero)
      | _ => throw "unresolved storage path"
  match result, step (view layout s) a with
  | .error f, .error g =>
    let msg := panicWord a f
    check (f == g && !msg.isEmpty) "unmodelled panic"
    expected c false [short msg] log
    return s
  | .ok r, .ok model =>
    expected c true [1] log
    let p := view layout r
    check (p.events == model.events && p.balance c.t 11 == model.balance c.t 11 &&
      p.balance c.t 22 == model.balance c.t 22 &&
      p.allowance c.t 11 33 == model.allowance c.t 11 33) "projection"
    return r
  | _, _ => throw "cell execution disagrees with action"

/-- All physical cells in the two-holder preset, including metadata. -/
def locations (k : Keys) (t : Nat) : List Nat :=
  [k.owner,k.pending,k.supply,k.supply+1,k.name,k.nameData,k.symbol,k.symbolData] ++
    [Slot.balance 11,.balance 22,.allowance 11 33].flatMap fun x =>
      let p := layout.base t x
      [p,p+1]

/-- The preset model on the registered storage footprint. Reject unsupported inputs. -/
def call (k : Keys) (s : State) (c : Call) : Except String State := do
  let t := c.t
  let a := c.caller
  let old := s.mem t k.owner
  let bal := fun x => Cells.read layout s t (.balance x)
  let grant := Cells.read layout s t (.allowance 11 33)
  let approval := layout.base t (.allowance 11 33)
  let who := [[0,k.owner,old],[3]]
  match c.name, c.args with
  | "constructor", [0,name,5,0,symbol,3,lo,hi,11,11] =>
    check (name == short "Token" && symbol == short "TKN") "constructor inputs"
    check ((locations k t).all (fun p => s.mem t p == 0)) "dirty constructor"
    let n ← fromLimbs lo hi
    expected c true [] (issuedTrace k t n.val)
    let owned := put (put s t k.pending 0) t k.owner 11
    let named := put (put owned t k.name 5) t k.nameData name
    let metadata := put (put named t k.symbol 3) t k.symbolData symbol
    let r := put (put metadata t k.supply lo) t (k.supply+1) hi
    return write layout r t (.balance 11) n.val
  | "transfer", [b,lo,hi] =>
    let n ← fromLimbs lo hi
    return ← applyCall c s (.transfer t a b n) (moveTrace k s t a b n.val)
  | "approve", [b,lo,hi] =>
    let n ← fromLimbs lo hi
    check (a == 11 && (b == 0 || b == 33)) "approval footprint"
    return ← applyCall c s (.approve t a b n) (if b == 0 then [] else grantTrace k t n.val)
  | "transfer_from", [11,b,lo,hi] | "transferFrom", [11,b,lo,hi] =>
    check (a == 33) "delegated identity"
    let n ← fromLimbs lo hi
    let logs := if grant == unlimited then [] else grantTrace k t (grant - n.val)
    let tail := if grant < n.val then [] else logs ++ moveTrace k s t 11 b n.val
    return ← applyCall c s (.delegated t a 11 b n) (pair 0 approval grant ++ tail)
  | "total_supply", [] | "totalSupply", [] =>
    let n := s.mem t k.supply + s.mem t (k.supply+1)*2^128
    expected c true (limbs n) (pair 0 k.supply n)
  | "balance_of", [x] | "balanceOf", [x] =>
    check (layout.listed t (.balance x)) "unresolved balance"
    expected c true (limbs (bal x)) (pair 0 (layout.base t (.balance x)) (bal x))
  | "allowance", [11,33] => expected c true (limbs grant) (pair 0 approval grant)
  | "owner", [] => expected c true [old] [[0,k.owner,old]]
  | "decimals", [] => expected c true [18] []
  | "name", [] =>
    check (s.mem t k.name == 5 && s.mem t k.nameData == short "Token") "unsupported name"
    expected c true [0,short "Token",5] [[0,k.name,5],[0,k.nameData,short "Token"]]
  | "symbol", [] =>
    check (s.mem t k.symbol == 3 && s.mem t k.symbolData == short "TKN") "unsupported symbol"
    expected c true [0,short "TKN",3] [[0,k.symbol,3],[0,k.symbolData,short "TKN"]]
  | "transferOwnership", [0] | "transfer_ownership", [0] =>
    expected c false [short "New owner is the zero address"] []
  | "upgrade", [_] | "transferOwnership", [_] | "transfer_ownership", [_]
  | "renounceOwnership", [] | "renounce_ownership", [] =>
    if old != a then expected c false [short "Caller is not the owner"] who
    else
      check (c.name != "upgrade") "replacement outside scope"
      let next := c.args.headD 0
      expected c true [] (who ++ ownership k old next)
      return put (put s t k.pending 0) t k.owner next
  | _, _ => throw s!"unsupported entry {c.name}"
  return s


/-- Independent syscall state. Retain all raw events with their emitter,
including ownership changes and the mint in the constructor. -/
structure Journal where
  /-- Stored cells indexed by contract and key. -/
  mem : Nat → Nat → Nat
  /-- Committed events in emission order. -/
  events : List (Nat × List Nat)

/-- Execute a single request without consulting the selector or token model. -/
def Journal.issue (k : Keys) (t : Nat) (j : Journal) : List Nat → Option Journal
  | [0,p,v] => if p ∈ locations k t ∧ j.mem t p = v then some j else none
  | [1,p,v] => if p ∈ locations k t then
      some {j with mem := fun u q => if u = t ∧ q = p then v else j.mem u q}
    else none
  | 2 :: topic :: a :: b :: data =>
    some {j with events := j.events ++ [(t,topic :: a :: b :: data)]}
  | [3] => some j
  | _ => none

/-- Intermediate reads see prior writes, even in calls that eventually panic. -/
def Journal.run (k : Keys) (t : Nat) (j : Journal) : List (List Nat) → Option Journal
  | [] => some j
  | op :: rest => (j.issue k t op).bind fun next => next.run k t rest

/-- Revert both storage and the complete event stream on panic. -/
def Journal.commit (k : Keys) (j : Journal) (c : Call) : Option Journal :=
  (j.run k c.t c.effects).map fun next => if c.ok then next else j

theorem Journal.rollback {k : Keys} {j j' : Journal} {c : Call}
    (h : j.commit k c = some j') (failed : c.ok = false) : j' = j := by
  unfold commit at h
  cases j.run k c.t c.effects <;> simp_all

theorem Journal.read {k : Keys} {j j' : Journal} {t p v : Nat}
    (h : j.issue k t [0,p,v] = some j') :
    p ∈ locations k t ∧ j.mem t p = v ∧ j' = j := by
  simp only [issue] at h
  split at h
  · rename_i ok
    exact ⟨ok.1, ok.2, (Option.some.inj h).symm⟩
  · contradiction

private theorem issue_frame {k : Keys} {j j' : Journal} {t u p : Nat} {op : List Nat}
    (h : j.issue k t op = some j') (far : u ≠ t ∨ p ∉ locations k t) :
    j'.mem u p = j.mem u p := by
  unfold Journal.issue at h
  split at h <;> (repeat' split at h) <;> try contradiction
  all_goals
    cases h
  all_goals try rfl
  dsimp
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    simp_all
  · rfl

theorem Journal.frame {k : Keys} {j j' : Journal} {t u p : Nat} {ops : List (List Nat)}
    (h : j.run k t ops = some j') (far : u ≠ t ∨ p ∉ locations k t) :
    j'.mem u p = j.mem u p := by
  induction ops generalizing j with
  | nil => simp [run] at h; subst j'; rfl
  | cons op ops ih =>
    simp only [run,Option.bind_eq_some_iff] at h
    obtain ⟨w,one,rest⟩ := h
    exact (ih rest).trans (issue_frame one far)

/-- Compare every physical slot in both test instances at this boundary. -/
def Journal.agrees (k : Keys) (j : Journal) (s : State) : Bool :=
  [12345,12346].all fun t => (locations k t).all fun p => j.mem t p == s.mem t p

theorem Journal.cell {k : Keys} {j : Journal} {s : State} {t p : Nat}
    (h : j.agrees k s) (asset : t ∈ [12345,12346]) (key : p ∈ locations k t) :
    j.mem t p = s.mem t p :=
  eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h t asset) p key)

/-- Ordered committed writes to one physical key, independent of the
interpreter's memory representation. -/
def lastWrite (t u p : Nat) (v : Nat) : List Nat → Nat
  | [1,q,w] => if u = t ∧ p = q then w else v
  | _ => v

/-- Event extraction retains the original emitting contract. -/
def emitted (t : Nat) : List Nat → List (Nat × List Nat)
  | 2 :: topic :: a :: b :: data => [(t,topic :: a :: b :: data)]
  | _ => []

private theorem issue_values {k : Keys} {j r : Journal} {t : Nat} {op : List Nat}
    (h : j.issue k t op = some r) (u p : Nat) :
    r.mem u p = lastWrite t u p (j.mem u p) op ∧
    r.events = j.events ++ emitted t op := by
  unfold Journal.issue at h
  split at h <;> (repeat' split at h) <;> try contradiction
  all_goals cases h <;> simp [lastWrite,emitted]

theorem Journal.values {k : Keys} {j r : Journal} {t : Nat} {ops : List (List Nat)}
    (h : j.run k t ops = some r) (u p : Nat) :
    r.mem u p = ops.foldl (lastWrite t u p) (j.mem u p) ∧
    r.events = j.events ++ ops.flatMap (emitted t) := by
  induction ops generalizing j with
  | nil => simp [run] at h; subst r; simp
  | cons op ops ih =>
    simp only [run,Option.bind_eq_some_iff] at h
    obtain ⟨w,one,rest⟩ := h
    obtain ⟨cell,log⟩ := issue_values one u p
    simpa only [cell, log, List.foldl_cons, List.flatMap_cons, List.append_assoc] using ih rest

/-- The host must have executed the whole tentative prefix before
answering any read, including reads in transactions that panic. -/
theorem Journal.readAt {k : Keys} {j r : Journal} {t p v : Nat}
    {xs ys : List (List Nat)}
    (h : j.run k t (xs ++ [0,p,v] :: ys) = some r) :
    v = xs.foldl (lastWrite t t p) (j.mem t p) := by
  induction xs generalizing j with
  | nil =>
    simp only [List.nil_append, run, Option.bind_eq_some_iff] at h
    obtain ⟨_,one,_⟩ := h
    exact (Journal.read one).2.1.symm
  | cons op xs ih =>
    simp only [List.cons_append, run, Option.bind_eq_some_iff] at h
    obtain ⟨_,one,rest⟩ := h
    rw [List.foldl_cons, ← (issue_values one t p).1]
    exact ih rest

/-- Both cells of the live balance slot are available to the independent
journal, with the low limb in canonical form. -/
structure BalanceReady (k : Keys) (s : State) (t a : Nat) : Prop where
  /-- Exact slot in the contract footprint. -/
  listed : layout.listed t (.balance a)
  /-- The low cell is an admitted syscall key. -/
  low : layout.base t (.balance a) ∈ locations k t
  /-- The high cell is an admitted syscall key. -/
  high : layout.base t (.balance a)+1 ∈ locations k t
  /-- Physical limb bounds, independent of the projected value. -/
  canonical : s.mem t (layout.base t (.balance a)) < 2^128

/-- Journal initialized with the physical cells and prior event log. -/
abbrev stream (s : State) (log : List (Nat × List Nat)) : Journal := ⟨s.mem,log⟩

private theorem reads {k : Keys} {s : State} {t a : Nat} (ready : BalanceReady k s t a)
    (log : List (Nat × List Nat)) (rest : Trace) :
    (stream s log).run k t
      (pair 0 (layout.base t (.balance a)) (Cells.read layout s t (.balance a)) ++ rest) =
    (stream s log).run k t rest := by
  let p := layout.base t (.balance a)
  let n := Cells.read layout s t (.balance a)
  have lo : n % 2^128 = s.mem t p := by
    simp [n,p,Cells.read,ready.listed,Nat.mod_eq_of_lt ready.canonical]
  have hi : n / 2^128 = s.mem t (p+1) := by
    simp only [n,Cells.read,ready.listed,ite_true]
    have := ready.canonical
    unfold p
    omega
  change Journal.run _ _ _ ([0,p,n % 2^128] :: [0,p+1,n / 2^128] :: rest) = _
  rw [lo,hi]
  simp [Journal.run,Journal.issue,stream,p,ready.low,ready.high]

private theorem writes {k : Keys} {s : State} {t a : Nat} (ready : BalanceReady k s t a)
    (log : List (Nat × List Nat)) (n : Nat) (rest : Trace) :
    (stream s log).run k t (pair 1 (layout.base t (.balance a)) n ++ rest) =
    (stream (write layout s t (.balance a) n) log).run k t rest := by
  simp [pair,Journal.run,Journal.issue,stream,ready.low,ready.high,write,put]

private theorem afterWrite {k : Keys} {s : State} {t a b : Nat}
    (aOk : BalanceReady k s t a) (bOk : BalanceReady k s t b) (n : Nat) :
    BalanceReady k (write layout s t (.balance a) n) t b := by
  refine ⟨bOk.listed,bOk.low,bOk.high,?_⟩
  by_cases eq : b = a
  · subst b
    simp [write,put,Nat.mod_lt _ (show 0 < 2^128 by decide)]
  have far := separate _ _ _ aOk.listed bOk.listed (by simp [Ne.symm eq])
  rw [Cells.frame _ _ _ _ _ _ _ (.inr (by constructor <;> omega))]
  exact bOk.canonical

/-- All balances and either token instance. The generated getter reads
exactly two cells, returns their ABI limbs and leaves the full journal intact. -/
theorem balanceOf {k : Keys} {s : State} {t a : Nat} (ready : BalanceReady k s t a)
    (log : List (Nat × List Nat)) :
    let n := (view layout s).balance t a
    (stream s log).run k t (pair 0 (layout.base t (.balance a)) n) = some (stream s log) ∧
    limbs n = [s.mem t (layout.base t (.balance a)),s.mem t (layout.base t (.balance a)+1)] := by
  constructor
  · simpa [Journal.run,view] using reads ready log []
  · simp only [view,Cells.read,ready.listed,ite_true,limbs,List.cons.injEq]
    refine ⟨?_,?_,trivial⟩
    all_goals have := ready.canonical
    all_goals omega

/-- Construct a direct call with the status from cell semantics. An empty
payload for an unmodelled fault confers no ABI or panic-message claim. -/
def transferCall (k : Keys) (s : State) (t a b : Nat) (n : Amount) : Call :=
  let act := Action.transfer t a b n
  let r := Cells.run layout s (lower act)
  let output := match r with
    | .ok _ => [1]
    | .error f => if (panicWord act f).isEmpty then [] else [short (panicWord act f)]
  ⟨"transfer",b :: limbs n.val,t,a,r.isOk,output,[3] :: moveTrace k s t a b n.val⟩

/-- Construct and validate the ordered read/write/event stream for a direct
transfer, including self-aliasing, a failed debit and rollback after a failed
credit. The source relation is simultaneous replacement of balances. -/
theorem transfer {k : Keys} {s : State} {t a b : Nat} (n : Amount)
    (aOk : BalanceReady k s t a) (bOk : BalanceReady k s t b)
    (valid : (view layout s).Valid) (log : List (Nat × List Nat)) :
    let act := Action.transfer t a b n
    let r := Cells.run layout s (lower act)
    let j := stream s log
    project layout r = step (view layout s) act ∧
      j.commit k (transferCall k s t a b n) =
        some (match r with
        | .error _ => j
        | .ok out => stream out (log ++ [(t,[k.transfer,a,b] ++ limbs n.val)])) := by
  constructor
  · apply call_correct separate _ _ valid
    intro i hi
    change i ∈ [Instr.check a b,.debit t a n.val,.credit t b n.val,.log t a b n.val] at hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl
    · trivial
    · exact aOk.listed
    · exact bOk.listed
    · trivial
  · let x := Cells.read layout s t (.balance a)
    let debited := write layout s t (.balance a) (x-n.val)
    let y := Cells.read layout debited t (.balance b)
    let out := write layout debited t (.balance b) (y+n.val)
    have actual : Cells.run layout s (lower (.transfer t a b n)) =
        if a = 0 ∨ b = 0 then .error .zero else if x < n.val then .error .funds
        else if y+n.val < 2^256 then .ok {out with events := s.events ++ [.transfer t a b n.val]}
        else .error .overflow := by
      change Cells.run layout s [.check a b,.debit t a n.val,.credit t b n.val,.log t a b n.val] = _
      simp only [Cells.run]
      rfl
    simp only [Journal.commit,transferCall,actual]
    rw [Journal.run,Journal.issue,Option.bind_some,moveTrace]
    by_cases zero : a = 0 ∨ b = 0
    · rw [ite_eq_left zero,ite_eq_left zero]; rfl
    rw [ite_eq_right zero,ite_eq_right zero]
    by_cases funds : x < n.val
    · rw [ite_eq_left funds]
      unfold x at funds
      rw [ite_eq_left funds]
      have h := reads aOk log []
      rw [List.append_nil] at h
      rw [h]; rfl
    rw [ite_eq_right funds]
    have funds' : ¬ Cells.read layout s t (.balance a) < n.val := funds
    rw [ite_eq_right funds',reads aOk,writes aOk,reads (afterWrite aOk bOk _)]
    by_cases fits : y+n.val < 2^256
    · erw [ite_eq_left fits,ite_eq_left fits,writes (afterWrite aOk bOk _)]
      rfl
    · erw [ite_eq_right fits,ite_eq_right fits]
      rfl

end HairyCairoChecker.TokenTrace
