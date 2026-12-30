import HairyCairoChecker.SierraCasm.AutomaticSafe
import HairyCairoChecker.Starknet.PricePath
import HairyCairoChecker.Starknet.Choice
import HairyCairoChecker.Starknet.Class

/-! # Typing of contracts

`AutomaticSafe` types whole programs. The results of a system call are cells without any known range there. That
holds for every reply, so typing needs no host contract. The gas that comes back is such a cell as well. So a
contract needs more rules.

* Addresses from memory have no known range either, and no libfunc asks for one.
* `redeposit_gas` accepts a counter without a bound, `withdraw_gas` does not. So a contract that
  withdraws gas after a system call is refused, with the statement and the reason.
* An explicit builtin-price argument must come from a runtime table load along every incoming path.
  The pointer check is independent of the check of the gas counter.
* A function may take or return either kind of counter. `search` finds out which.
  It can also propose prepaid slack for a helper's refunds. An external entry
  must still start with zero slack, and every internal call must pay for its own.

`typeProgram` proposes one table for the entry points and all functions they reach, and checks it.
`typed_door` turns the table into `Typed`, the premise of the class theorem. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (Heap RunContext ExecSem SystemCall)
open HairyCairoChecker.V1.AutomaticSafe (look lands lands_next branches branches_next localAt spare merge)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Rules -/

/-- `uN_eq` compares two cells even when a range for one of them is unavailable,
as with a length computed from two pointers. Neither successor learns a bound. -/
def cellEq : SRule Impl.eq.sem := counted _ [1, 1] [[], []] fun _ _ h => by
  obtain ⟨x, _, rfl, hx, h⟩ := lengths_cons h
  obtain ⟨y, rfl, hy⟩ := lengths_one h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hy
  refine ⟨⟨x, y, rfl⟩, ?_⟩
  rintro _ _ ⟨_, _, _, rfl, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩ <;> rfl

/-- `storage_address_from_base_and_offset`: a sum of two cells. -/
def offset : SRule (Impl.feltBinOp .add).sem := counted _ [1, 1] [[1]] fun _ vs h => by
  obtain ⟨x, _, rfl, hx, h⟩ := lengths_cons h
  obtain ⟨y, rfl, hy⟩ := lengths_one h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hy
  exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

/-- `redeposit_gas` on any counter. The sum may wrap, and nothing is claimed about it. -/
def refund (k : Nat) : SRule (Impl.redepositGas k).sem := counted _ [1] [[1]] fun _ vs h => by
  obtain ⟨g, rfl, hg⟩ := lengths_one h
  exact ⟨⟨g, rfl⟩, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

/-- `redeposit_gas` with builtin prices, on any counter. -/
def pricedRefund (query : Bool) (tokens k : Nat) (counts : List Nat) :
    SRule (Impl.pricedRefund query tokens k counts).sem :=
  counted _ [1] [if query then [1, 1] else [1]] fun _ vs h => by
    obtain ⟨g, rfl, hg⟩ := lengths_one h
    refine ⟨⟨g, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, rfl⟩
    cases query <;> rfl

private theorem cells_sizes : ∀ ks : List Nat, (ks.map Shape.cells).map Shape.size = ks
  | [] => rfl
  | k :: ks => congrArg (k :: ·) (cells_sizes ks)

/-- `struct_deconstruct` on cells that were read from memory, such as the execution information. -/
def split (ks : List Nat) : SRule (Impl.structDeconstruct ks).sem :=
  (cells_sizes ks) ▸ (Safe.unpack (ks.map .cells) (by
    rw [List.all_map]; exact List.all_eq_true.mpr fun _ _ => rfl) :
      SRule (fun _ => Sierra.structDeconstruct ((ks.map Shape.cells).map Shape.size)))

/-- The rules that a contract needs in addition, by the implementation. `AutomaticSafe` has those for system
calls. -/
def hostRules : (op : Impl) → List (SRule op.sem)
  | .eq => [cellEq]
  | .feltBinOp .add => [offset]
  | .const k => [null k]
  | .structDeconstruct ks => [split ks]
  | .redepositGas k => [refund k]
  | .pricedRefund q t k counts => [pricedRefund q t k counts]
  | _ => []

variable {p : Sierra} {md : Meta} {i : Nat} {T : Refine.Env Shape}

/-- The premise of typing: prices, if the program reads them. -/
private abbrev Here (p : Sierra) (md : Meta) : RunContext → Prop := Tabled p md

/-- The same rules under the premise about prices, and `withdraw_gas` with builtin prices. -/
def givenRules (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) :
    (op : Impl) → List Shape → List (SRule (within (Here p md) op.sem))
  | .pricedWithdrawal _ k counts, [_, .gas a] =>
    if h : paid = true ∧ ceiling k counts < limit then
      [chargedWithdraw (a := a) (fun _ here => here (same.trans h.1)) h.2] else []
  | op, ss => (hostRules op ++ choices op ss).map anywhere

/-- Types without a promised range in a contract. An address may come from the execution information,
and no rule of the proof system bounds it. No libfunc asks for the bound either. -/
def unbounded : List String := ["ContractAddress", "ClassHash", "StorageAddress", "StorageBaseAddress"]

/-- Rules for values that contain such a type, by the declared type of the libfunc. -/
def rawRules (p : Sierra) (d : Decl) (op : Impl) (ss : List Shape) : List (SRule op.sem) :=
  if (d.args.head?.bind typeArg).any (AutomaticSafe.mentions p unbounded 64) then
    AutomaticSafe.rules p d unbounded op ss
  else []

/-- One statement that a host rule types. -/
structure HostUse (P : Nat → Option PStmt) (i : Nat) (T : Refine.Env Shape) where
  /-- Its relation. -/
  sem : ExecSem
  /-- Its operands. -/
  args : List Nat
  /-- Its branches. -/
  brs : List (Nat × List Nat)
  /-- The types of the operands. -/
  operands : List Shape
  /-- The rule. It relies on no condition about the host. -/
  rule : RuleUnder (AutomaticSafe.policy false) sem
  /-- It is the statement. -/
  code : P i = some (.invoke sem args brs)
  /-- The operands have these types. -/
  get : T.get args = some operands
  /-- They fit. -/
  fits : subs operands rule.inputs

/-- Look for a rule at a statement. -/
def useOf (p : Sierra) (md : Meta) (i : Nat) (T : Refine.Env Shape)
    (rules : (op : Impl) → List Shape → List (SRule (within (Here p md) op.sem))) :
    Option (HostUse (given (Here p md) (strictMeaning p md)) i T) :=
  match hsrc : sourceAt p md i with
  | none => none
  | some (op, args, _) =>
    match hg : T.get args with
    | none => none
    | some ss =>
      if h : op ≠ .inverse ∧ deferredAt p md i = none then
        (AutomaticSafe.first false ss ((rules op ss).map (·.under _))).map fun ⟨r, fits⟩ =>
          ⟨_, _, _, ss, r, by unfold given; rw [Automatic.ordinary hsrc h.2 h.1]; rfl, hg, fits⟩
      else none

/-- With a host rule. -/
def hostUse (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (i : Nat) (T : Refine.Env Shape) :
    Option (HostUse (given (Here p md) (strictMeaning p md)) i T) := useOf p md i T (givenRules p md paid same)

/-- With a rule for values of unbounded types. -/
def rawUse (p : Sierra) (md : Meta) (i : Nat) (T : Refine.Env Shape) :
    Option (HostUse (given (Here p md) (strictMeaning p md)) i T) :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => (p.libfuncs.lookup lf).bind fun d =>
      useOf p md i T fun op ss => (rawRules p d op ss).map anywhere
  | _ => none

private abbrev Marked (p : Sierra) (md : Meta) (m : PricePath.Plan) :=
  PricePath.guarded m (given (Here p md) (strictMeaning p md))

/-- A withdrawal with a nonzero builtin charge and a tracked pointer. -/
def explicitUse (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (m : PricePath.Plan) (i : Nat) (T : Refine.Env Shape) : Option (HostUse (Marked p md m) i T) :=
  match src : sourceAt p md i with
  | some (.withdrawGasAll k counts, [r,g,x], _) =>
    match get : T.get [r,g,x] with
    | some [s, .gas a, u] =>
      if ok : paid = true ∧ m i = some x ∧ ceiling k counts < limit ∧
          subs [s, .gas a, u] [.cells 1, .gas a, .cells 1] then
        let rule := PricePath.explicit (K := Here p md) (r := r) (g := g) (x := x)
          (a := a) (fun _ here => here (same.trans ok.1)) ok.2.2.1
        some ⟨_, [r,g,x], _, _, rule.under _, by
          unfold Marked PricePath.guarded given
          rw [Automatic.ordinary src (by simp only [deferredAt, src]) (by nofun), ok.2.1]
          rfl, get, ok.2.2.2⟩
      else none
    | _ => none
  | _ => none

/-- Check one row: with the rules of `AutomaticSafe`, or with one of the rules above. -/
def rowAt (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (tab : Table) (i : Nat) (f : Fun)
    (T : Refine.Env Shape) : Except String (PLift (Local (given (Here p md) (strictMeaning p md)) tab i f T)) :=
  match localAt false p md tab i f T with
  | .ok ⟨ok⟩ => .ok ⟨ok.given⟩
  | .error e =>
    let try' := fun (use : Option (HostUse (given (Here p md) (strictMeaning p md)) i T))
        (other : Except String (PLift (Local (given (Here p md) (strictMeaning p md)) tab i f T))) =>
      match use with
      | none => other
      | some u =>
        if h : branches tab f (T.drop u.args) u.brs u.rule.outputs then
          .ok ⟨.invoke u.rule u.code u.get u.fits (branches_next h)⟩
        else other
    try' (rawUse p md i T) (try' (hostUse p md paid same i T) (.error e))

private def checkedAt (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (m : PricePath.Plan) (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Except String (PLift (Local (Marked p md m) tab i f T)) :=
  match rowAt p md paid same tab i f T with
  | .ok ⟨ok⟩ => .ok ⟨PricePath.localGuard ok⟩
  | .error e =>
    match explicitUse p md paid same m i T with
    | some u =>
      if h : branches tab f (T.drop u.args) u.brs u.rule.outputs then
        .ok ⟨.invoke u.rule u.code u.get u.fits (branches_next h)⟩
      else .error e
    | none => .error e

private def rowsBelow (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (m : PricePath.Plan) (tab : Table) : (n : Nat) →
    Except String (PLift (∀ i < n, ∀ f T, tab i = some (f, T) → Local (Marked p md m) tab i f T))
  | 0 => .ok ⟨by intro i h; cases h⟩
  | n + 1 => do
    let ⟨before⟩ ← rowsBelow p md paid same m tab n
    match here : tab n with
    | none => return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e
        · exact before i (by omega) f T e⟩
    | some (g, U) =>
      let ⟨ok⟩ ← checkedAt p md paid same m tab n g U
      return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e; exact ok
        · exact before i (by omega) f T e⟩

/-- Check every row of a table from any source. -/
def consistent (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (m : PricePath.Plan) (tab : AutomaticSafe.Rows) :
    Except String (PLift (Consistent (Marked p md m) (look tab))) := do
  let ⟨all⟩ ← rowsBelow p md paid same m (look tab) tab.size
  return ⟨fun i f T e => all i (by
    unfold look at e
    by_cases h : i < tab.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at e; cases e) f T e⟩

/-! ## The untrusted search -/

/-- Functions that take, and functions that return, a counter without a bound. -/
structure Loose where
  /-- They take one. -/
  takes : List Nat := []
  /-- They return one. -/
  gives : List Nat := []
  /-- Search for prepaid helper refunds only when a withdrawal failed. -/
  fund : Bool := false
  /-- Required slack on input to a helper. Checked at every call. -/
  credits : List (Nat × Nat) := []
  /-- External doors cannot demand slack beyond what the ABI promises. -/
  doors : List Nat := []
  /-- Ask for more credit at most once per statement. Another visit can
  still use the width-only rule, e.g. after a syscall with arbitrary gas. -/
  requested : List Nat := []

/-- This only changes the proposed signature. The call rule still proves
that all actual callers supply the credit, including recursive back edges. -/
private def request (l : Loose) (f : Fun) (i k : Nat) : Option Loose :=
  if k > 0 && !l.requested.contains i && !l.doors.contains f.entry && !l.takes.contains f.entry &&
      f.ins.any (fun | .gas _ => true | _ => false) then
    let c := (l.credits.lookup f.entry).getD 0
    some { l with requested := i :: l.requested, credits := (f.entry, c + k) :: l.credits.filter (·.1 != f.entry) }
  else none

private def refundGap (op : Impl) : List Shape → Nat
  | [.gas a] => match op with
    | .redepositGas k | .unspentGas k => k - a
    | .pricedRefund _ _ k counts => if Sierra.Price.terms counts = [] then k - a else 0
    | _ => 0
  | _ => 0

private def callGap : List Shape → List Shape → Nat
  | .gas a :: _, .gas c :: _ => c - a
  | _ :: ss, _ :: ts => callGap ss ts
  | _, _ => 0

private def loosen (yes : Bool) (ss : List Shape) : List Shape :=
  if yes then ss.map fun | .gas _ => .cells 1 | s => s else ss

private def signature (p : Sierra) (l : Loose) (f : SFunc) : Option Fun := do
  let credit := (l.credits.lookup f.entry).getD 0
  let ins := (← AutomaticSafe.inputs p f unbounded).map fun | .gas a => .gas (a + credit) | s => s
  return ⟨f.entry, f.params.map (·.1), loosen (l.takes.contains f.entry) ins,
    loosen (l.gives.contains f.entry) (← AutomaticSafe.outputs p f unbounded)⟩

/-- A final refusal, or a better guess for the signatures. -/
private abbrev Fault := String ⊕ Loose

private def refusal {α : Type} (i : Nat) (why : String) : Except Fault α :=
  .error (.inl s!"HOST-TYPE: statement {i}: {why}")

/-- A helper can refund more than its own withdrawal if the caller
already made room. Retry that case from clean signatures before refusing.
A host reply never acquires a bound in this search. -/
private def needCounter {α : Type} (l : Loose) (i : Nat) (name : String) : Except Fault α :=
  if l.fund then refusal i s!"{name} on a counter that has no known bound"
  else .error (.inr { fund := true, doors := l.doors })

private def words (ss : List Shape) : String :=
  "; ".intercalate (ss.map fun s => match s with
    | .gas a => s!"counter with {a} to spare" | .cells n => s!"{n} raw" | s => s!"{s.size} typed")

/-- Rows that must exist after this one. -/
private def successors (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (m : PricePath.Plan) (l : Loose) (f : Fun) (i : Nat) (T : Refine.Env Shape) :
    Except Fault (List (Nat × Fun × Refine.Env Shape)) :=
  match p.stmts[i]? with
  | none => refusal i "missing statement"
  | some (.ret args) =>
    match T.get args with
    | none => refusal i "undefined return value"
    | some ss =>
      if subs ss f.outs then .ok []
      else if !l.gives.contains f.entry && subs ss (loosen true f.outs) then
        .error (.inr { l with gives := f.entry :: l.gives })
      else refusal i s!"incorrect return types ({words ss})"
  | some (.invoke lf _ _) =>
    match directCallAt p md i with
    | some (g, args, xs) =>
      match signature p l g, T.get args with
      | some g', some ss =>
        let d := spare ss g'.ins
        let gap := if l.fund then callGap ss g'.ins else 0
        if let some l' := request l f i gap then .error (.inr l') else
        if passed d ss g'.ins then
          .ok [(g'.entry, g', Refine.Env.ofList g'.params g'.ins),
            (i + 1, f, (T.drop args).setAll xs (g'.outs.map (lift d)))]
        else if !l.takes.contains g.entry && passed 0 ss (loosen true g'.ins) then
          .error (.inr { l with takes := g.entry :: l.takes })
        else refusal i s!"incorrect call arguments ({words ss}) for ({words g'.ins})"
      | none, _ => refusal i "a callee has a parameter or a result of an unsupported type"
      | _, none => refusal i "undefined call argument"
    | none =>
      let next := fun (args : List Nat) (brs : List (Nat × List Nat)) (outs : List (List Shape)) =>
        (outs.zip brs).map fun (ts, t, xs) => (t, f, (T.drop args).setAll xs ts)
      match hsrc : sourceAt p md i, p.libfuncs.lookup lf with
      | some (op, args, _), some d =>
        let gap := if l.fund then refundGap op ((T.get args).getD []) else 0
        if let some l' := request l f i gap then .error (.inr l') else
        match rawUse p md i T with
        | some u => .ok (next u.args u.brs u.rule.outputs)
        | none =>
        match AutomaticSafe.useAt false p md i T d hsrc with
        | .ok u => .ok (next u.args u.brs u.rule.outputs)
        | .error e =>
          match hostUse p md paid same i T with
          | some u => .ok (next u.args u.brs u.rule.outputs)
          | none =>
            match explicitUse p md paid same m i T with
            | some u => .ok (next u.args u.brs u.rule.outputs)
            | none =>
              match sourceAt p md i with
              | some (.withdrawGasAll k counts, args, _) =>
                match T.get args with
                | some [_, .gas _, _] =>
                  if ceiling k counts ≥ limit then refusal i s!"{d.generic} exceeds the price ceiling"
                  else refusal i s!"{d.generic} without a verified price pointer"
                | _ => needCounter l i d.generic
              | some (.pricedWithdrawal .., _, _) | some (.withdrawGas _, _, _) =>
                needCounter l i d.generic
              | _ => .error (.inl s!"HOST-TYPE: {e}")
      | _, _ => refusal i "unknown libfunc"

private def insertSorted (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: insertSorted i js

private def explore (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (m : PricePath.Plan) (l : Loose) :
    Nat → List Nat → AutomaticSafe.Rows → Except Fault AutomaticSafe.Rows
  | _, [], rows => .ok rows
  | 0, i :: _, _ => refusal i "no fixed point of types"
  | fuel + 1, i :: todo, rows => do
    let some (f, T) := (rows[i]?).join | refusal i "missing row"
    let next ← successors p md paid same m l f i T
    let (todo, rows) ← next.foldlM (init := (todo, rows)) fun (todo, rows) (t, g, U) =>
      match (rows[t]?).join with
      | none => return (insertSorted t todo, rows.setIfInBounds t (some (g, U)))
      | some (h, W) =>
        if h.entry != g.entry then refusal t "shared by two functions"
        else
          let M := merge W U
          if M == W then return (todo, rows)
          else return (insertSorted t todo, rows.setIfInBounds t (some (g, M)))
    explore p md paid same m l fuel todo rows

private def search (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (m : PricePath.Plan) (doors : List SFunc) : Nat → Loose → Except String AutomaticSafe.Rows
  | 0, _ => .error "HOST-TYPE: no signatures fit"
  | fuel + 1, l =>
    let start := doors.foldlM (init := (([] : List Nat), Array.replicate p.stmts.size none)) fun (todo, rows) f =>
      match signature p l f with
      | none => (refusal f.entry "an entry point has a parameter or a result of an unsupported type" :
          Except Fault (List Nat × AutomaticSafe.Rows))
      | some g => .ok (insertSorted f.entry todo,
          rows.setIfInBounds f.entry (some (g, Refine.Env.ofList g.params g.ins)))
    match start.bind fun (todo, rows) => explore p md paid same m l (64 * (p.stmts.size + 1)) todo rows with
    | .ok rows => .ok rows
    | .error (.inl e) => .error e
    | .error (.inr l) => search p md paid same m doors fuel l

/-- A typing table and a price pointer plan checked for all control-flow edges. -/
def Prepared (p : Sierra) (md : Meta) (tab : Table) : Prop :=
  ∃ m, PricePath.checks p md m ∧ (∀ f ∈ p.funcs, m f.entry = none) ∧ Consistent (Marked p md m) tab

/-- A checked table for these entry points and all that they reach. -/
def typeProgram (p : Sierra) (md : Meta) (doors : List SFunc) :
    Except String {tab : Table // Prepared p md tab} :=
  -- Whether the program reads prices is computed once and not at every row.
  let go := fun (paid : Bool) (same : charged p md = paid) => show Except String _ from do
    let ⟨m, verified⟩ := PricePath.plan p md
    -- Two passes can each loosen both sides of every function once.
    -- The retry can also request credit once per statement.
    let fuel := 4 * p.funcs.length + p.stmts.size + 2
    let rows ← search p md paid same m doors fuel { doors := doors.map (·.entry) }
    let ⟨ok⟩ ← consistent p md paid same m rows
    return ⟨look rows, m, verified.1, verified.2, ok⟩
  go (charged p md) rfl

/-! ## An entry point -/

/-- Any cell. -/
private def open_ (s : Shape) (n : Nat) : Bool := s.free && s.size == n

/-- Parameters of an entry point, for any cells and a counter below `2 ^ 64`. -/
def opensWith : Nat → List Shape → Bool
  | n + 1, s :: ss => open_ s 1 && opensWith n ss
  | 0, [g, s, d] => (g == .gas 0 || open_ g 1) && open_ s 1 && open_ d 2
  | _, _ => false

theorem opensWith_valid : ∀ {n : Nat} {ss : List Shape} {bs : List Felt} {g s a b : Felt},
    opensWith n ss = true → bs.length = n → g.val < 2 ^ 64 →
    All (limit - 1) ss (bs.map ([·]) ++ [[g], [s], [a, b]])
  | 0, ss, bs, g, s, a, b, h, len, small => by
    cases List.eq_nil_of_length_eq_zero len
    match ss, h with
    | [x, y, z], h =>
      simp only [opensWith, open_, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hx, hy⟩, hz⟩ := h
      refine .cons ?_ (.cons (Shape.free_valid hy.1 hy.2.symm) (.cons (Shape.free_valid hz.1 hz.2.symm) .nil))
      rcases hx with rfl | hx
      · exact ⟨g, rfl, by simp only [limit]; omega⟩
      · exact Shape.free_valid hx.1 hx.2.symm
  | n + 1, ss, bs, g, s, a, b, h, len, small => by
    match ss, bs, h, len with
    | x :: ss, c :: bs, h, len =>
      simp only [opensWith, open_, Bool.and_eq_true, beq_iff_eq] at h
      exact .cons (Shape.free_valid h.1.1 h.1.2.symm) (opensWith_valid h.2 (Nat.succ.inj len) small)

/-- The table types this entry point. -/
def doorTyped (tab : Table) (f : SFunc) (n : Nat) : Bool :=
  match tab f.entry with
  | none => false
  | some (g, _) =>
    g.entry == f.entry && g.params == f.params.map Prod.fst && opensWith n g.ins &&
      g.outs.all Shape.uniform && g.outs.map Shape.size == List.replicate n 1 ++ [1, 1, 3] &&
      lands tab g.entry g (Refine.Env.ofList g.params g.ins)

private theorem all_lengths {n : Nat} {ss : List Shape} {vs : List Value} (u : ss.all Shape.uniform = true)
    (h : All n ss vs) : vs.map List.length = ss.map Shape.size := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at u
    rw [List.map_cons, List.map_cons, h.length u.1, ih u.2]

/-- **A checked table types an entry point for every input and every reply.** -/
theorem typed_door {tab : Table} (ok : Prepared p md tab) {f : SFunc} {n : Nat}
    (mem : f ∈ p.funcs) (h : doorTyped tab f n = true) : Typed p md f n := by
  intro bs gas system a b len small H here V
  obtain ⟨m, verified, fresh, ok⟩ := ok
  unfold doorTyped at h
  split at h
  · cases h
  · rename_i g _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨entry, params⟩, ins⟩, uniform⟩, sizes⟩, enter⟩ := h
    have safe := ok.sound (n := limit - 1) (by decide) (lands_next enter)
      (opensWith_valid (s := system) (a := a) (b := b) ins len small) H
    rw [entry, params] at safe
    exact ⟨fun bad => safe.1 (PricePath.illTyped verified here bad (PricePath.clear (fresh f mem))),
      fun vs ret => (all_lengths uniform (safe.2 vs
        (PricePath.returns verified here ret (PricePath.clear (fresh f mem))))).trans sizes⟩

end HairyCairoChecker.V1.Starknet
