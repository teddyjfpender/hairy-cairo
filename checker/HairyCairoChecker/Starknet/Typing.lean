import HairyCairoChecker.SierraCasm.AutomaticSafe
import HairyCairoChecker.Starknet.Given
import HairyCairoChecker.Starknet.Choice
import HairyCairoChecker.Starknet.Class

/-! # Typing of contracts

`AutomaticSafe` types whole programs without system calls. A contract needs three more things.

* Results of a system call are cells without any known range. That holds for every reply, so typing
  needs no host contract. The gas that comes back is such a cell as well.
* `redeposit_gas` accepts a counter without a bound, `withdraw_gas` does not. So a contract that
  withdraws gas after a system call is refused, with the statement and the reason.
* A function may take or return either kind of counter. `propose` finds out which.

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

/-- Any system call: cells in, cells out, on success and on failure. -/
def ask (op : SystemCall) : SRule (Impl.syscallFrame op).sem :=
  counted _ (1 :: 1 :: op.inputs) [1 :: 1 :: op.outputs, [1, 1, 2]] fun H vs h => by
    obtain ⟨g, _, rfl, hg, tail⟩ := lengths_cons h
    obtain ⟨q, args, rfl, hq, widths⟩ := lengths_cons tail
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hg
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hq
    refine ⟨⟨g, q, args, rfl, widths⟩, ?_⟩
    rintro _ _ ⟨_, _, _, _, r, _, _, _, ⟨_, _, len, _⟩, rfl, rfl⟩
    simp only [SystemCall.results, List.map_cons, List.length_cons, List.length_nil, len]
    unfold SystemCall.widths SystemCall.Reply.branch
    split <;> simp_all

/-- `storage_base_address_from_felt252`. -/
def slotOf : SRule (Impl.storageBase).sem := counted _ [1, 1] [[1, 1]] fun _ vs h => by
  obtain ⟨p, _, rfl, hp, h⟩ := lengths_cons h
  obtain ⟨x, rfl, hx⟩ := lengths_one h
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hp
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx
  exact ⟨⟨p, x, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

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

/-- The rules that a contract needs in addition, by the implementation. -/
def hostRules : (op : Impl) → List (SRule op.sem)
  | .syscallFrame op => [ask op]
  | .storageBase => [slotOf]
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
  /-- The rule. -/
  rule : SRule sem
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
        (AutomaticSafe.first ss (rules op ss)).map fun ⟨r, fits⟩ =>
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

/-- Check one row: with the rules of `AutomaticSafe`, or with one of the rules above. -/
def rowAt (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (tab : Table) (i : Nat) (f : Fun)
    (T : Refine.Env Shape) : Except String (PLift (Local (given (Here p md) (strictMeaning p md)) tab i f T)) :=
  match localAt p md tab i f T with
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

private def rowsBelow (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (tab : Table) : (n : Nat) →
    Except String (PLift (∀ i < n, ∀ f T, tab i = some (f, T) → Local (given (Here p md) (strictMeaning p md)) tab i f T))
  | 0 => .ok ⟨by intro i h; cases h⟩
  | n + 1 => do
    let ⟨before⟩ ← rowsBelow p md paid same tab n
    match here : tab n with
    | none => return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e
        · exact before i (by omega) f T e⟩
    | some (g, U) =>
      let ⟨ok⟩ ← rowAt p md paid same tab n g U
      return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e; exact ok
        · exact before i (by omega) f T e⟩

/-- Check every row of a table from any source. -/
def consistent (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (tab : AutomaticSafe.Rows) :
    Except String (PLift (Consistent (given (Here p md) (strictMeaning p md)) (look tab))) := do
  let ⟨all⟩ ← rowsBelow p md paid same (look tab) tab.size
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

private def loosen (yes : Bool) (ss : List Shape) : List Shape :=
  if yes then ss.map fun | .gas _ => .cells 1 | s => s else ss

private def signature (p : Sierra) (l : Loose) (f : SFunc) : Option Fun := do
  return ⟨f.entry, f.params.map (·.1), loosen (l.takes.contains f.entry) (← AutomaticSafe.inputs p f unbounded),
    loosen (l.gives.contains f.entry) (← AutomaticSafe.outputs p f unbounded)⟩

/-- A final refusal, or a better guess for the signatures. -/
private abbrev Fault := String ⊕ Loose

private def refusal {α : Type} (i : Nat) (why : String) : Except Fault α :=
  .error (.inl s!"HOST-TYPE: statement {i}: {why}")

private def words (ss : List Shape) : String :=
  "; ".intercalate (ss.map fun s => match s with
    | .gas a => s!"counter with {a} to spare" | .cells n => s!"{n} raw" | s => s!"{s.size} typed")

/-- Rows that must exist after this one. -/
private def successors (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (l : Loose) (f : Fun) (i : Nat) (T : Refine.Env Shape) :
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
      | some _, some d =>
        match rawUse p md i T with
        | some u => .ok (next u.args u.brs u.rule.outputs)
        | none =>
        match AutomaticSafe.useAt p md i T d hsrc with
        | .ok u => .ok (next u.args u.brs u.rule.outputs)
        | .error e =>
          match hostUse p md paid same i T with
          | some u => .ok (next u.args u.brs u.rule.outputs)
          | none =>
            match (sourceAt p md i).map (·.1) with
            | some (Impl.withdrawGasAll ..) => refusal i s!"{d.generic} with a price table as an argument"
            | some (Impl.pricedWithdrawal ..) | some (Impl.withdrawGas _) =>
              refusal i s!"{d.generic} on a counter that has no known bound"
            | _ => .error (.inl s!"HOST-TYPE: {e}")
      | _, _ => refusal i "unknown libfunc"

private def insertSorted (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: insertSorted i js

private def explore (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (l : Loose) :
    Nat → List Nat → AutomaticSafe.Rows → Except Fault AutomaticSafe.Rows
  | _, [], rows => .ok rows
  | 0, i :: _, _ => refusal i "no fixed point of types"
  | fuel + 1, i :: todo, rows => do
    let some (f, T) := (rows[i]?).join | refusal i "missing row"
    let next ← successors p md paid same l f i T
    let (todo, rows) ← next.foldlM (init := (todo, rows)) fun (todo, rows) (t, g, U) =>
      match (rows[t]?).join with
      | none => return (insertSorted t todo, rows.setIfInBounds t (some (g, U)))
      | some (h, W) =>
        if h.entry != g.entry then refusal t "shared by two functions"
        else
          let M := merge W U
          if M == W then return (todo, rows)
          else return (insertSorted t todo, rows.setIfInBounds t (some (g, M)))
    explore p md paid same l fuel todo rows

private def search (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (doors : List SFunc) : Nat → Loose → Except String AutomaticSafe.Rows
  | 0, _ => .error "HOST-TYPE: no signatures fit"
  | fuel + 1, l =>
    let start := doors.foldlM (init := (([] : List Nat), Array.replicate p.stmts.size none)) fun (todo, rows) f =>
      match signature p l f with
      | none => (refusal f.entry "an entry point has a parameter or a result of an unsupported type" :
          Except Fault (List Nat × AutomaticSafe.Rows))
      | some g => .ok (insertSorted f.entry todo,
          rows.setIfInBounds f.entry (some (g, Refine.Env.ofList g.params g.ins)))
    match start.bind fun (todo, rows) => explore p md paid same l (64 * (p.stmts.size + 1)) todo rows with
    | .ok rows => .ok rows
    | .error (.inl e) => .error e
    | .error (.inr l) => search p md paid same doors fuel l

/-- A checked table for these entry points and all that they reach. -/
def typeProgram (p : Sierra) (md : Meta) (doors : List SFunc) :
    Except String {tab : Table // Consistent (given (Tabled p md) (strictMeaning p md)) tab} :=
  -- Whether the program reads prices is computed once and not at every row.
  let go := fun (paid : Bool) (same : charged p md = paid) => show Except String _ from do
    let rows ← search p md paid same doors (2 * p.funcs.length + 1) {}
    let ⟨ok⟩ ← consistent p md paid same rows
    return ⟨look rows, ok⟩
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
theorem typed_door {tab : Table} (ok : Consistent (given (Tabled p md) (strictMeaning p md)) tab) {f : SFunc} {n : Nat}
    (h : doorTyped tab f n = true) : Typed p md f n := by
  intro bs gas system a b len small H here V
  unfold doorTyped at h
  split at h
  · cases h
  · rename_i g _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨entry, params⟩, ins⟩, uniform⟩, sizes⟩, enter⟩ := h
    have safe := ok.sound (n := limit - 1) (by decide) (lands_next enter)
      (opensWith_valid (s := system) (a := a) (b := b) ins len small) H
    rw [entry, params] at safe
    exact ⟨fun bad => safe.1 (bad.given here), fun vs ret => (all_lengths uniform (safe.2 vs (ret.given here))).trans sizes⟩

end HairyCairoChecker.V1.Starknet
