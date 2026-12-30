import HairyCairoChecker.Starknet.ReplyChain
import HairyCairoChecker.Starknet.ReplyProposal
import HairyCairoChecker.Starknet.Sound

/-!
# Typing under a checked reply chain

At a system call, the counter of the reply retains the slack of the counter
of the request. This rule applies to the guarded program only. `ReplyChain`
supplies the independent proof that the guard preserves actual executions.
Ordinary contract typing and its universal quantification over memories remain
unchanged.
-/

namespace HairyCairoChecker.V1.Starknet.ReplyChain

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (RunContext ExecSem SystemCall syscallFrame)
open HairyCairoChecker.V1.AutomaticSafe (look lands_next branches branches_next)

variable {p : Sierra} {md : Meta} {i : Nat} {T : Refine.Env Shape}

/-- The usual rule remains true when fewer results can be produced. -/
def liftRule {sem : ExecSem} (mark : Bool) (r : RuleUnder (fun _ _ _ => True) sem) :
    RuleUnder (fun _ _ _ => True) (restrict mark sem) where
  inputs := r.inputs
  outputs := r.outputs
  valid n lt vs H _ all :=
    ⟨(r.valid n lt vs H trivial all).1, fun b ys rel => (r.valid n lt vs H trivial all).2 b ys rel.1⟩

/-- Use the ordinary checker at all applicable statements. -/
theorem liftLocal {P : Nat → Option PStmt} {tab : Table} {f : Fun}
    (d : Port) (h : Local P tab i f T) : Local (guarded d P) tab i f T := by
  cases h with
  | ret a b c => exact .ret (by simp [guarded, a]) b c
  | invoke r a b c e => exact .invoke (liftRule (d i).isSome r) (by simp [guarded, a]) b c e
  | call d a b c e f g h => exact .call d (by simp [guarded, a]) b c e f g h

/-- Both branches of a reply have gas below the incoming bound. -/
def guardedCall {K : RunContext → Prop} (op : SystemCall) (a : Nat) :
    SRule (restrict true (within K (syscallFrame op).atRun)) where
  inputs := .gas a :: .cells 1 :: op.inputs.map .cells
  outputs := [.gas a :: .cells 1 :: op.outputs.map .cells, [.gas a, .cells 1, .cells 2]]
  valid n small vs H all := by
    cases all with | cons first rest =>
    obtain ⟨g, rfl, bound⟩ := first
    obtain ⟨pre, post⟩ := (Safe.call op).valid n small _ H (.cons (show [g].length = 1 from rfl) rest)
    refine ⟨fun _ => pre, ?_⟩
    intro b ys rel
    have kept := rel.2 rfl
    obtain ⟨ts, hb, typed⟩ := post b ys rel.1.2
    obtain ⟨_, _, _, _, reply, eq, _, _, _, rfl, rfl⟩ := rel.1.2
    cases eq
    have gas : Shape.Valid n (.gas a) [reply.gas] :=
      ⟨_, rfl, Nat.le_trans (Nat.add_le_add_right kept a) bound⟩
    by_cases flag : reply.flag = 0
    · simp [Safe.call, counted, SystemCall.Reply.branch, flag] at hb
      subst ts
      cases typed with | cons _ tail => exact ⟨_, by simp [SystemCall.Reply.branch, flag], .cons gas tail⟩
    · simp [Safe.call, counted, SystemCall.Reply.branch, flag] at hb
      subst ts
      cases typed with | cons _ tail => exact ⟨_, by simp [SystemCall.Reply.branch, flag], .cons gas tail⟩

private theorem termsAt {H : RunContext} (pricesAt : PriceTable H) :
    ∀ ts : List (Nat × Nat), (∀ t ∈ ts, t.1 ∈ Sierra.Price.slots) → ∀ k,
      Sierra.Price.total H.heap H.priceTable k ts =
        ts.foldl (fun cost item => cost + (Felt.ofNat' (prices.getD item.1 0)).val * item.2) k
  | [], _, _ => rfl
  | t :: ts, slots, k => by
    have inRange : ∀ j ∈ Sierra.Price.slots, j < prices.length := by decide
    have found : Sierra.Price.read H.heap H.priceTable t.1 = Felt.ofNat' (prices.getD t.1 0) := by
      unfold Sierra.Price.read
      rw [pricesAt.2 t.1 (inRange _ (slots t List.mem_cons_self))]
      rfl
    simp only [Sierra.Price.total, List.foldl_cons, found]
    exact termsAt pricesAt ts (fun u mem => slots u (List.mem_cons_of_mem _ mem)) _

/-- The checker uses the same amounts as the program. In particular a refund
of an unused builtin on a loop edge cancels precisely its charge. -/
theorem exactCharge {H : RunContext} (h : PriceTable H) (k : Nat) (counts : List Nat) :
    H.charge k counts = amount k counts := by
  exact termsAt h (Sierra.Price.terms counts) (fun t mem =>
    (List.of_mem_zip (List.mem_filter.mp mem).1).1) k

/-- The entire amount of a successful withdrawal becomes available as slack. -/
def exactWithdrawal {K : RunContext → Prop} {k a : Nat} {counts : List Nat}
    (table : ∀ H, K H → PriceTable H) (small : amount k counts < limit) :
    SRule (within K (Sierra.pricedWithdrawal k counts)) :=
  ruleIn [.cells 1, .gas a] [[.cells 1, .gas (a + amount k counts)], [.cells 1, .gas a]]
    fun n lt vs H here h => by
      obtain ⟨pre, post⟩ := (withdraw (amount k counts) a).valid n lt vs H h
      simp only [Sierra.pricedWithdrawal, exactCharge (table H here)]
      exact ⟨⟨pre, small⟩, post⟩

/-- A priced refund consumes that much credit. -/
def exactRefund {K : RunContext → Prop} {k a : Nat} {counts : List Nat}
    (table : ∀ H, K H → PriceTable H) (covered : amount k counts ≤ a) :
    SRule (within K (Sierra.pricedRefund false k counts)) :=
  ruleIn [.gas a] [[.gas (a - amount k counts)]] fun n lt vs H here h => by
    obtain ⟨pre, post⟩ := (redeposit (amount k counts) a covered).valid n lt vs H h
    refine ⟨by obtain ⟨g, e⟩ := pre; exact ⟨_, e⟩, ?_⟩
    rintro _ _ ⟨rfl, g, e, rfl⟩
    rw [exactCharge (table H here)]
    exact post 0 _ ⟨rfl, g, e, rfl⟩

private def pricedRules (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) :
    (op : Impl) → List Shape → List (SRule (within (Tabled p md) op.sem))
  | .pricedWithdrawal _ k counts, [_, .gas a] =>
    if h : paid = true ∧ amount k counts < limit then
      [exactWithdrawal (a := a) (fun _ here => here (same.trans h.1)) h.2] else []
  | .pricedRefund false _ k counts, [.gas a] =>
    if h : paid = true ∧ amount k counts ≤ a then
      [exactRefund (fun _ here => here (same.trans h.1)) h.2] else []
  | _, _ => []

/-- The System guards plus the price condition of the standard class theorem. -/
def program (p : Sierra) (md : Meta) : Nat → Option PStmt :=
  guarded (port p md) (given (Tabled p md) (strictMeaning p md))

private def systemAt (p : Sierra) (md : Meta) (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Option (PLift (Local (program p md) tab i f T)) :=
  match src : sourceAt p md i with
  | some (.syscallFrame op, args, brs) =>
    match get : T.get args with
    | some (.gas a :: rest) =>
      let r := guardedCall (K := Tabled p md) op a
      if h : deferredAt p md i = none ∧ (port p md i).isSome = true ∧
          subs (.gas a :: rest) r.inputs = true ∧ branches tab f (T.drop args) (branchTargets i brs) r.outputs = true then
        some ⟨.invoke (r.under _) (by
          simp only [program, guarded, given, Automatic.ordinary src h.1 (by simp), Option.map_some,
            PStmt.given, h.2.1]
          rfl) get h.2.2.1 (branches_next h.2.2.2)⟩
      else none
    | _ => none
  | _ => none

private def extraRule (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Option (PLift (Local (program p md) tab i f T)) := do
  if let some h := systemAt p md tab i f T then return h
  let u ← useOf p md i T (pricedRules p md paid same)
  if h : branches tab f (T.drop u.args) u.brs u.rule.outputs then
    return ⟨liftLocal (port p md) (.invoke u.rule u.code u.get u.fits (branches_next h))⟩
  else none

/-- Verify a statement using the price and System rules or the ordinary class rules. -/
def verifyRow (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Except String (PLift (Local (program p md) tab i f T)) :=
  match extraRule p md paid same tab i f T with
  | some proof => .ok proof
  | none => (rowAt p md paid same tab i f T).map fun ⟨h⟩ => ⟨liftLocal (port p md) h⟩

private def verifyRows (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid) (tab : Table) :
    (n : Nat) → Except String (PLift (∀ i < n, ∀ f T, tab i = some (f, T) → Local (program p md) tab i f T))
  | 0 => .ok ⟨by intro i h; cases h⟩
  | n + 1 => do
    let ⟨before⟩ ← verifyRows p md paid same tab n
    match here : tab n with
    | none => return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e
        · exact before i (by omega) f T e⟩
    | some (g, U) =>
      let ⟨ok⟩ ← verifyRow p md paid same tab n g U
      return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e; exact ok
        · exact before i (by omega) f T e⟩

/-- Check every populated row of the proposed table. No correctness assumption
is made about the proposal or about the set of entry points supplied to it. -/
def typeWithChain (p : Sierra) (md : Meta) (doors : List SFunc) :
    Except String {tab : Table // Consistent (program p md) tab} := do
  let rows ← proposeChain p md doors
  let ⟨ok⟩ ← verifyRows p md (charged p md) rfl (look rows) rows.size
  return ⟨look rows, fun i f T e => ok i (by
    unfold look at e
    by_cases h : i < rows.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at e; cases e) f T e⟩

theorem allWidths {n : Nat} {ss : List Shape} {vs : List Sierra.Value}
    (u : ss.all Shape.uniform = true) (h : All n ss vs) : vs.map List.length = ss.map Shape.size := by
  induction h with
  | nil => rfl
  | cons hv _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at u
    rw [List.map_cons, List.map_cons, hv.length u.1, ih u.2]

private def openGas : Shape → Bool
  | .gas k => decide (2 ^ 64 + k ≤ limit)
  | _ => false

#guard openGas (.gas (limit - 2 ^ 64))
#guard !openGas (.gas (limit - 2 ^ 64 + 1))

private def free (s : Shape) (n : Nat) : Bool := s.free && s.size == n

private def opens : Nat → List Shape → Bool
  | n + 1, s :: ss => free s 1 && opens n ss
  | 0, [g, s, d] => (openGas g || free g 1) && free s 1 && free d 2
  | _, _ => false

private theorem opens_valid : ∀ {n : Nat} {ss : List Shape} {bs : List Felt} {g s a b : Felt},
    opens n ss = true → bs.length = n → g.val < 2 ^ 64 →
    All (limit - 1) ss (bs.map ([·]) ++ [[g], [s], [a, b]])
  | 0, ss, bs, g, s, a, b, h, len, small => by
    cases List.eq_nil_of_length_eq_zero len
    match ss, h with
    | [x, y, z], h =>
      simp only [opens, free, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hx, hy⟩, hz⟩ := h
      refine .cons ?_ (.cons (Shape.free_valid hy.1 hy.2.symm) (.cons (Shape.free_valid hz.1 hz.2.symm) .nil))
      rcases hx with hx | hx
      · unfold openGas at hx
        split at hx
        · have := of_decide_eq_true hx
          exact ⟨g, rfl, by omega⟩
        · cases hx
      · exact Shape.free_valid hx.1 hx.2.symm
  | n + 1, ss, bs, g, s, a, b, h, len, small => by
    match ss, bs, h, len with
    | x :: ss, w :: bs, h, len =>
      simp only [opens, free, Bool.and_eq_true, beq_iff_eq] at h
      exact .cons (Shape.free_valid h.1.1 h.1.2.symm) (opens_valid h.2 (Nat.succ.inj len) small)

/-- The checked gas headroom is the difference between the public u64 input
bound and the u128 bound used by the libfunc typing rules. It pays for
credits required by refunds in callees. All other slots keep their ABI checks. -/
def fundedDoor (tab : Table) (f : SFunc) (n : Nat) : Bool :=
  match tab f.entry with
  | none => false
  | some (g, _) =>
    g.entry == f.entry && g.params == f.params.map Prod.fst && opens n g.ins &&
      g.outs.all Shape.uniform && g.outs.map Shape.size == List.replicate n 1 ++ [1, 1, 3] &&
      AutomaticSafe.lands tab g.entry g (Refine.Env.ofList g.params g.ins)

/-- The same static table applies to every memory that passes the independent
reply-chain check, to arbitrary entry gas below 2^64 and to arbitrary calldata.
In particular, the guard does not hide a forbidden input to a withdrawal. -/
theorem typedAt {tab : Table} (ok : Consistent (program p md) tab) {f : SFunc} {n x : Nat}
    (door : fundedDoor tab f n = true) {plan : Array (Option Place)}
    (thread : threadOk p md (port p md) plan = true)
    (slot : bound (f.params.map Prod.fst) (n + 1) = some x)
    (entry : (plan[f.entry]?).join = some ⟨some x, n + 1⟩)
    {m : Sierra.Heap} {system : Felt}
    (total : ∀ i, (m i).isSome) (field : FieldMemory m) (chain : Suffix m system) :
    TypedAt p md f n system m := by
  intro bs gas a b len small offset paid V
  let H : RunContext := ⟨m, offset⟩
  have law := rules (K := Tabled p md) (H := H) thread total field
  have hold : Holds m ⟨some x, n + 1⟩ V := by
    intro y same
    cases same
    refine ⟨system, set_at slot ?_, chain⟩
    simp [← len]
  unfold fundedDoor at door
  split at door
  · cases door
  · rename_i g _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at door
    obtain ⟨⟨⟨⟨⟨start, params⟩, ins⟩, uniform⟩, sizes⟩, enter⟩ := door
    have safe := ok.sound (n := limit - 1) (by decide) (lands_next enter)
      (opens_valid (s := system) (a := a) (b := b) ins len small) H
    rw [start, params] at safe
    refine ⟨fun bad => safe.1 (law.illTyped (bad.given paid) _ entry hold), ?_⟩
    intro vs run
    exact (allWidths uniform (safe.2 vs (law.returns (run.given paid) _ entry hold).1)).trans sizes

end HairyCairoChecker.V1.Starknet.ReplyChain
