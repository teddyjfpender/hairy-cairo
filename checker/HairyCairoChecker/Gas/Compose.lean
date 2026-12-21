import HairyCairoChecker.Math.Redeposit
import HairyCairoSpec.Gas.Deltas

/-! # Whole-program gas composition

`Math.Redeposit` and `Math.GasRead` prove what one gas statement does, and leave the
`gas_metadata` premise open: nothing ties the charges at the different statements together into
a whole execution. This module discharges it for whole programs with the ledger of
`HairyCairoSpec.Gas.Ledger`.

The checker computes, independently of the certificate, which variable owns the gas counter at
every statement reachable from a function entry (`propagate`) and then *decides* the local
conditions of the ledger at every such statement, against

* the Sierra meaning `strictMeaning p md` (the relation every whole-program theorem uses),
* the solver's graph and its solution, retained by `Math.Redeposit.Pricing` (`funded` holds
  for them by `Gas.solve_funded`).

The decided conditions imply `Gas.Sound` (`Composed.sound`), so `Gas.Sound.costed` and
`Gas.Sound.reach` apply. `Composed.discharges` states the result per function entry: on every
finite prefix the counter at each `gas_metadata` site has headroom (a refund cannot wrap, a
withdrawal's typing precondition holds), and on every returning execution the returned counter
plus the modelled cost does not exceed the entry counter plus the entry wallet. The precondition
is the entry bound `counter + wallet(entry) < 2^64`, satisfiable because every entry wallet is
checked to be below `2^64`.

Only constant-priced gas libfuncs are accepted (`withdraw_gas`, `redeposit_gas`,
`get_unspent_gas`, `get_available_gas`) and the moves `store_temp`, `rename`, `store_local`.
Runtime-priced charges, `withdraw_gas_all`, gas reserves, syscalls and dictionary squashes that
consume the counter are refused, as are calls to functions with more than one gas parameter.
The relation between these amounts and the machine's actual branch costs (OBL-LF-COST) is not
part of this theorem; `Gas.Tariff` decides it separately, and a receipt needs both.
-/

namespace HairyCairoChecker.Gas.Compose

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Gas (BCost GStmt Layout Delta level outLevel Costed Sound)
open HairyCairoChecker.V1

/-! ## Data -/

/-- The role of a statement in the composition. -/
inductive Slot where
  /-- Not reached from any function entry. -/
  | out
  /-- In a function without gas. -/
  | gasless
  /-- In a gas function; the variable owning the counter. -/
  | gas (x : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The constant of a branch cost. -/
def base : BCost → Int
  | .regular c | .call _ c _ | .align c | .withdraw _ c | .redeposit c | .unspent c => c

/-- Calls and coupon refunds. -/
def isCall : BCost → Bool
  | .call .. => true
  | _ => false

/-- Branches that move no funds between the counter and the wallet. -/
def zeroTransfer : BCost → Bool
  | .withdraw true _ | .redeposit _ | .call .. => false
  | _ => true

/-- The slots an implementation moves the counter between, if it may. -/
def moveOf : Impl → Option (Nat × Nat)
  | .rename | .storeTemp | .dup | .redepositGas _ | .unspentGas _ => some (0, 0)
  | .storeLocal => some (1, 0)
  | .withdrawGas _ => some (1, 1)
  | _ => none

/-- The two branches of a constant withdrawal: success transfers the amount. -/
def withdrawFits (n : Nat) (amount : Int) : Nat → BCost → Bool
  | 0, .withdraw true _ => amount == n
  | 1, .withdraw false _ => true
  | _, _ => false

/-- A constant refund transfers the amount back. -/
def redepositFits (n : Nat) (amount : Int) : BCost → Bool
  | .redeposit _ => amount == n
  | _ => false

/-- The solver's branch kind agrees with the implementation and the transferred amount. -/
def kindFits (impl : Impl) (amount : Int) (b : Nat) (k : BCost) : Bool :=
  match impl with
  | .withdrawGas n => withdrawFits n amount b k
  | .redepositGas n => redepositFits n amount k
  | _ => zeroTransfer k

/-- The owner at a statement. -/
def ownerOf (own : Array Slot) (i : Nat) : Option Nat :=
  match own[i]? with
  | some (.gas x) => some x
  | _ => none

/-- Statements of the domain. -/
def inDom (own : Array Slot) (i : Nat) : Bool :=
  match own[i]? with
  | some .gasless | some (.gas _) => true
  | _ => false

/-- The ledger fee: the branch constant, plus the callee's wallet for a call. -/
def feeOf (G : Array GStmt) (w : Nat → Int) (i b : Nat) : Int :=
  match G[i]? with
  | some (some bs) =>
    match bs[b]? with
    | some (_, .call _ c _) => c
    | some (_, k) => HairyCairoSpec.Gas.fee w k
    | none => 0
  | _ => 0

/-- The ledger view of the checked program. -/
def layout (p : V1.Sierra) (md : Meta) (G : Array GStmt) (w : Nat → Int) (own : Array Slot)
    (rp : Array (Option Nat)) : Layout where
  P := strictMeaning p md
  dom i := inDom own i = true
  w := w
  fee := feeOf G w
  owner := ownerOf own
  retPos i := (rp[i]?).join

/-! ## Decided local conditions -/

section Checks

variable (p : V1.Sierra) (md : Meta) (G : Array GStmt) (w amt : Nat → Int) (own : Array Slot)
  (rp : Array (Option Nat))

/-- The owner after branch `b` when it is an argument: it moves through a gas implementation. -/
def MoveOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) (x : Nat) : Prop :=
  match sourceAt p md i with
  | some (impl, _, _) =>
    match moveOf impl with
    | some (a, o) =>
      args[a]? = some x ∧ kindFits impl (amt i) b k = true ∧
        match xs[o]? with
        | some y => (∀ j, j < xs.length → xs[j]? = some y → j = o) ∧ ownerOf own t = some y
        | none => False
    | none => False
  | none => False

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) (x : Nat) :
    Decidable (MoveOk p md amt own i args b t xs k x) := by
  unfold MoveOk
  split
  · split
    · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- How the owner continues on one branch. -/
def OwnerOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) : Prop :=
  match ownerOf own i with
  | none => ownerOf own t = none ∧ zeroTransfer k = true
  | some x =>
    if x ∈ args then MoveOk p md amt own i args b t xs k x
    else x ∉ xs ∧ ownerOf own t = some x ∧ zeroTransfer k = true

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (k : BCost) :
    Decidable (OwnerOk p md amt own i args b t xs k) := by
  unfold OwnerOk
  split
  · infer_instance
  · split <;> infer_instance

/-- One branch of an invocation against one branch of the solver's graph. -/
def BranchOk (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (t' : Nat) (k : BCost) :
    Prop :=
  t' = t ∧ isCall k = false ∧ 0 ≤ base k ∧ inDom own t = true ∧ (rp[t]?).join = (rp[i]?).join ∧
    OwnerOk p md amt own i args b t xs k

instance (i : Nat) (args : List Nat) (b t : Nat) (xs : List Nat) (t' : Nat) (k : BCost) :
    Decidable (BranchOk p md amt own rp i args b t xs t' k) := by
  unfold BranchOk; infer_instance

/-- Branch `b` of an invocation. -/
def BranchAt (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (bs : List (Nat × BCost))
    (b : Nat) : Prop :=
  match brs[b]?, bs[b]? with
  | some (t, xs), some (t', k) => BranchOk p md amt own rp i args b t xs t' k
  | _, _ => False

instance (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (bs : List (Nat × BCost))
    (b : Nat) : Decidable (BranchAt p md amt own rp i args brs bs b) := by
  unfold BranchAt; split <;> infer_instance

/-- The owner across a call. -/
def PassOk (i e : Nat) (ps args xs : List Nat) : Prop :=
  match ownerOf own i, ownerOf own e with
  | none, none => ownerOf own (i + 1) = none
  | some x, none => x ∉ args ∧ x ∉ xs ∧ ownerOf own (i + 1) = some x
  | some x, some z =>
    args[args.idxOf x]? = some x ∧ ps[args.idxOf x]? = some z ∧
      (∀ j, j < ps.length → ps[j]? = some z → j = args.idxOf x) ∧
      match (rp[e]?).join with
      | some o =>
        match xs[o]? with
        | some y => (∀ j, j < xs.length → xs[j]? = some y → j = o) ∧ ownerOf own (i + 1) = some y
        | none => False
      | none => False
  | none, some _ => False

instance (i e : Nat) (ps args xs : List Nat) : Decidable (PassOk own rp i e ps args xs) := by
  unfold PassOk
  split
  · infer_instance
  · infer_instance
  · split
    · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- The returned values carry the owner in the function's gas slot. -/
def RetCheck (i : Nat) (args : List Nat) : Prop :=
  match ownerOf own i with
  | none => True
  | some x =>
    match (rp[i]?).join with
    | some o => args[o]? = some x
    | none => False

instance (i : Nat) (args : List Nat) : Decidable (RetCheck own rp i args) := by
  unfold RetCheck; split
  · infer_instance
  · split <;> infer_instance

/-- An invocation against the solver's row. -/
def InvokeCheck (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) : Prop :=
  match G[i]? with
  | some (some bs) => bs.length = brs.length ∧ ∀ b, b < brs.length → BranchAt p md amt own rp i args brs bs b
  | _ => False

instance (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) :
    Decidable (InvokeCheck p md G amt own rp i args brs) := by
  unfold InvokeCheck; split <;> infer_instance

/-- A call against the solver's row. -/
def CallCheck (i e : Nat) (ps args xs : List Nat) : Prop :=
  match G[i]? with
  | some (some [(t', .call e' c false)]) =>
    t' = i + 1 ∧ e' = e ∧ e < G.size ∧ 0 ≤ c ∧ inDom own e = true ∧ inDom own (i + 1) = true ∧
      (rp[i + 1]?).join = (rp[i]?).join ∧ PassOk own rp i e ps args xs
  | _ => False

instance (i e : Nat) (ps args xs : List Nat) : Decidable (CallCheck G own rp i e ps args xs) := by
  unfold CallCheck; split <;> infer_instance

/-- **The decided local condition at statement `i`.** -/
def StmtOk (i : Nat) : Prop :=
  match strictMeaning p md i with
  | some (.ret args) => G[i]? = some none ∧ RetCheck own rp i args
  | some (.invoke _ args brs) => InvokeCheck p md G amt own rp i args brs
  | some (.call e ps args xs) => CallCheck G own rp i e ps args xs
  | none => False

instance (i : Nat) : Decidable (StmtOk p md G amt own rp i) := by
  unfold StmtOk; split <;> infer_instance

/-- Every statement of the domain. -/
def AllOk : Prop := ∀ i, i < G.size → inDom own i = true → StmtOk p md G amt own rp i

instance : Decidable (AllOk p md G amt own rp) := by unfold AllOk; infer_instance

/-- The kind of a `gas_metadata` site: a constant gas libfunc whose amount fits the wallet. -/
def SiteKind (j : Nat) : Prop :=
  match sourceAt p md j with
  | some (.withdrawGas _, _, _) => True
  | some (.redepositGas k, _, _) => (k : Int) ≤ w j
  | some (.unspentGas k, _, _) => (k : Int) ≤ w j
  | _ => False

instance (j : Nat) : Decidable (SiteKind p md w j) := by
  unfold SiteKind; split <;> infer_instance

/-- A `gas_metadata` site: a constant gas libfunc on the owner, whose amount fits the wallet. -/
def SiteOk (j : Nat) : Prop :=
  inDom own j = true ∧ (ownerOf own j).isSome = true ∧ SiteKind p md w j

instance (j : Nat) : Decidable (SiteOk p md w own j) := by
  unfold SiteOk; infer_instance

/-- The owner at an entry is the function's unique gas parameter, or it has none. -/
def EntryOwner (f : SFunc) : Prop :=
  match ownerOf own f.entry, Automatic.gasId p with
  | some x, some ty => f.params.filter (·.2 == ty) = [(x, ty)] ∧ f.rets.count ty = 1 ∧
      (rp[f.entry]?).join = some (f.rets.idxOf ty)
  | none, some ty => f.params.filter (·.2 == ty) = [] ∧ f.rets.count ty = 0
  | none, none => True
  | some _, none => False

instance (f : SFunc) : Decidable (EntryOwner p own rp f) := by
  unfold EntryOwner; split <;> infer_instance

/-- A function entry: in the domain, with a satisfiable entry bound and the owner its unique
gas parameter (or no gas parameter at all). -/
def EntryOk (f : SFunc) : Prop :=
  inDom own f.entry = true ∧ w f.entry < 2^64 ∧ EntryOwner p own rp f

instance (f : SFunc) : Decidable (EntryOk p w own rp f) := by
  unfold EntryOk; infer_instance

end Checks

/-! ## The receipt -/

/-- The decided composition, bound to the solver's actual graph and solution. -/
structure Composed (p : V1.Sierra) (md : Meta) (r : Report) where
  /-- The pricing receipt whose graph and solution are checked. -/
  pricing : Math.Redeposit.Pricing p md
  /-- The role of every statement. -/
  own : Array Slot
  /-- The gas slot among the enclosing function's returned values. -/
  rp : Array (Option Nat)
  /-- One role per statement of the graph. -/
  size : own.size = pricing.settlement.graph.size
  /-- The local conditions hold at every statement of the domain. -/
  stmts : AllOk p md pricing.settlement.graph pricing.settlement.solution.amount own rp
  /-- Every `gas_metadata` obligation is a covered constant gas site. -/
  sites : ∀ x ∈ r.uses, x.2 = .gas_metadata →
    SiteOk p md pricing.settlement.solution.reserve own x.1
  /-- Every function entry is covered. -/
  entries : ∀ f ∈ p.funcs, EntryOk p pricing.settlement.solution.reserve own rp f

namespace Composed

variable {p : V1.Sierra} {md : Meta} {r : Report}

/-- The solver's graph. -/
abbrev graph (c : Composed p md r) : Array GStmt := c.pricing.settlement.graph
/-- The solved wallet. -/
abbrev w (c : Composed p md r) : Nat → Int := c.pricing.settlement.solution.reserve
/-- The solved transfer amounts. -/
abbrev amt (c : Composed p md r) : Nat → Int := c.pricing.settlement.solution.amount
/-- The ledger view. -/
abbrev L (c : Composed p md r) : Layout := layout p md c.graph c.w c.own c.rp

theorem funded (c : Composed p md r) : HairyCairoSpec.Gas.funded c.graph c.w c.amt = true :=
  HairyCairoChecker.Gas.solve_funded c.pricing.settlement.solved

end Composed

/-! ## Soundness of the decided conditions -/

section Proofs

variable {p : V1.Sierra} {md : Meta}

theorem plain_of_move {impl : Impl} {a o : Nat} (h : moveOf impl = some (a, o)) :
    impl ≠ .mulWitness ∧ impl ≠ .wordWitness ∧ impl ≠ .doubleDiv ∧ impl ≠ .quadDiv ∧
      impl ≠ .inverse := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp [moveOf] at h)

/-- At a gas-moving implementation the strict meaning is the implementation's relation. -/
theorem strict_of_move {i : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch} {a o : Nat}
    (h : sourceAt p md i = some (impl, args, brs)) (mv : moveOf impl = some (a, o)) :
    strictMeaning p md i = some (.invoke impl.sem args (branchTargets i brs)) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := plain_of_move mv
  have hm := meaning_of_sourceAt h
  have hd : deferredAt p md i = none := by
    unfold deferredAt; rw [h]; split <;> simp_all
  have hw : withInversion p md i = meaning p md i := by
    unfold withInversion; rw [h]; split <;> simp_all
  have he : exportsAt p md i = false := by
    unfold exportsAt; rw [h]; split <;> simp_all
  simp only [strictMeaning, he, arithmeticMeaning, hd, hw, hm, Bool.false_eq_true, ↓reduceIte]

theorem inDom_lt {own : Array Slot} {i : Nat} (h : inDom own i = true) : i < own.size := by
  unfold inDom at h
  split at h
  · rename_i hs; exact (Array.getElem?_eq_some_iff.mp hs).choose
  · rename_i hs; exact (Array.getElem?_eq_some_iff.mp hs).choose
  · cases h

theorem feeOf_of {G : Array GStmt} {w : Nat → Int} {i b t : Nat} {bs : List (Nat × BCost)}
    {k : BCost} (row : G[i]? = some (some bs)) (hb : bs[b]? = some (t, k)) (nc : isCall k = false) :
    feeOf G w i b = base k := by
  unfold feeOf
  rw [row]
  simp only [hb]
  cases k <;> simp_all [isCall, base, HairyCairoSpec.Gas.fee]

theorem net_zero {w amt : Nat → Int} {i t : Nat} {k : BCost} (z : zeroTransfer k = true) :
    HairyCairoSpec.Gas.net w amt (i, t, k) = base k := by
  cases k with
  | withdraw ok c => cases ok <;> simp_all [zeroTransfer, base, HairyCairoSpec.Gas.net,
      HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer]
  | _ => simp_all [zeroTransfer, base, HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee,
      HairyCairoSpec.Gas.transfer]

/-- The relation of a gas-moving implementation moves the counter as the solved graph allows. -/
theorem delta_of_impl {impl : Impl} {a o b t : Nat} {k : BCost} {w amt : Nat → Int} {i : Nat}
    (mv : moveOf impl = some (a, o)) (fits : kindFits impl (amt i) b k = true)
    (priced : HairyCairoSpec.Gas.priced w amt i (t, k) = true)
    (edge : HairyCairoSpec.Gas.net w amt (i, t, k) + w t ≤ w i) (pos : 0 ≤ base k) (wt : 0 ≤ w t) :
    Delta impl.sem b a o (w i) (w t) (base k) := by
  have copy : zeroTransfer k = true → base k + w t ≤ w i := fun z => by
    rw [net_zero z] at edge; exact edge
  unfold moveOf at mv
  split at mv
  · cases mv; exact HairyCairoSpec.Gas.copies_identity.delta (copy (by simpa [kindFits] using fits))
  · cases mv; exact HairyCairoSpec.Gas.copies_identity.delta (copy (by simpa [kindFits] using fits))
  · cases mv; exact HairyCairoSpec.Gas.copies_duplicate.delta (copy (by simpa [kindFits] using fits))
  · rename_i n
    cases mv
    simp only [kindFits] at fits
    unfold redepositFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base] at pos ⊢
      exact HairyCairoSpec.Gas.delta_redeposit (k := n) (wi := w i) (wt := w t) (c := c)
        (by omega) (by omega)
    · contradiction
  · rename_i n
    cases mv
    exact (HairyCairoSpec.Gas.copies_unspent n).delta (copy (by simpa [kindFits] using fits))
  · cases mv
    exact HairyCairoSpec.Gas.copies_storeLocal.delta (copy (by simpa [kindFits] using fits))
  · rename_i n
    cases mv
    simp only [kindFits] at fits
    unfold withdrawFits at fits
    split at fits
    · rename_i c
      simp only [beq_iff_eq] at fits
      simp only [HairyCairoSpec.Gas.priced, HairyCairoSpec.Gas.fee, fits, beq_iff_eq] at priced
      simp only [base]
      exact HairyCairoSpec.Gas.delta_withdraw_ok (k := n) (wi := w i) (wt := w t) (c := c) (by omega)
    · rename_i c
      simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer] at edge
      simp only [base]
      exact HairyCairoSpec.Gas.delta_withdraw_fail (k := n) (wi := w i) (wt := w t) (c := c) (by omega)
    · contradiction
  · cases mv

end Proofs

namespace Composed

variable {p : V1.Sierra} {md : Meta} {r : Report}

/-- **The decided conditions are the ledger's local conditions.** -/
theorem sound (c : Composed p md r) : Sound c.L := by
  have F := c.funded
  have stmtAt : ∀ {i}, inDom c.own i = true → StmtOk p md c.graph c.amt c.own c.rp i := fun d =>
    c.stmts _ (c.size ▸ inDom_lt d) d
  have wAt : ∀ {i}, inDom c.own i = true → 0 ≤ c.w i := fun d =>
    HairyCairoSpec.Gas.funded.statement F (c.size ▸ inDom_lt d)
  refine ⟨?_, ?_, ?_⟩
  · -- invocations
    intro i sem args brs dom hp b t xs br
    have ok := stmtAt dom
    simp only [layout] at hp
    simp only [StmtOk, hp] at ok
    unfold InvokeCheck at ok
    split at ok
    case h_2 => exact ok.elim
    rename_i bs row
    obtain ⟨len, all⟩ := ok
    have bl : b < brs.length := (List.getElem?_eq_some_iff.mp br).choose
    have at_b := all b bl
    unfold BranchAt at at_b
    rw [br] at at_b
    obtain ⟨⟨t', k⟩, hb⟩ : ∃ q, bs[b]? = some q :=
      ⟨_, List.getElem?_eq_getElem (len ▸ bl)⟩
    rw [hb] at at_b
    obtain ⟨rfl, nc, pos, dt, rpEq, owner⟩ := at_b
    have hi : i < c.graph.size := c.size ▸ inDom_lt dom
    obtain ⟨priced, edge⟩ := HairyCairoSpec.Gas.funded.edge F hi row (List.mem_of_getElem? hb)
    have fee : c.L.fee i b = base k := feeOf_of row hb nc
    have hw : ∀ j, c.L.w j = c.w j := fun _ => rfl
    have ho' : ∀ j, c.L.owner j = ownerOf c.own j := fun _ => rfl
    refine ⟨dt, ?_, wAt dt, rpEq, ?_⟩
    · rw [fee]; exact pos
    · unfold HairyCairoSpec.Gas.Moves
      simp only [fee, hw, ho']
      unfold OwnerOk at owner
      split
      · rename_i ho
        rw [ho] at owner
        obtain ⟨ht, z⟩ := owner
        rw [net_zero z] at edge
        exact ⟨ht, edge⟩
      · rename_i x ho
        rw [ho] at owner
        simp only at owner
        split at owner
        · rename_i mem
          right
          unfold MoveOk at owner
          split at owner
          case h_2 => exact owner.elim
          rename_i impl args' sbrs src
          split at owner
          case h_2 => exact owner.elim
          rename_i a o mv
          obtain ⟨at_a, fits, rest⟩ := owner
          split at rest
          case h_2 => exact rest.elim
          rename_i y at_o
          obtain ⟨only, ht⟩ := rest
          have strict := strict_of_move src mv
          rw [hp] at strict
          simp only [Option.some.injEq, PStmt.invoke.injEq] at strict
          obtain ⟨rfl, -, -⟩ := strict
          refine ⟨a, o, y, at_a, at_o, fun j hj => only j
            (List.getElem?_eq_some_iff.mp hj).choose hj, ht, ?_⟩
          exact delta_of_impl mv fits priced edge pos (wAt dt)
        · rename_i mem
          obtain ⟨nx, ht, z⟩ := owner
          rw [net_zero z] at edge
          exact Or.inl ⟨mem, nx, ht, edge⟩
  · -- calls
    intro i e ps args xs dom hp
    have ok := stmtAt dom
    simp only [layout] at hp
    simp only [StmtOk, hp] at ok
    unfold CallCheck at ok
    split at ok
    case h_2 => exact ok.elim
    rename_i t' e' cst row
    obtain ⟨ht', he', elt, cpos, de, dn, rpEq, pass⟩ := ok
    subst t'
    subst e'
    have hi : i < c.graph.size := c.size ▸ inDom_lt dom
    obtain ⟨-, edge⟩ := HairyCairoSpec.Gas.funded.edge F hi row (List.mem_singleton_self _)
    simp only [HairyCairoSpec.Gas.net, HairyCairoSpec.Gas.fee, HairyCairoSpec.Gas.transfer,
      Bool.false_eq_true, ↓reduceIte] at edge
    have fee : c.L.fee i 0 = cst := by
      show feeOf c.graph c.w i 0 = cst
      unfold feeOf; rw [row]; rfl
    have hw : ∀ j, c.L.w j = c.w j := fun _ => rfl
    have ho' : ∀ j, c.L.owner j = ownerOf c.own j := fun _ => rfl
    refine ⟨de, dn, ?_, HairyCairoSpec.Gas.funded.statement F elt, wAt dn, rpEq, ?_, ?_⟩
    · rw [fee]; exact cpos
    · rw [fee, hw, hw, hw]; omega
    · unfold HairyCairoSpec.Gas.Passes
      unfold PassOk at pass
      simp only [ho']
      split
      · rename_i hi he; rw [hi, he] at pass; exact pass
      · rename_i x hi he; rw [hi, he] at pass; exact pass
      · rename_i x z hi he
        rw [hi, he] at pass
        obtain ⟨at_a, at_p, onlyP, rest⟩ := pass
        split at rest
        case h_2 => exact rest.elim
        rename_i o hro
        split at rest
        case h_2 => exact rest.elim
        rename_i y at_o
        obtain ⟨onlyX, ht⟩ := rest
        exact ⟨args.idxOf x, o, y, at_a, at_p,
          fun j hj => onlyP j (List.getElem?_eq_some_iff.mp hj).choose hj, hro, at_o,
          fun j hj => onlyX j (List.getElem?_eq_some_iff.mp hj).choose hj, ht⟩
      · rename_i z hi he; rw [hi, he] at pass; exact pass
  · -- returns
    intro i args dom hp
    have ok := stmtAt dom
    simp only [layout] at hp
    simp only [StmtOk, hp] at ok
    obtain ⟨-, ret⟩ := ok
    unfold RetCheck at ret
    unfold HairyCairoSpec.Gas.RetOk
    show match ownerOf c.own i with
      | none => True
      | some x => ∃ o, (c.rp[i]?).join = some o ∧ args[o]? = some x
    split
    · trivial
    · rename_i x ho
      rw [ho] at ret
      simp only at ret
      split at ret
      · rename_i o hro; exact ⟨o, hro, ret⟩
      · exact ret.elim

/-- What a reachable `gas_metadata` site satisfies. -/
def SiteSafe (p : V1.Sierra) (md : Meta) (w : Nat → Int) (owner : Nat → Option Nat) (j : Nat)
    (W : Env Value) : Prop :=
  ∃ x, ∃ g : Felt, owner j = some x ∧ W.find? x = some [g] ∧ (g.val : Int) + w j < 2^64 ∧
    match sourceAt p md j with
    | some (.withdrawGas _, _, _) => g.val < 2^128
    | some (.redepositGas k, _, _) =>
      HairyCairoSpec.Math.Redeposit.Admits k g.val ∧ (g + Felt.ofNat' k).val = g.val + k
    | some (.unspentGas k, _, _) => g.val + k < 2^64
    | _ => False

/-- **Whole-program discharge of `gas_metadata`.** For every function of the program, every
execution started at its entry with counter `g0` and `g0 + wallet(entry) < 2^64`:

1. every finite prefix that reaches a statement carrying a `gas_metadata` obligation reaches it
   with the owner holding a counter `g` with `g + wallet < 2^64`; there a refund does not wrap
   (`g + k < 2^64` and the field sum is the integer sum), an unspent reading fits, and a
   withdrawal's typing precondition `g < 2^128` holds;
2. every returning execution, with its modelled cost `s ≥ 0` (the sum of the solver's fees of
   every branch taken, callees included), returns a counter `out` with
   `out + s ≤ g0 + wallet(entry)`. -/
theorem discharges (c : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {V : Env Value} {g0 : Int} (lv : level c.L f.entry V = some g0)
    (budget : g0 + c.w f.entry < 2^64) :
    (∀ j W, (j, ProofScope.gas_metadata) ∈ r.uses → Prefix (strictMeaning p md) H f.entry V j W →
      SiteSafe p md c.w (ownerOf c.own) j W) ∧
    (∀ vs, Returns (strictMeaning p md) H f.entry V vs →
      ∃ s, Costed c.L H f.entry V vs s ∧ 0 ≤ s ∧
        ∃ out, outLevel c.L f.entry vs = some out ∧ 0 ≤ out ∧ out + s ≤ g0 + c.w f.entry) := by
  have S := c.sound
  have entry := c.entries f hf
  have dom : c.L.dom f.entry := entry.1
  have we : 0 ≤ c.w f.entry :=
    HairyCairoSpec.Gas.funded.statement c.funded (c.size ▸ inDom_lt entry.1)
  refine ⟨fun j W use pf => ?_, fun vs ret => S.returns ret dom lv budget we⟩
  obtain ⟨dj, wj, g', lj, gpos, bound⟩ := S.reach pf dom lv budget we
  have hw : ∀ j, c.L.w j = c.w j := fun _ => rfl
  simp only [hw] at bound wj
  have site := c.sites (j, .gas_metadata) use rfl
  simp only at site
  obtain ⟨_, owned, kind⟩ := site
  unfold SiteKind at kind
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp owned
  obtain ⟨cell, hc, rfl⟩ := (HairyCairoSpec.Gas.level_some (L := c.L) hx).mp lj
  have room : (cell.val : Int) + c.w j < 2^64 := by omega
  refine ⟨x, cell, hx, hc, room, ?_⟩
  split at kind
  next => omega
  next k _ _ _ =>
    have fit : (k : Int) ≤ c.w j := kind
    have admits : HairyCairoSpec.Math.Redeposit.Admits k cell.val := by
      unfold HairyCairoSpec.Math.Redeposit.Admits; omega
    exact ⟨admits, (HairyCairoSpec.Refine.MathRedeposit.no_wrap admits).1⟩
  next k _ _ _ =>
    have fit : (k : Int) ≤ c.w j := kind
    omega
  next => exact kind.elim

/-- The level at an entry is the gas argument (or `0` without gas). -/
theorem entry_level (c : Composed p md r) {e x : Nat} {V : Env Value} {g : Felt}
    (owner : ownerOf c.own e = some x) (bound : V.find? x = some [g]) :
    level c.L e V = some (g.val : Int) :=
  (HairyCairoSpec.Gas.level_some (L := c.L) owner).mpr ⟨g, bound, rfl⟩

end Composed

/-! ## Computing the roles (untrusted) and deciding the receipt -/

/-- The theorem a receipt cites. -/
def theoremName : String := "HairyCairoChecker.Gas.Compose.Composed.discharges"

/-- A function's role at its entry and its gas return slot. -/
def entrySlot (gid : Option Nat) (f : SFunc) : Except String (Slot × Option Nat) :=
  match gid with
  | none => pure (.gasless, none)
  | some ty =>
    match f.params.filter (·.2 == ty), f.rets.count ty with
    | [], 0 => pure (.gasless, none)
    | [(x, _)], 1 => pure (.gas x, some (f.rets.idxOf ty))
    | _, _ => throw s!"function {f.id}: unsupported gas signature (one gas parameter and return)"

private def libName (p : V1.Sierra) (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "undeclared"
  | _ => "return"

/-- The roles after statement `i`. -/
def successors (p : V1.Sierra) (md : Meta) (own : Array Slot) (rp : Array (Option Nat)) (i : Nat)
    (s : Slot) : Except String (List (Nat × Slot)) :=
  match strictMeaning p md i with
  | some (.ret _) => pure []
  | some (.invoke _ args brs) =>
    brs.mapM fun (t, xs) =>
      match s with
      | .gas x =>
        if x ∈ args then
          match sourceAt p md i with
          | some (impl, _, _) =>
            match moveOf impl with
            | some (_, o) =>
              match xs[o]? with
              | some y => pure (t, .gas y)
              | none => throw s!"statement {i}: {libName p i} has no gas result"
            | none => throw s!"statement {i}: gas counter consumed by {libName p i}"
          | none => throw s!"statement {i}: gas counter consumed by {libName p i}"
        else pure (t, s)
      | _ => pure (t, s)
  | some (.call e _ _ xs) =>
    match s, own[e]?.getD .out with
    | .gas _, .gas _ =>
      match (rp[e]?).join with
      | some o =>
        match xs[o]? with
        | some y => pure [(i + 1, .gas y)]
        | none => throw s!"statement {i}: call without the gas result"
      | none => throw s!"statement {i}: callee without a gas return"
    | .gas x, .gasless => pure [(i + 1, .gas x)]
    | .gasless, .gasless => pure [(i + 1, .gasless)]
    | _, _ => throw s!"statement {i}: call into a function outside the composition"
  | none => throw s!"statement {i}: no Sierra meaning for {libName p i}"

/-- Assign the role of every statement reachable from a function entry. Only the decided
conditions (`AllOk`) carry authority; this computation proposes. -/
def propagate (p : V1.Sierra) (md : Meta) (n : Nat) :
    Except String (Array Slot × Array (Option Nat)) := do
  let gid := Automatic.gasId p
  let mut own : Array Slot := Array.replicate n .out
  let mut rp : Array (Option Nat) := Array.replicate n none
  let mut work : List Nat := []
  for f in p.funcs do
    let (s, q) ← entrySlot gid f
    unless f.entry < n do throw s!"function {f.id}: entry out of range"
    unless own[f.entry]! == .out do throw s!"function {f.id}: shared entry"
    own := own.set! f.entry s
    rp := rp.set! f.entry q
    work := f.entry :: work
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | i :: rest =>
      work := rest
      let q := rp[i]!
      for (t, s') in ← successors p md own rp i own[i]! do
        unless t < n do throw s!"statement {i}: target out of range"
        if own[t]! == .out then
          own := own.set! t s'
          rp := rp.set! t q
          work := t :: work
        else unless own[t]! == s' && rp[t]! == q do
          throw s!"statement {t}: inconsistent gas owner across joins or functions"
  unless work.isEmpty do throw "unbounded propagation"
  return (own, rp)

/-- **Decide the receipt.** Every refusal is reported with its reason. -/
def check (p : V1.Sierra) (md : Meta) (r : Report) (a : Math.Redeposit.Pricing p md) :
    Except String (Composed p md r) := do
  let G := a.settlement.graph
  let w := a.settlement.solution.reserve
  let amt := a.settlement.solution.amount
  let (own, rp) ← (propagate p md G.size).mapError (s!"OBL-GAS-COMPOSE: {·}")
  if hs : own.size = G.size then
    if hok : AllOk p md G amt own rp then
      if hsite : ∀ x ∈ r.uses, x.2 = .gas_metadata → SiteOk p md w own x.1 then
        if hent : ∀ f ∈ p.funcs, EntryOk p w own rp f then
          return ⟨a, own, rp, hs, hok, hsite, hent⟩
        else
          let bad := (p.funcs.find? fun f => !decide (EntryOk p w own rp f)).map (·.id)
          throw s!"OBL-GAS-COMPOSE: function {bad.getD 0}: entry wallet or signature"
      else
        let bad := (r.uses.find? fun x => x.2 == .gas_metadata && !decide (SiteOk p md w own x.1))
        let at_ := (bad.map Prod.fst).getD 0
        throw s!"OBL-GAS-COMPOSE: statement {at_}: unsupported gas site {libName p at_}"
    else
      let bad := (List.range G.size).find? fun i =>
        inDom own i && !decide (StmtOk p md G amt own rp i)
      let at_ := bad.getD 0
      throw s!"OBL-GAS-COMPOSE: statement {at_}: local ledger condition fails at {libName p at_}"
  else throw "OBL-GAS-COMPOSE: statement roles differ from the graph"

/-- `[entry, wallet]` for every function, for the receipt. -/
def Composed.entryWallets {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) :
    List (Nat × Int) :=
  p.funcs.map fun f => (f.entry, c.w f.entry)

/-- The `gas_metadata` obligations the receipt discharges, in order. -/
def Composed.discharged {p : V1.Sierra} {md : Meta} {r : Report} (_ : Composed p md r) :
    List Nat :=
  (r.uses.filter (·.2 == .gas_metadata)).map Prod.fst

end HairyCairoChecker.Gas.Compose
