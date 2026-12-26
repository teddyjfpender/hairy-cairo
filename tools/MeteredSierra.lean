import MeteredExit
import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! Compare the first Sierra withdrawal with the actual CPU comparison.
The two amounts come from independent inputs. The caller supplies Sierra's
pinned gas metadata. The CASM reader starts again at the entry offset. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Sierra MeteredTrace

namespace MeteredSierra

abbrev F := HairyCairoSpec.Felt
abbrev embed := HairyCairoSpec.Felt.ofNat'

structure Quote where
  base : Nat
  counts : List Nat
  deriving Lean.FromJson

/-- Local view of the builtin cost segment with its own origin at zero.
This projection leaves the rest of the segmented VM memory untouched. -/
def prices : Heap := fun i => Profile.cairoTesting222.costs[i]?.map embed

def actual (m : Store) : Heap := fun i =>
  match m.read ⟨6,i⟩ with
  | some (.felt f) => some f
  | _ => none

def Quote.amount (a : Quote) := Price.total prices 0 a.base (Price.terms a.counts)

def matchesGate (a : Quote) (g : MeteredGuard.Gate) : Bool :=
  a.counts.length == 7 && a.amount == g.cost && decide (g.cost < 2^64)

variable {q : Request} {e : Entry} {r : Receipt} {w : Witness} {m : Store}
    {g : MeteredGuard.Gate} {a : Quote}

theorem exact_prices (c : Certified q e r w m) : actual m = prices := by
  funext i
  unfold actual prices
  rw [c.prices,show q.profile = Profile.cairoTesting222 by cases q.profile; rfl]
  cases Profile.cairoTesting222.costs[i]? <;> rfl

def select (gas cost : Nat) := if gas < cost then 1 else 0
def left (gas cost : Nat) := if gas < cost then gas else gas - cost

/-- Totality and uniqueness of the Sierra operation itself, independent of
any VM termination premise. This uses the registry's actual relation. -/
theorem exact_withdrawal {gas : Nat} (small : gas < 2^64) (rc : F) (cost : Nat) :
    let s := withdrawGas cost
    let ins := [[rc],[embed gas]]
    s.pre ins ∧ ∀ b ys, s.rel b ins ys ↔
      b = select gas cost ∧ ys = [[rc+1],[embed (left gas cost)]] := by
  have narrow (n : Nat) (le : n ≤ gas) : (embed n).val = n :=
    HairyCairoSpec.Felt.val_ofNat' n |>.trans (Nat.mod_eq_of_lt
      (le.trans_lt (small.trans (by decide))))
  have exactGas := narrow gas (Nat.le_refl _)
  have ok : (withdrawGas cost).pre [[rc],[embed gas]] :=
    ⟨rc,embed gas,rfl,by rw [exactGas]; exact small.trans (by decide)⟩
  have result : (withdrawGas cost).rel (select gas cost) [[rc],[embed gas]]
      [[rc+1],[embed (left gas cost)]] := by
    refine ⟨rc,embed gas,embed (left gas cost),rfl,rfl,?_⟩
    rw [exactGas]
    unfold select left
    split
    · exact .inr ⟨rfl,by assumption,rfl⟩
    · exact .inl ⟨rfl,by omega,narrow _ (Nat.sub_le ..)⟩
  refine ⟨ok,?_⟩
  intro b ys
  constructor
  · intro h
    exact withdrawGas_det _ _ _ _ _ _ ok h result
  · rintro ⟨rfl,rfl⟩
    exact result

def Realizes (s : LibfuncSem) (rc : F) (q : Request) (g : MeteredGuard.Gate)
    (r : Receipt) (m : Store) : Prop :=
    let ins := [[rc],[embed q.gas]]
    s.pre ins ∧ ∀ b ys, s.rel b ins ys →
      (b = 1 ∧ Read m g.slot (word 0) ∧ ys = [[rc+1],[embed r.remaining]] ∧
        r.outcome.panic = true ∧ r.outcome.words = [MeteredExit.errorWord] ∧
        r.ops = [] ∧ r.after = q.before) ∨
      (b = 0 ∧ ¬ Read m g.slot (word 0) ∧
        ∃ f : F, m.read ⟨2,0⟩ = some (.felt f) ∧ ys = [[rc+1],[f]])

/-- For any valid witness, the first range check and jump realize exactly
the unique Sierra branch and its gas output. A failure forces that output
to be returned to the caller. The funded output is an intermediate value. -/
theorem agrees (found : MeteredGuard.recognize q.cls e = some g)
    (checked : MeteredExit.validates q.cls e g) (matched : matchesGate a g)
    (c : Certified q e r w m) (rc : F) :
    let fee := Price.total (actual m) 0 a.base (Price.terms a.counts)
    let s := withdrawGas fee
    Realizes s rc q g r m := by
  simp only [matchesGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at matched
  rw [exact_prices c]
  have amount : Price.total prices 0 a.base (Price.terms a.counts) = g.cost := matched.1.2
  rw [amount]
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small : q.gas < 2^64 := (Nat.sub_le ..).trans_lt valid.1.1.2
  obtain ⟨pre,unique⟩ := exact_withdrawal small rc g.cost
  refine ⟨pre,?_⟩
  intro b ys h
  obtain ⟨branch,values⟩ := (unique b ys).mp h
  obtain ⟨flag,_,cell⟩ := MeteredGuard.all_witnesses found rfl c
  unfold select at branch
  unfold left at values
  by_cases low : q.gas < g.cost
  · obtain ⟨tag,data,gas,ops,state⟩ := MeteredExit.failure checked rfl c low
    rw [if_pos low] at branch values
    exact .inl ⟨branch,flag.mpr low,by rw [gas]; exact values,tag,data,ops,state⟩
  · rw [if_neg low] at branch values cell
    obtain ⟨f,read,_,diff⟩ := cell
    have same : embed (q.gas - g.cost) = f := by
      rw [show q.gas - g.cost = f.val by omega]
      exact Fin.ext (Nat.mod_eq_of_lt f.isLt)
    exact .inr ⟨branch,fun h => low (flag.mp h),f,read,by rw [same] at values; exact values⟩

/-- Relate a flat Sierra heap to the metered VM only at the price slots
used by this statement. The rest of the two heaps may differ. -/
def Projects (R : RunContext) (m : Store) (a : Quote) :=
  ∀ term ∈ Price.terms a.counts, R.heap (R.priceTable.val + term.1) = actual m term.1

private theorem sameCharge {R : RunContext} (aligned : Projects R m a) :
    R.charge a.base a.counts = Price.total (actual m) 0 a.base (Price.terms a.counts) := by
  unfold RunContext.charge
  suffices aux : ∀ terms : List (Nat × Nat),
      (∀ t ∈ terms, R.heap (R.priceTable.val + t.1) = actual m t.1) →
      ∀ k, Price.total R.heap R.priceTable k terms = Price.total (actual m) 0 k terms from
    aux _ aligned _
  intro terms
  induction terms with
  | nil => intros; rfl
  | cons t ts ih =>
    intro slots k
    have same : Price.read R.heap R.priceTable t.1 = Price.read (actual m) 0 t.1 := by
      unfold Price.read
      rw [slots t (List.mem_cons_self ..)]
      simp
    change Price.total _ _ (k + (Price.read _ _ t.1).val * t.2) ts =
      Price.total _ _ (k + (Price.read _ _ t.1).val * t.2) ts
    rw [same]
    exact ih (fun u hu => slots u (List.mem_cons_of_mem _ hu)) _

/-- For table-priced withdrawals use the registry's complete execution
relation, including its separate bound on the accumulated charge. -/
theorem priced {R : RunContext} (aligned : Projects R m a)
    (found : MeteredGuard.recognize q.cls e = some g)
    (checked : MeteredExit.validates q.cls e g) (matched : matchesGate a g)
    (c : Certified q e r w m) (rc : F) :
    Realizes (pricedWithdrawal a.base a.counts R) rc q g r m := by
  have result := agrees found checked matched c rc
  simp only [matchesGate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at matched
  unfold pricedWithdrawal
  rw [sameCharge aligned]
  refine ⟨⟨result.1,?_⟩,result.2⟩
  rw [exact_prices c]
  show a.amount < 2^128
  rw [matched.1.2]
  exact matched.2.trans (by decide)

/-- No flat-heap assumption is needed for the fixed-cost registry rule. -/
theorem fixedCost (noTokens : Price.terms a.counts = [])
    (found : MeteredGuard.recognize q.cls e = some g)
    (checked : MeteredExit.validates q.cls e g) (matched : matchesGate a g)
    (c : Certified q e r w m) (rc : F) :
    Realizes (withdrawGas a.base) rc q g r m := by
  have result := agrees found checked matched c rc
  rw [noTokens] at result
  exact result

/-- Check the complete ordered dispatch, including entries for which a
client never supplied a witness. Missing and reordered rows fail here. -/
def approves (cls : Class) (rows : List (Entry × Quote)) :=
  MeteredExit.approved cls && decide (rows.map Prod.fst = cls.entries) &&
    rows.all fun (entry,quote) =>
      match MeteredGuard.recognize cls entry with
      | none => false
      | some gate => matchesGate quote gate &&
          decide (gate.fromTable = false ↔ Price.terms quote.counts = [])

/-- Consumer theorem. A typed call selects the matching declaration and
quote from two independently checked tables. The execution relation for
the selected withdrawal is the same one used by the compiler registry. -/
theorem typed_dispatch {rows : List (Entry × Quote)}
    {table : List (Entry × MeteredABI.Signature)}
    (ok : approves q.cls rows) (accepted : MeteredABI.accepts table q e r w) :
    (∃ s, (e,s) ∈ table ∧ MeteredABI.Matches s e) ∧
    ∃ a g m, (e,a) ∈ rows ∧ MeteredGuard.recognize q.cls e = some g ∧
      Certified q e r w m ∧ matchesGate a g ∧
      ((g.fromTable = false ∧
        ∀ rc, Realizes (withdrawGas a.base) rc q g r m) ∨
       (g.fromTable = true ∧
        ∀ R, Projects R m a → ∀ rc, Realizes (pricedWithdrawal a.base a.counts R) rc q g r m)) := by
  obtain ⟨signature',m,c,_⟩ := MeteredABI.typed_outcome accepted
  have mem : e ∈ q.cls.entries :=
    (List.mem_filter.mp (show e ∈ q.rows by simp [c.dispatch])).1
  unfold approves at ok
  obtain ⟨left',quotes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨code,entries⟩ := Bool.and_eq_true_iff.mp left'
  have member := List.all_eq_true.mp (Bool.and_eq_true_iff.mp code).2 e mem
  rw [← of_decide_eq_true entries] at mem
  obtain ⟨⟨entry,a⟩,row,eq⟩ := List.mem_map.mp mem
  change entry = e at eq
  subst entry
  have aligned := List.all_eq_true.mp quotes _ row
  cases result : MeteredGuard.recognize q.cls e with
  | none => simp [result] at member
  | some g =>
    simp only [result] at member
    simp only [result,Bool.and_eq_true,decide_eq_true_eq] at aligned
    refine ⟨signature',a,g,m,row,rfl,c,aligned.1,?_⟩
    cases h : g.fromTable with
    | false => exact .inl ⟨rfl,fixedCost (aligned.2.mp h) result member aligned.1 c⟩
    | true => exact .inr ⟨rfl,fun _ heap => priced heap result member aligned.1 c⟩

#print axioms exact_withdrawal
#print axioms agrees
#print axioms priced
#print axioms fixedCost
#print axioms typed_dispatch
end MeteredSierra
