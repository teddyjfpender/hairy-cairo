import HairyCairoChecker.Math.Frame
import HairyCairoChecker.SierraCasm.Closed
import HairyCairoSpec.Refine.MathLocalStore

/-! # Local token accounting over every branch

The reference environments supply a candidate bit at each statement.
Every edge must conserve the bit plus its actual argument multiplicity.
A zero or one bit is checked independently of the path that supplied it.
-/

namespace HairyCairoChecker.Math.LocalStore

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Math.LocalStore V1

/-- Receipt bound by equality to this program, bytecode, certificate and metadata. -/
abbrev Checked (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta) :=
  {r : Report // checkComplete p c t m = .ok r}

/-- Preserve the proof when obtaining the verified environments for the report. -/
def verify (p : V1.Sierra) (c : V1.Casm) (t : Cert) (m : Meta) : Except String (Checked p c t m) :=
  match h : checkComplete p c t m with
  | .error e => .error e
  | .ok r => .ok ⟨r, h⟩

/-- A site and the complete verified annotation for its own artifacts. -/
structure Bound (p : V1.Sierra) (atSite : Option Site) where
  /-- The Sierra statement in the operation report. -/
  site : Site
  /-- No alternative site can be supplied. -/
  same : atSite = some site
  /-- The metadata used by the kernel. -/
  md : Meta
  /-- Retain the exact successful replay. -/
  checked : Checked p site.image site.cert md

/-- The one allocation and candidate store being tracked. -/
structure Token where
  /-- The previously checked complete frame. -/
  plan : Frame.Plan
  /-- Select a real allocation. -/
  index : Fin plan.slots.length
  /-- The candidate store statement. -/
  store : Nat
  deriving Repr

/-- Exact nominal declaration and result variable of the token. -/
def Token.item (k : Token) := k.plan.slots[k.index]

/-- Starting offset, computed from the earlier allocation widths. -/
def Token.slot (k : Token) := Math.Frame.offset k.plan.slots k.index.val

/-- The variable's actual reference at this statement. -/
def binding (r : Report) (i id : Nat) : Option RefExpr :=
  (envAt r.envs i).bind (fun e => Refine.Env.find? e id)

/-- The candidate live bit. A separate check confirms every live reference. -/
def live (r : Report) (k : Token) (i : Nat) : Bool :=
  (binding r i k.item.result).isSome

/-- Count occurrences, so passing the token twice costs two units. -/
def uses (p : V1.Sierra) (k : Token) (i : Nat) : Nat :=
  match p.stmts[i]? with
  | some (.invoke _ args _) | some (.ret args) => args.count k.item.result
  | none => 0

/-- The Sierra edge, including a fallthrough or any explicit target. -/
def Edge (p : V1.Sierra) (i j : Nat) : Prop :=
  ∃ lf args bs, p.stmts[i]? = some (.invoke lf args bs) ∧
    ∃ b ∈ bs, b.target.getD (i+1) = j

/-- Statement after allocation, inside the same function. -/
abbrev Owned (p : V1.Sierra) (k : Token) (i : Nat) := k.plan.stop ≤ i ∧ i < k.plan.limit p

private def allowed (p : V1.Sierra) (k : Token) (i lf : Nat) (args : List Nat) : Bool :=
  !args.contains k.item.result || (p.libfuncs.lookup lf).any fun d =>
    if i == k.store then
      d.generic == "store_local" && Frame.argument d == some k.item.ty &&
        args.head? == some k.item.result && args.length == 2
    else d.generic == "drop" && Frame.argument d == some k.item.wrapper && args == [k.item.result]

private def row (p : V1.Sierra) (r : Report) (k : Token) (i : Nat) : Bool :=
  (envAt r.envs i).isSome &&
  (binding r i k.item.result).all (· == localCells k.slot k.item.width) &&
  match p.stmts[i]? with
  | some (.ret args) => !live r k i && !args.contains k.item.result
  | some (.invoke lf args bs) =>
    allowed p k i lf args && bs.all (fun b =>
      let j := b.target.getD (i+1)
      !b.results.contains k.item.result && decide (Owned p k j) &&
        (live r k i).toNat == uses p k i + (live r k j).toNat)
  | none => false

/-- The initial and store tokens are live. Every branch is checked,
including alternate cleanup paths that drop an uninitialized value. -/
def Balanced (p : V1.Sierra) (r : Report) (k : Token) : Prop :=
  Owned p k k.store ∧ live r k k.plan.stop ∧ live r k k.store ∧
    (List.range' k.plan.stop (k.plan.limit p - k.plan.stop)).all (row p r k)

instance (p : V1.Sierra) (r : Report) (k : Token) : Decidable (Balanced p r k) := by
  unfold Balanced
  infer_instance

variable {p : V1.Sierra} {r : Report} {k : Token} {i j : Nat} {path : List Nat}

private theorem atIndex (h : Balanced p r k) (own : Owned p k i) : row p r k i := by
  unfold Owned at own
  exact List.all_eq_true.mp h.2.2.2 _ (List.mem_range'_1.mpr (by omega))

theorem token_reference (h : Balanced p r k) (own : Owned p k i) (active : live r k i) :
    binding r i k.item.result = some (localCells k.slot k.item.width) := by
  have ok := atIndex h own
  obtain ⟨ref, found⟩ := Option.isSome_iff_exists.mp active
  simp only [row, found, Option.all_some, Bool.and_eq_true, beq_iff_eq] at ok
  exact found.trans (congrArg some ok.1.2)

/-- No path can recycle the token variable as a new result. -/
theorem never_redefined (h : Balanced p r k) (own : Owned p k i) {lf args bs}
    (inv : p.stmts[i]? = some (.invoke lf args bs)) {b : SBranch} (br : b ∈ bs) :
    k.item.result ∉ b.results := by
  have ok := atIndex h own
  simp only [row, inv, Bool.and_eq_true] at ok
  have here := List.all_eq_true.mp ok.2.2 b br
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at here
  simpa using here.1.1

theorem edge_balance (h : Balanced p r k) (own : Owned p k i) (edge : Edge p i j) :
    Owned p k j ∧ (live r k i).toNat = uses p k i + (live r k j).toNat := by
  obtain ⟨lf, args, bs, inv, b, inside, rfl⟩ := edge
  have ok := atIndex h own
  simp only [row, inv, Bool.and_eq_true] at ok
  have here := List.all_eq_true.mp ok.2.2 b inside
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at here
  exact ⟨here.1.2, here.2⟩

private theorem lift (h : Balanced p r k) (own : Owned p k i) (run : Path (Edge p) i j path) :
    Owned p k j ∧ Path (fun a b => Owned p k a ∧ Edge p a b) i j path := by
  induction run with
  | done => exact ⟨own, .done _⟩
  | step here _ ih =>
    obtain ⟨last, tail⟩ := ih (edge_balance h own here).1
    exact ⟨last, .step ⟨own, here⟩ tail⟩

/-- All finite paths consume the token at most once. No acyclicity premise. -/
theorem single (h : Balanced p r k) (run : Path (Edge p) k.plan.stop j path) :
    (path.map (uses p k)).sum + (live r k j).toNat = 1 := by
  have own : Owned p k k.plan.stop := ⟨Nat.le_refl _, Nat.lt_of_le_of_lt h.1.1 h.1.2⟩
  have eq := conserved (live := live r k) (uses := uses p k)
    (fun _ _ e => (edge_balance h e.1 e.2).2) (lift h own run).2
  rw [h.2.1] at eq
  exact eq.symm

/-- A path returning from the function necessarily used the token once. -/
theorem consumed (h : Balanced p r k) (run : Path (Edge p) k.plan.stop j path)
    {args} (ret : p.stmts[j]? = some (.ret args)) : (path.map (uses p k)).sum = 1 := by
  have own : Owned p k k.plan.stop := ⟨Nat.le_refl _, Nat.lt_of_le_of_lt h.1.1 h.1.2⟩
  have ok := atIndex h (lift h own run).1
  simp only [row, ret, Bool.and_eq_true, Bool.not_eq_true'] at ok
  simpa [ok.2.1] using single h run

/-- Every path from the owning function's entry uses the token at most
once. A returning path uses it exactly once, even after joins or loops. -/
theorem from_entry {s : Site} (frame : Frame.Certified p s k.plan)
    (balance : Balanced p r k) (run : Path (Edge p) k.plan.start j path) :
    (path.map (uses p k)).sum ≤ 1 ∧
      ∀ args, p.stmts[j]? = some (.ret args) → (path.map (uses p k)).sum = 1 := by
  suffices ∀ {i j xs}, k.plan.start ≤ i → i ≤ k.plan.stop → Path (Edge p) i j xs →
      (xs.map (uses p k)).sum ≤ 1 ∧
      ∀ args, p.stmts[j]? = some (.ret args) → (xs.map (uses p k)).sum = 1 from
    this (Nat.le_refl _) (by simp [Frame.Plan.stop]) run
  intro i j xs lo hi walk
  induction walk with
  | done i =>
    refine ⟨by simp, fun args ret => ?_⟩
    by_cases endAt : i = k.plan.stop
    · subst i
      exact consumed balance (.done _) ret
    have pos : i - k.plan.start < k.plan.slots.length := by unfold Frame.Plan.stop at *; omega
    obtain ⟨_, _, _, _, atSite, _⟩ := Frame.allocation_at frame _ pos
    rw [Nat.add_sub_of_le lo, ret] at atSite
    cases atSite
  | @step i m j rest here tail ih =>
    by_cases endAt : i = k.plan.stop
    · subst i
      have sum := single balance (.step here tail)
      exact ⟨by omega, fun _ => consumed balance (.step here tail)⟩
    have pos : i - k.plan.start < k.plan.slots.length := by unfold Frame.Plan.stop at *; omega
    obtain ⟨id, args, bs, _, atSite, _, ready⟩ := Frame.allocation_at frame _ pos
    rw [Nat.add_sub_of_le lo] at atSite
    obtain ⟨_, _, _, _, _, fall, _⟩ := ready
    obtain ⟨_, _, _, _, _, _, arity, controls, _⟩ := fall
    have empty : args = [] := List.length_eq_zero_iff.mp arity
    obtain ⟨lf, inputs, branches, inv, b, mem, target⟩ := here
    rw [atSite] at inv
    cases inv
    have first := List.mem_map_of_mem (f := fun b : SBranch => (b.target, b.results.length)) mem
    rw [controls] at first
    have next : i+1 = m := by
      rw [show b.target = none from congrArg Prod.fst (List.mem_singleton.mp first)] at target
      exact target
    simpa [uses, atSite, empty] using ih (by omega) (by omega)

/-- A consuming invocation is exactly the authorized store or a drop
of the original uninitialized type. Other cleanup routes are refused. -/
theorem consumption (h : Balanced p r k) (own : Owned p k i) {lf args bs}
    (inv : p.stmts[i]? = some (.invoke lf args bs)) (usesToken : k.item.result ∈ args) :
    ∃ d, p.libfuncs.lookup lf = some d ∧
      ((i = k.store ∧ d.generic = "store_local" ∧ Frame.argument d = some k.item.ty ∧
        args.head? = some k.item.result ∧ args.length = 2) ∨
       (i ≠ k.store ∧ d.generic = "drop" ∧ Frame.argument d = some k.item.wrapper ∧
        args = [k.item.result])) := by
  have ok := atIndex h own
  simp only [row, inv, Bool.and_eq_true] at ok
  have use := ok.2.1
  cases found : p.libfuncs.lookup lf with
  | none => simp [allowed, usesToken, found] at use
  | some d =>
    refine ⟨d, rfl, ?_⟩
    by_cases here : i = k.store
    · simp [allowed, found, here, usesToken, and_assoc] at use
      exact .inl ⟨here, use⟩
    · simp [allowed, found, here, usesToken, and_assoc] at use
      exact .inr ⟨here, use⟩

end HairyCairoChecker.Math.LocalStore
