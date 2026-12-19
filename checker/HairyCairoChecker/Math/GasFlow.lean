import HairyCairoChecker.Math.LocalToken
import HairyCairoSpec.Math.Redeposit

/-! # Nominal gas flow through a complete Sierra function

The candidate set of variable names carries no authority. At every
statement exactly one name must be live in the checked environment.
The gas projection of the invocation and every result branch must match
the local ABI and lead to the checked successor. Calls are summarized
only by the gas positions of the callee's signature. This gives linear
variable flow without interpreting syscalls, solving prices or assuming
that runtime gas counters have enough headroom.
-/

namespace HairyCairoChecker.Math.GasFlow

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Math.Redeposit V1

/-- One function with a single gas parameter and a single gas return. -/
structure Scope where
  /-- First instruction of the function. -/
  start : Nat
  /-- Nominal input and result types. -/
  params : List (Nat × Nat)
  /-- Nominal return types in order. -/
  rets : List Nat
  /-- Unique GasBuiltin type in the checked program. -/
  ty : Nat
  /-- Variable initially owning the gas. -/
  initial : Nat
  /-- Proposed IDs that hold the gas anywhere in this function. -/
  names : List Nat

/-- End at the next function entry or the end of the program. -/
def Scope.limit (k : Scope) (p : V1.Sierra) : Nat :=
  ((p.funcs.map SFunc.entry).filter (k.start < ·)).foldl Nat.min p.stmts.size

/-- Variable occurrences in the proposed gas domain, preserving duplicates. -/
def Scope.project (k : Scope) (xs : List Nat) : List Nat :=
  xs.filter fun x => k.names.contains x

/-- A one-cell live binding with no other gas candidate in the environment. -/
def owner (r : Report) (k : Scope) (i : Nat) : Option Nat := do
  let env ← envAt r.envs i
  let [(x,[_])] := env.filter (fun row => k.names.contains row.1) | none
  return x

/-- Signature positions of the resource. A missing projection is a refusal. -/
inductive Role where
  /-- Neither touches nor produces the tracked variables. -/
  | silent
  /-- Consume the indexed argument and produce the indexed result on every branch. -/
  | move (input result : Nat)
  deriving DecidableEq

private def arity (xs : List Nat) (bs : List SBranch) (n : Nat) (ms : List Nat) (r : Role) :
    Option Role :=
  if xs.length = n ∧ bs.map (·.results.length) = ms then some r else none

private def call (p : V1.Sierra) (ty : Nat) (d : V1.Decl)
    (xs : List Nat) (bs : List SBranch) : Option Role := do
  guard (d.generic == "function_call")
  let f ← calleeOf p d
  let ins := f.params.map Prod.snd
  match ins.count ty, f.rets.count ty with
  | 0, 0 => arity xs bs ins.length [f.rets.length] .silent
  | 1, 1 => arity xs bs ins.length [f.rets.length] (.move (ins.idxOf ty) (f.rets.idxOf ty))
  | _, _ => none

/-- Recover only the nominal gas positions. An ordinary operation is
silent only if none of the tracked variables occurs in any operand or
result. Registered syscalls use the declared frame on both branches. -/
def role (p : V1.Sierra) (ty : Nat) (d : V1.Decl)
    (xs : List Nat) (bs : List SBranch) : Option Role := do
  if d.calls then return ← call p ty d xs bs
  if ["store_temp","store_local","rename"].contains d.generic then
    let arg ← Frame.argument d
    if arg != ty then return .silent
    if d.generic == "store_local" then return ← arity xs bs 2 [1] (.move 1 0)
    return ← arity xs bs 1 [1] (.move 0 0)
  let plain := fun n ms r => if d.args.isEmpty then arity xs bs n ms r else none
  match d.generic with
  | "redeposit_gas" => plain 1 [1] (.move 0 0)
  | "get_available_gas" | "get_unspent_gas" => plain 1 [2] (.move 0 0)
  | "withdraw_gas" => plain 2 [2,2] (.move 1 1)
  | "withdraw_gas_all" => plain 3 [2,2] (.move 1 1)
  | "gas_reserve_create" => plain 3 [3,2] (.move 1 1)
  | "gas_reserve_utilize" => plain 2 [1] (.move 0 0)
  | _ =>
    match families.lookup d.generic with
    | some (.noArgs (.syscallFrame op)) =>
      plain (2+op.inputs.length) [2+op.outputs.length,3] (.move 0 0)
    | _ => some .silent

private def namesAt (p : V1.Sierra) (ty i : Nat) : List Nat :=
  match p.stmts[i]? with
  | some (.invoke lf xs bs) =>
    match (p.libfuncs.lookup lf).bind (fun d => role p ty d xs bs) with
    | some (.move _ j) => bs.filterMap fun b => b.results[j]?
    | _ => []
  | _ => []

/-- Gather candidate variables only. Certification still checks all edges. -/
def candidate (p : V1.Sierra) (ty i : Nat) : Option Scope := do
  let start := ((p.funcs.map SFunc.entry).filter (· ≤ i)).foldl Nat.max 0
  let f ← p.funcs.find? (fun f => f.entry == start)
  let [(x,_)] := f.params.filter (·.2 == ty) | none
  let k : Scope := ⟨start,f.params,f.rets,ty,x,[]⟩
  let names := (List.range' start (k.limit p-start)).flatMap (namesAt p ty)
  return {k with names := x :: names}

/-- Statements in this function body. -/
abbrev Inside (p : V1.Sierra) (k : Scope) (i : Nat) := k.start ≤ i ∧ i < k.limit p

/-- Exactly one owner at an in-body statement. -/
abbrev Owns (p : V1.Sierra) (r : Report) (k : Scope) (i x : Nat) :=
  Inside p k i ∧ owner r k i = some x

/-- Owner and argument/result occurrences on one branch. -/
def Authorized (k : Scope) (x : Nat) (xs ys : List Nat) (y : Nat) : Role → Prop
  | .silent => k.project xs = [] ∧ k.project ys = [] ∧ y = x
  | .move a b => k.project xs = [x] ∧ k.project ys = [y] ∧ xs[a]? = some x ∧ ys[b]? = some y

instance (k : Scope) (x : Nat) (xs ys : List Nat) (y : Nat) (a : Role) :
    Decidable (Authorized k x xs ys y a) := by
  cases a <;> unfold Authorized <;> infer_instance

private def allowed (p : V1.Sierra) (r : Report) (k : Scope) (i x : Nat)
    (xs : List Nat) (a : Role) (b : SBranch) : Bool :=
  let j := b.target.getD (i+1)
  (owner r k j).any fun y => decide (Inside p k j ∧ Authorized k x xs b.results y a)

private def row (p : V1.Sierra) (r : Report) (k : Scope) (i : Nat) : Bool :=
  (owner r k i).any fun x =>
    match p.stmts[i]? with
    | some (.ret xs) =>
      decide (xs.length = k.rets.length ∧ xs[k.rets.idxOf k.ty]? = some x ∧ k.project xs = [x])
    | some (.invoke lf xs bs) =>
      (p.libfuncs.lookup lf).any fun d =>
        (role p k.ty d xs bs).any fun a =>
          !bs.isEmpty && bs.all (allowed p r k i x xs a)
    | none => false

private def leads (p : V1.Sierra) (i j : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke _ _ bs) => bs.any fun b => b.target.getD (i+1) == j
  | _ => false

/-- A forward predecessor is a sufficient certificate of syntactic reachability.
Back edges are still checked by the same ownership condition as all other edges. -/
private def connected (p : V1.Sierra) (k : Scope) (i : Nat) : Bool :=
  i == k.start || leads p (i-1) i ||
    (List.range' k.start (i-k.start)).any (fun j => leads p j i)

private def closed (p : V1.Sierra) (k : Scope) : Bool :=
  let stop := k.limit p
  (List.range p.stmts.size).all fun i =>
    decide (k.start ≤ i ∧ i < stop) ||
    match p.stmts[i]? with
    | some (.invoke _ _ bs) =>
      bs.all (fun b => decide (¬ (k.start ≤ b.target.getD (i+1) ∧ b.target.getD (i+1) < stop)))
    | _ => true

/-- One declared gas position at entry and return, plus every in-body statement. -/
def Verified (p : V1.Sierra) (r : Report) (k : Scope) : Prop :=
  ((p.funcs.filter (fun f => f.entry == k.start)).map (fun f => (f.params,f.rets))) =
      [(k.params,k.rets)] ∧
    k.params.filter (·.2 == k.ty) = [(k.initial,k.ty)] ∧ k.rets.count k.ty = 1 ∧
    k.project (k.params.map Prod.fst) = [k.initial] ∧ Owns p r k k.start k.initial ∧
    (List.range' k.start (k.limit p-k.start)).all (row p r k) ∧
    (List.range' k.start (k.limit p-k.start)).all (connected p k) ∧
    closed p k ∧ (k.params.map Prod.fst).Nodup ∧ (p.funcs.map SFunc.id).Nodup ∧
    (p.libfuncs.map Prod.fst).Nodup

instance (p : V1.Sierra) (r : Report) (k : Scope) : Decidable (Verified p r k) := by
  unfold Verified
  infer_instance

/-- Bind the exact two gas names to the checked invocation and successor. -/
def checked (p : V1.Sierra) (r : Report) (i ty x y : Nat) : Bool :=
  (candidate p ty i).any fun k => decide (k.ty = ty ∧ Verified p r k ∧
    Owns p r k i x ∧ Owns p r k (i+1) y)

variable {p : V1.Sierra} {r : Report} {k : Scope} {i j x y ty : Nat}

theorem witness (ok : checked p r i ty x y) :
    ∃ k, k.ty = ty ∧ Verified p r k ∧ Owns p r k i x ∧ Owns p r k (i+1) y := by
  obtain ⟨u,_,facts⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨u,of_decide_eq_true facts⟩

theorem single (h : Owns p r k i x) :
    ∃ e c, envAt r.envs i = some e ∧
      e.filter (fun row => k.names.contains row.1) = [(x,[c])] := by
  obtain ⟨e,atEnv,ok⟩ := Option.bind_eq_some_iff.mp h.2
  split at ok <;> try contradiction
  next _ cell hit =>
    cases ok
    exact ⟨e,cell,atEnv,hit⟩

theorem entry (h : Verified p r k) :
    (∃ f ∈ p.funcs, f.entry = k.start ∧ f.params = k.params ∧ f.rets = k.rets) ∧
    k.params.filter (·.2 == k.ty) = [(k.initial,k.ty)] ∧ k.rets.count k.ty = 1 ∧
    k.project (k.params.map Prod.fst) = [k.initial] ∧ Owns p r k k.start k.initial := by
  obtain ⟨f,hit,abi⟩ := List.map_eq_singleton_iff.mp h.1
  have inside : f ∈ p.funcs.filter (fun f => f.entry == k.start) := by rw [hit]; simp
  obtain ⟨mem,pos⟩ := List.mem_filter.mp inside
  exact ⟨⟨f,mem,beq_iff_eq.mp pos, Prod.mk.inj abi⟩,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- An ordinary Sierra branch cannot enter from another function.
Function calls are separate signature edges. -/
theorem incoming {lf xs bs} {b : SBranch} (h : Verified p r k)
    (inv : p.stmts[i]? = some (.invoke lf xs bs)) (br : b ∈ bs)
    (next : Inside p k (b.target.getD (i+1))) : Inside p k i := by
  have hi := (Array.getElem?_eq_some_iff.mp inv).choose
  have ok := List.all_eq_true.mp h.2.2.2.2.2.2.2.1 i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, inv, decide_eq_true_eq] at ok
  rcases ok with inside | outside
  · exact inside
  exact False.elim ((of_decide_eq_true (List.all_eq_true.mp outside b br)) next)

private theorem atRow (h : Verified p r k) (here : Inside p k i) : row p r k i := by
  unfold Inside at here
  exact List.all_eq_true.mp h.2.2.2.2.2.1 _ (List.mem_range'_1.mpr (by omega))

/-- The exact nominal ABI of each edge and the successor's checked owner. -/
theorem edge {lf xs bs} {b : SBranch} (h : Verified p r k) (current : Owns p r k i x)
    (inv : p.stmts[i]? = some (.invoke lf xs bs)) (br : b ∈ bs) :
    ∃ y d a, p.libfuncs.lookup lf = some d ∧ role p k.ty d xs bs = some a ∧
      Owns p r k (b.target.getD (i+1)) y ∧ Authorized k x xs b.results y a := by
  have ok := atRow h current.1
  simp only [row, current.2, Option.any_some, inv, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨d,found,a,shape,_,all⟩ := ok
  obtain ⟨y,live,valid⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp all b br)
  obtain ⟨inside,sig⟩ := of_decide_eq_true valid
  exact ⟨y,d,a,found,shape,⟨inside,live⟩,sig⟩

theorem returned {xs} (h : Verified p r k) (current : Owns p r k i x)
    (ret : p.stmts[i]? = some (.ret xs)) :
    xs.length = k.rets.length ∧ xs[k.rets.idxOf k.ty]? = some x ∧ k.project xs = [x] := by
  have ok := atRow h current.1
  simp only [row, current.2, Option.any_some, ret, decide_eq_true_eq] at ok
  exact ok

theorem handoff {xs ys a} (h : Authorized k x xs ys y a) :
    Handoff x (k.project xs) (k.project ys) y := by
  cases a with
  | silent =>
    obtain ⟨left,right,rfl⟩ := h
    rw [left,right]
    exact .keep _
  | move =>
    rw [h.1,h.2.1]
    exact .move _ _

/-- Any finite control-flow prefix, recording the exact occurrences at
the selected branch of every invocation. Calls are signature edges. -/
inductive Trace (p : V1.Sierra) : Nat → List (List Nat × List Nat) → Nat → Prop where
  /-- Empty prefix. -/
  | stop (i : Nat) : Trace p i [] i
  /-- One actual Sierra branch. -/
  | next {i j lf args bs rest} {b : SBranch}
      (inv : p.stmts[i]? = some (.invoke lf args bs)) (member : b ∈ bs)
      (tail : Trace p (b.target.getD (i+1)) rest j) : Trace p i ((args,b.results)::rest) j

/-- Count each argument or result occurrence, including repeats. -/
def Scope.events (k : Scope) (steps : List (List Nat × List Nat)) :=
  steps.map fun e => (k.project e.1,k.project e.2)

variable {steps : List (List Nat × List Nat)}

private theorem Trace.extend {t : Nat} (prefixTrace : Trace p t steps i) (link : leads p i j) :
    ∃ path, Trace p t path j := by
  induction prefixTrace with
  | stop =>
    unfold leads at link
    split at link <;> try contradiction
    next lf xs bs inv =>
      obtain ⟨b,br,target⟩ := List.any_eq_true.mp link
      rw [← beq_iff_eq.mp target]
      exact ⟨_,.next inv br (.stop _)⟩
  | next inv br _ ih =>
    obtain ⟨path,tail⟩ := ih link
    exact ⟨_,.next inv br tail⟩

/-- A syntactic path from the actual entry exists. Its data-dependent
branches may have further, separate semantic preconditions. -/
theorem reachable (h : Verified p r k) (here : Inside p k i) :
    ∃ path, Trace p k.start path i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    unfold Inside at here
    have ok := List.all_eq_true.mp h.2.2.2.2.2.2.1 i (List.mem_range'_1.mpr (by omega))
    by_cases first : i = k.start
    · exact ⟨[], first.symm ▸ Trace.stop k.start⟩
    have predecessor : ∃ j, k.start ≤ j ∧ j < i ∧ leads p j i := by
      simp only [connected, Bool.or_eq_true, beq_iff_eq, first, false_or, List.any_eq_true] at ok
      rcases ok with prev | ⟨j,mem,prev⟩
      · exact ⟨i-1,by omega,by omega,prev⟩
      have := List.mem_range'_1.mp mem
      exact ⟨j,by omega,by omega,prev⟩
    obtain ⟨j,lo,lt,link⟩ := predecessor
    obtain ⟨path,run⟩ := ih j lt ⟨lo,by omega⟩
    exact run.extend link

/-- The projected occurrences form one uninterrupted chain on every
path, including back edges and either side of any join. -/
theorem advance (h : Verified p r k) (live : Owns p r k i x)
    (run : Trace p i steps j) :
    ∃ y, Owns p r k j y ∧ Lineage x (k.events steps) y := by
  induction run generalizing x with
  | stop => exact ⟨_,live,.stop _⟩
  | next inv br _ ih =>
    obtain ⟨y,_,_,_,_,owned,ok⟩ := edge h live inv br
    obtain ⟨z,there,tail⟩ := ih owned
    exact ⟨z,there,.step (handoff ok) tail⟩

/-- Starting from the original gas parameter, the only variable that
can be returned is the unique live token at this exit. -/
theorem from_entry (h : Verified p r k) (run : Trace p k.start steps j) :
    ∃ y, Owns p r k j y ∧ Lineage k.initial (k.events steps) y ∧
      ∀ xs, p.stmts[j]? = some (.ret xs) →
        xs[k.rets.idxOf k.ty]? = some y ∧ k.project xs = [y] := by
  obtain ⟨z,owned,path⟩ := advance h h.2.2.2.2.1 run
  exact ⟨z,owned,path,fun _ ret => (returned h owned ret).2⟩

/-- All ways to reach the selected refund give it this same gas
variable. Its successor receives a unique, linearly transferred token. -/
theorem refund {lf : Nat}
    (h : Verified p r k) (live : Owns p r k i x)
    (inv : p.stmts[i]? = some (.invoke lf [x] [⟨none,[y]⟩]))
    (decl : p.libfuncs.lookup lf = some ⟨"redeposit_gas",[]⟩)
    (run : Trace p k.start steps i) :
    Lineage k.initial (k.events steps) x ∧
    k.project [x] = [x] ∧ k.project [y] = [y] ∧ Owns p r k (i+1) y := by
  obtain ⟨z,before,path,_⟩ := from_entry h run
  have same := Option.some.inj (before.2.symm.trans live.2)
  subst z
  obtain ⟨v,d,a,lookup,abi,after,held⟩ := edge h live inv (List.mem_singleton_self _)
  rw [decl, Option.some.injEq] at lookup
  subst d
  change some (Role.move 0 0) = some a at abi
  cases abi
  have same : y = v := Option.some.inj held.2.2.2
  subst v
  exact ⟨path,held.1,held.2.1,after⟩

end HairyCairoChecker.Math.GasFlow
