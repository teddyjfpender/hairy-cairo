import HairyCairoChecker.SierraCasm.Discharge
import HairyCairoChecker.Trust.Lift

/-! # Builtin-pointer provenance for the checked Sierra program

A decidable dataflow over the actual program decides, for every statement
and every builtin kind, which variable holds the segment pointer. The only
ways a pointer may move are listed in `moveOf`: the value-preserving
libfuncs (`store_temp`, `rename`, `store_local`) and the builtin libfuncs
themselves, which advance it by a whole number of instances (`step`).
Calls and returns move it through the function's signature.

The table is *computed* by an untrusted worklist (`build`); soundness rests
only on the Boolean check `check`, which validates every statement locally
(`okAt`). `check_covers` turns a successful check into the abstract local
obligation `Lift.Covers`, so `Lift.lift` applies: every returning execution
of `strictMeaning` (the semantics of `check_sound`) is an execution of
`contractMeaning`, in which each builtin site additionally satisfies the
per-pointer contract premise of the instances it used, provided the AIR
contract holds for the instances below the returned pointers.

No per-site proof term is produced. A builtin site is reported in the
separate `contract_discharges` receipt field with the contract identifiers
it depends on, and counts only under the opt-in `--assume` policy.
-/

namespace HairyCairoChecker.V1.Provenance

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra (Heap RunContext Builtin LibfuncSem ExecSem)
open HairyCairoChecker.V1
open HairyCairoChecker.V1.Lift

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Contract identifiers -/

/-- Public identifier of the AIR contract of a kind. -/
def _root_.HairyCairoSpec.Trust.Kind.contractId : Kind → String
  | .pedersen => "air.pedersen"
  | .poseidon => "air.poseidon"
  | .bitwise => "air.bitwise"
  | .ecOp => "air.ec_op"
  | .rc96 => "air.range_check96"
  | .addMod => "air.add_mod"
  | .mulMod => "air.mul_mod"

theorem contractId_injective {a b : Kind} (h : a.contractId = b.contractId) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Kind.contractId] at h)

/-- The theorem cited for every contract-conditional row. -/
def contractTheorem : String := "HairyCairoChecker.V1.Provenance.contract_discharged"

/-! ## How pointers move -/

/-- The kind of a simple builtin record. -/
def builtinKind : Builtin → Kind
  | .bitwise => .bitwise
  | .pedersen => .pedersen
  | .poseidon => .poseidon
  | .ecOp => .ecOp

theorem builtinKind_width (op : Builtin) : (builtinKind op).width = op.width := by
  cases op <;> rfl

/-- Output position of a pointer of kind `K` at argument `a` on branch `br`. -/
def moveOf (impl : Impl) (K : Kind) (a br : Nat) : Option Nat :=
  match impl with
  | .rename | .storeTemp => if a = 0 ∧ br = 0 then some 0 else none
  | .storeLocal => if a = 1 ∧ br = 0 then some 0 else none
  | .builtin op => if K = builtinKind op ∧ a = 0 ∧ br = 0 then some 0 else none
  | .byteReverse => if K = .bitwise ∧ a = 0 ∧ br = 0 then some 0 else none
  | .ecAddMul => if K = .ecOp ∧ a = 0 ∧ br = 0 then some 0 else none
  | .u96Verify | .u96All _ => if K = .rc96 ∧ a = 0 ∧ br = 0 then some 0 else none
  | .circuitInit _ => if K = .rc96 ∧ a = 0 ∧ br = 0 then some 0 else none
  | .circuitEval _ =>
    if K = .addMod ∧ a = 0 ∧ br < 2 then some 0
    else if K = .mulMod ∧ a = 1 ∧ br < 2 then some 1 else none
  | .circuitFailure =>
    if K = .rc96 ∧ a = 0 ∧ br = 0 then some 0
    else if K = .mulMod ∧ a = 1 ∧ br = 0 then some 1 else none
  | _ => none

/-- The builtin pointers a site uses: kind and argument position. -/
def needs : Impl → List (Kind × Nat)
  | .builtin op => [(builtinKind op, 0)]
  | .byteReverse => [(.bitwise, 0)]
  | .ecAddMul => [(.ecOp, 0)]
  | .u96Verify | .u96All _ => [(.rc96, 0)]
  | .circuitEval _ => [(.addMod, 0), (.mulMod, 1)]
  | .circuitFailure => [(.rc96, 0), (.mulMod, 1)]
  | _ => []

/-- A felt read from a value list, as a natural number (zero if absent). -/
def cellAt (vs : List Value) (i j : Nat) : Nat :=
  (((vs[i]?).bind (·[j]?)).map Fin.val).getD 0

/-- Instances a site consumes from the segment of kind `K`. -/
def step (impl : Impl) (K : Kind) (br : Nat) (vals outs : List Value) : Nat :=
  match impl, K with
  | .builtin _, _ | .ecAddMul, _ | .u96Verify, _ | .u96All _, _ => 1
  | .byteReverse, _ => 4
  | .circuitInit l, _ => l.cells
  | .circuitEval l, .addMod => l.adds.length
  | .circuitEval _, .mulMod => if br = 0 then cellAt vals 2 3 else cellAt outs 3 2
  | .circuitFailure, .rc96 => 6
  | .circuitFailure, .mulMod => 1
  | _, _ => 0

/-- The per-pointer premise of every instance a site consumed. -/
def Post (impl : Impl) (F : AirFns) (H : Heap) (br : Nat) (vals outs : List Value) : Prop :=
  ∀ K a, (K, a) ∈ needs impl → ∀ p, vals[a]? = some [p] →
    ∀ j, j < step impl K br vals outs → K.Instance F H (p + Felt.ofNat' (j * K.width))

/-- The site relation strengthened by its contract premises. -/
def strengthen (impl : Impl) (F : AirFns) : ExecSem := fun ctx =>
  { branches := (impl.sem ctx).branches
    pre := (impl.sem ctx).pre
    rel := fun br vals outs => (impl.sem ctx).rel br vals outs ∧ Post impl F ctx.heap br vals outs }

/-! ## Moves are sound -/

theorem add_zero_mul (p : Felt) (w : Nat) : p + Felt.ofNat' (0 * w) = p := by
  have := chain_zero w p
  simpa [Chain] using this

theorem add_ofNat'_zero (p : Felt) : p + Felt.ofNat' 0 = p := by
  simpa using add_zero_mul p 0

theorem mul_seven (x : Felt) : x * Felt.ofInt 7 = Felt.ofNat' (x.val * 7) := by
  have seven : Felt.ofInt 7 = Felt.ofNat' 7 := Felt.ofInt_natCast 7
  rw [seven]
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (by decide : 7 < PRIME)]

private theorem cond {P : Prop} [Decidable P] {o x : Nat} (h : (if P then some x else none) = some o) :
    P ∧ o = x := by
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem move_sound {impl : Impl} {K : Kind} {a br o : Nat} (h : moveOf impl K a br = some o)
    {ctx : RunContext} {vals outs : List Value} (rel : (impl.sem ctx).rel br vals outs)
    {p : Felt} (hp : vals[a]? = some [p]) :
    outs[o]? = some [p + Felt.ofNat' (step impl K br vals outs * K.width)] := by
  cases impl
  case rename | storeTemp =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, v, rfl, rfl⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp [step, add_ofNat'_zero]
  case storeLocal =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, u, v, rfl, rfl⟩ := rel
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp [step, add_ofNat'_zero]
  case builtin op =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, q, xs, ys, rfl, rfl, -⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    simp [step, builtinKind_width]
  case byteReverse =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, q, x, y, z, w, u, rfl, rfl, -⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    rfl
  case ecAddMul =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, r, u, v, q, k, x, y, a', b', rfl, rfl, -⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    rfl
  case u96Verify =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, r, x, rfl, rfl, -⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    rfl
  case u96All n =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, r, v, rfl, rfl, -⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    rfl
  case circuitInit l =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := cond h
    obtain ⟨-, q, rfl, rfl⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at hp
    subst hp
    simp [step, Kind.width]
  case circuitEval l =>
    simp only [moveOf] at h
    obtain ⟨q, rfl, -, run⟩ := rel
    split at h
    · rename_i k
      obtain ⟨rfl, rfl, -⟩ := k
      cases h
      simp only [Sierra.Circuit.Query.args, List.getElem?_cons_zero, Option.some.injEq,
        List.cons.injEq, and_true] at hp
      subst hp
      rcases run with ⟨rfl, -, rfl⟩ | ⟨rfl, actual, -, -, rfl⟩ <;>
        simp [Sierra.Circuit.Query.outputs, Sierra.Circuit.Query.failure, Sierra.Circuit.Query.next, step,
          Kind.width, Nat.mul_comm]
    · split at h
      · rename_i k
        obtain ⟨rfl, rfl, -⟩ := k
        cases h
        simp only [Sierra.Circuit.Query.args, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, List.cons.injEq, and_true] at hp
        subst hp
        rcases run with ⟨rfl, -, rfl⟩ | ⟨rfl, actual, -, -, rfl⟩
        · simp [Sierra.Circuit.Query.outputs, Sierra.Circuit.Query.next, step, Kind.width, cellAt,
            Sierra.Circuit.Query.args, Sierra.Circuit.Query.header, mul_seven]
        · simp [Sierra.Circuit.Query.failure, Sierra.Circuit.Query.next, Sierra.Circuit.Query.token, step,
            Kind.width, cellAt, mul_seven]
      · cases h
  case circuitFailure =>
    simp only [moveOf] at h
    obtain ⟨rfl, f, x, y, ptr, xs, rfl, -, -, rfl⟩ := rel
    split at h
    · rename_i k
      obtain ⟨rfl, rfl, -⟩ := k
      cases h
      simp only [Sierra.Circuit.Failure.args, List.getElem?_cons_zero, Option.some.injEq,
        List.cons.injEq, and_true] at hp
      subst hp
      rfl
    · split at h
      · rename_i k
        obtain ⟨rfl, rfl, -⟩ := k
        cases h
        simp only [Sierra.Circuit.Failure.args, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, List.cons.injEq, and_true] at hp
        subst hp
        rfl
      · cases h
  all_goals simp [moveOf] at h

/-! ## The statement view and the semantics of `check_sound` -/

/-- One statement, decomposed as `meaning` decomposes it. -/
inductive View where
  /-- `return(args)`. -/
  | ret (args : List Nat)
  /-- A registry implementation. -/
  | inv (impl : Impl) (args : List Nat) (brs : List SBranch)
  /-- A user-function call with one fallthrough branch. -/
  | call (f : SFunc) (args xs : List Nat)
  /-- Anything without a meaning. -/
  | none

/-- The view of statement `i`, mirroring `meaning`. -/
def viewAt (p : Sierra) (md : Meta) (i : Nat) : View :=
  match p.stmts[i]? with
  | some (.ret args) => .ret args
  | some (.invoke lf args brs) =>
    match p.libfuncs.lookup lf with
    | some decl =>
      match p.implFor decl (metaCtx md i) with
      | some impl => .inv impl args brs
      | none =>
        match calleeOf p decl, brs with
        | some f, [⟨none, xs⟩] => .call f args xs
        | _, _ => .none
    | none => .none
  | none => .none

/-- Not a witness producer, so the checked relation is the registry relation. -/
def Plain (impl : Impl) : Prop :=
  impl ≠ .mulWitness ∧ impl ≠ .wordWitness ∧ impl ≠ .doubleDiv ∧ impl ≠ .quadDiv ∧ impl ≠ .inverse

theorem view_inv {p : Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} (h : viewAt p md i = .inv impl args brs) :
    sourceAt p md i = some (impl, args, brs) := by
  unfold viewAt at h
  split at h
  · cases h
  · rename_i lf as bs hs
    split at h
    · rename_i decl hd
      split at h
      · rename_i imp hi
        cases h
        simp [sourceAt, hs, hd, hi]
      · split at h <;> cases h
    · cases h
  · cases h

theorem strict_inv {p : Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} (src : sourceAt p md i = some (impl, args, brs)) :
    ∃ sem, strictMeaning p md i = some (.invoke sem args (branchTargets i brs)) ∧
      (Plain impl → sem = impl.sem) := by
  have base := meaning_of_sourceAt src
  unfold strictMeaning
  split
  · exact ⟨_, base, fun _ => rfl⟩
  unfold arithmeticMeaning
  split
  · rename_i d a' b' hd
    have weak := meaning_of_deferredAt hd
    rw [base] at weak
    simp only [Option.some.injEq, PStmt.invoke.injEq] at weak
    obtain ⟨-, rfl, same⟩ := weak
    refine ⟨_, by rw [same], fun plain => ?_⟩
    exfalso
    unfold deferredAt at hd
    rw [src] at hd
    obtain ⟨a, b, c, e, -⟩ := plain
    split at hd <;> (try cases hd) <;> simp_all
  · unfold withInversion
    rw [src]
    split
    · rename_i a' b' hs
      cases hs
      exact ⟨_, rfl, fun plain => absurd rfl plain.2.2.2.2⟩
    · exact ⟨_, base, fun _ => rfl⟩

theorem view_ret {p : Sierra} {md : Meta} {i : Nat} {args : List Nat}
    (h : viewAt p md i = .ret args) : strictMeaning p md i = some (.ret args) := by
  unfold viewAt at h
  split at h
  · rename_i as hs
    cases h
    exact strictRet hs
  · split at h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
  · cases h

theorem strict_of_none_source {p : Sierra} {md : Meta} {i : Nat} (h : sourceAt p md i = none) :
    strictMeaning p md i = meaning p md i := by
  simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, h]

theorem view_call {p : Sierra} {md : Meta} {i : Nat} {f : SFunc} {args xs : List Nat}
    (h : viewAt p md i = .call f args xs) :
    strictMeaning p md i = some (.call f.entry (f.params.map (·.1)) args xs) := by
  unfold viewAt at h
  split at h
  · cases h
  · rename_i lf as bs hs
    split at h
    · rename_i decl hd
      split at h
      · cases h
      · rename_i hi
        split at h
        · rename_i g ys hc
          cases h
          have src : sourceAt p md i = none := by simp [sourceAt, hs, hd, hi]
          rw [strict_of_none_source src]
          simp [meaning, hs, hd, hi, hc]
        · cases h
    · cases h
  · cases h

theorem view_of_source {p : Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} (h : sourceAt p md i = some (impl, args, brs)) :
    viewAt p md i = .inv impl args brs := by
  unfold sourceAt at h
  obtain ⟨stmt, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases stmt with
  | ret => cases h
  | invoke lf xs bs =>
    obtain ⟨decl, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨imp, hi, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    simp only [viewAt, hs, hd, hi]

theorem view_none {p : Sierra} {md : Meta} {i : Nat} (h : viewAt p md i = .none) :
    strictMeaning p md i = none := by
  unfold viewAt at h
  split at h
  · cases h
  · rename_i lf as bs hs
    split at h
    · rename_i decl hd
      split at h
      · cases h
      · rename_i hi
        have src : sourceAt p md i = none := by simp [sourceAt, hs, hd, hi]
        rw [strict_of_none_source src]
        simp only [meaning, hs, hd, hi]
        split at h
        · cases h
        · split
          · simp_all
          · rfl
    · have src : sourceAt p md i = none := by simp [sourceAt, *]
      rw [strict_of_none_source src]
      simp [meaning, *]
  · rename_i hs
    have src : sourceAt p md i = none := by simp [sourceAt, hs]
    rw [strict_of_none_source src]
    simp [meaning, hs]

/-! ## The strengthened program -/

/-- `strictMeaning`, with every builtin site strengthened by its contract premises. -/
def contractMeaning (p : Sierra) (md : Meta) (F : AirFns) (i : Nat) : Option PStmt :=
  match viewAt p md i with
  | .inv impl args brs =>
    if (needs impl).isEmpty then strictMeaning p md i
    else some (.invoke (strengthen impl F) args (branchTargets i brs))
  | _ => strictMeaning p md i

theorem plain_of_needs {impl : Impl} (h : (needs impl).isEmpty = false) : Plain impl := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [needs] at h

theorem plain_of_move {impl : Impl} {K : Kind} {a br o : Nat} (h : moveOf impl K a br = some o) :
    Plain impl := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [moveOf] at h

/-! ## Positions -/

/-- First position of `v`. -/
def indexIn (v : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if x = v then some 0 else (indexIn v xs).map (· + 1)

theorem indexIn_get {v : Nat} {xs : List Nat} {a : Nat} (h : indexIn v xs = some a) :
    xs[a]? = some v := by
  induction xs generalizing a with
  | nil => cases h
  | cons x xs ih =>
    simp only [indexIn] at h
    split at h
    · cases h; rename_i e; simp [e]
    · obtain ⟨a', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using ih h'

theorem indexIn_none {v : Nat} {xs : List Nat} (h : indexIn v xs = none) : v ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [indexIn] at h
    split at h
    · cases h
    · rename_i e
      simp only [Option.map_eq_none_iff] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e' => e e'.symm, ih h⟩

theorem indexIn_unique {v : Nat} {xs : List Nat} {a b : Nat} (h : indexIn v xs = some a)
    (once : xs.count v = 1) (g : xs[b]? = some v) : b = a := by
  induction xs generalizing a b with
  | nil => cases g
  | cons x xs ih =>
    simp only [indexIn] at h
    split at h
    · rename_i e
      subst e
      cases h
      cases b with
      | zero => rfl
      | succ b =>
        simp only [List.getElem?_cons_succ] at g
        have := List.count_pos_iff.mpr (List.mem_of_getElem? g)
        simp only [List.count_cons_self] at once
        omega
    · rename_i e
      obtain ⟨a', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have once' : xs.count v = 1 := by
        rw [List.count_cons] at once
        simpa [beq_iff_eq, e] using once
      cases b with
      | zero => simp at g; exact absurd g e
      | succ b =>
        simp only [List.getElem?_cons_succ] at g
        rw [ih h' once' g]

/-! ## The local check -/

/-- One kind across one branch of a registry invocation. -/
def okBranch (T : Table) (impl : Impl) (args : List Nat) (i br t : Nat) (xs : List Nat)
    (K : Kind) : Bool :=
  match T K i with
  | none => T K t == none
  | some (v, r) =>
    match indexIn v args with
    | some a => args.count v == 1 &&
      match moveOf impl K a br with
      | some o =>
        match xs[o]? with
        | some u => xs.count u == 1 && T K t == some (u, r)
        | none => false
      | none => false
    | none => !xs.contains v && T K t == some (v, r)

/-- Every pointer a site consumes is the tracked one. -/
def needsOk (T : Table) (impl : Impl) (args : List Nat) (i : Nat) : Bool :=
  (needs impl).all fun (K, a) =>
    match T K i with
    | some (v, _) => args[a]? == some v
    | none => false

/-- One kind across a call. -/
def okCall (T : Table) (f : SFunc) (args xs : List Nat) (i : Nat) (K : Kind) : Bool :=
  let ps := f.params.map (·.1)
  match T K f.entry, T K i with
  | some (u, r'), some (v, r) =>
    ps.count u == 1 &&
    (match indexIn u ps with
     | some a => args[a]? == some v
     | none => false) &&
    match xs[r']? with
    | some w => xs.count w == 1 && T K (i + 1) == some (w, r)
    | none => false
  | none, some (v, r) => !args.contains v && !xs.contains v && T K (i + 1) == some (v, r)
  | none, none => T K (i + 1) == none
  | some _, none => false

/-- The check at statement `i`. -/
def okAt (T : Table) (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match viewAt p md i with
  | .ret args => Kind.all.all fun K =>
    match T K i with
    | some (v, r) => args[r]? == some v
    | none => true
  | .inv impl args brs => needsOk T impl args i &&
    (List.range brs.length).all fun br =>
      match brs[br]? with
      | some sb => Kind.all.all (okBranch T impl args i br (sb.target.getD (i + 1)) sb.results)
      | none => true
  | .call f args xs => Kind.all.all (okCall T f args xs i)
  | .none => true

/-- The whole program passes. -/
def check (T : Table) (p : Sierra) (md : Meta) : Bool :=
  (List.range p.stmts.size).all (okAt T p md)

/-! ## Soundness of the check -/

private theorem allKinds {f : Kind → Bool} (h : Kind.all.all f = true) (K : Kind) : f K = true :=
  List.all_eq_true.mp h K (Kind.mem_all K)

theorem branchTargets_get {i : Nat} {brs : List SBranch} {br t : Nat} {xs : List Nat}
    (h : (branchTargets i brs)[br]? = some (t, xs)) :
    ∃ sb, brs[br]? = some sb ∧ t = sb.target.getD (i + 1) ∧ xs = sb.results := by
  unfold branchTargets at h
  rw [List.getElem?_map] at h
  cases g : brs[br]? with
  | none => rw [g] at h; cases h
  | some sb =>
    rw [g] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨sb, rfl, h.1.symm, h.2.symm⟩

theorem not_mem_of_contains {v : Nat} {xs : List Nat} (h : (!xs.contains v) = true) : v ∉ xs := by
  simpa using h

/-- What `okBranch` gives for one kind, in Prop form. -/
inductive BranchCase (T : Table) (impl : Impl) (args : List Nat) (i br t : Nat) (xs : List Nat)
    (K : Kind) : Prop where
  /-- Not tracked here, nor at the target. -/
  | off : T K i = none → T K t = none → BranchCase T impl args i br t xs K
  /-- Tracked and consumed: it moves to output `o`. -/
  | moved {v r a o u : Nat} : T K i = some (v, r) → indexIn v args = some a → args.count v = 1 →
      moveOf impl K a br = some o → xs[o]? = some u → xs.count u = 1 → T K t = some (u, r) →
      BranchCase T impl args i br t xs K
  /-- Tracked and untouched. -/
  | kept {v r : Nat} : T K i = some (v, r) → indexIn v args = none → v ∉ xs →
      T K t = some (v, r) → BranchCase T impl args i br t xs K

theorem branchCase {T : Table} {impl : Impl} {args : List Nat} {i br t : Nat} {xs : List Nat}
    {K : Kind} (h : okBranch T impl args i br t xs K = true) : BranchCase T impl args i br t xs K := by
  cases hi : T K i with
  | none =>
    simp only [okBranch, hi, beq_iff_eq] at h
    exact .off hi h
  | some vr =>
    obtain ⟨v, r⟩ := vr
    cases ha : indexIn v args with
    | none =>
      simp only [okBranch, hi, ha, Bool.and_eq_true, beq_iff_eq] at h
      exact .kept hi ha (not_mem_of_contains h.1) h.2
    | some a =>
      simp only [okBranch, hi, ha, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨once, h⟩ := h
      cases ho : moveOf impl K a br with
      | none => simp [ho] at h
      | some o =>
        simp only [ho] at h
        cases hu : xs[o]? with
        | none => simp [hu] at h
        | some u =>
          simp only [hu, Bool.and_eq_true, beq_iff_eq] at h
          exact .moved hi ha once ho hu h.1 h.2

/-- The index vector after one branch of a registry invocation. -/
def advance (T : Table) (impl : Impl) (args : List Nat) (i br : Nat) (vals outs : List Value)
    (k : Kind → Nat) : Kind → Nat := fun K =>
  match T K i with
  | some (v, _) =>
    match indexIn v args with
    | some _ => k K + step impl K br vals outs
    | none => k K
  | none => k K

/-- The branch invariant, shared by plain and strengthened sites. -/
theorem branch_step {T : Table} {impl : Impl} {args : List Nat} {i br t : Nat} {xs : List Nat}
    (ok : ∀ K, okBranch T impl args i br t xs K = true)
    {b : Kind → Felt} {ctx : RunContext} {vals outs : List Value} {V : Refine.Env Value}
    {k : Kind → Nat} (get : V.get args = some vals) (len : outs.length = xs.length)
    (rel : (∃ K v r, T K i = some (v, r) ∧ v ∈ args) → (impl.sem ctx).rel br vals outs)
    (inv : Inv T b i V k) :
    Same T i t ∧ (∀ K, k K ≤ advance T impl args i br vals outs k K) ∧
      (∀ K, T K i = none → advance T impl args i br vals outs k K = k K) ∧
      Inv T b t ((V.drop args).setAll xs outs) (advance T impl args i br vals outs k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K
    rcases branchCase (ok K) with ⟨hi, ht⟩ | ⟨hi, -, -, -, -, -, ht⟩ | ⟨hi, -, -, ht⟩ <;>
      simp [hi, ht]
  · intro K
    unfold advance
    split
    · split <;> omega
    · exact Nat.le_refl _
  · intro K hK
    unfold advance
    rw [hK]
  · intro K u r hu
    rcases branchCase (ok K) with ⟨hi, ht⟩ | @⟨v, r0, a, o, u', hi, ha, once, ho, hu', once', ht⟩ |
        @⟨v, r0, hi, ha, notx, ht⟩
    · rw [ht] at hu; cases hu
    · rw [ht] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have olt : o < outs.length := by
        rw [len]; exact (List.getElem?_eq_some_iff.mp hu').1
      rw [find_setAll_at once' hu' olt]
      obtain ⟨x, hx, hv⟩ := get_index get (indexIn_get ha)
      rw [inv K v r0 hi] at hx
      cases hx
      have relI := rel ⟨K, v, r0, hi, List.mem_of_getElem? (indexIn_get ha)⟩
      have ad : advance T impl args i br vals outs k K = k K + step impl K br vals outs := by
        simp [advance, hi, ha]
      rw [ad, move_sound ho relI hv, chain_add]
    · rw [ht] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have ad : advance T impl args i br vals outs k K = k K := by simp [advance, hi, ha]
      rw [ad, find_setAll_not notx, find_drop_not (indexIn_none ha)]
      exact inv K _ _ hi

theorem post_holds {T : Table} {impl : Impl} {args : List Nat} {i br : Nat}
    (need : needsOk T impl args i = true)
    {F : AirFns} {b : Kind → Felt} {H : Heap} {vals outs : List Value} {V : Refine.Env Value}
    {k : Kind → Nat} (get : V.get args = some vals) (inv : Inv T b i V k)
    (con : Contracts F H b k (advance T impl args i br vals outs k)) :
    Post impl F H br vals outs := by
  intro K a mem p hp j lt
  have h := List.all_eq_true.mp need (K, a) mem
  cases hi : T K i with
  | none => simp [hi] at h
  | some vr =>
    obtain ⟨v, r⟩ := vr
    simp only [hi, beq_iff_eq] at h
    obtain ⟨x, hx, hv⟩ := get_index get h
    rw [inv K v r hi] at hx
    cases hx
    rw [hp] at hv
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hv
    subst hv
    cases ha : indexIn v args with
    | none => exact absurd (List.mem_of_getElem? h) (indexIn_none ha)
    | some a' =>
      have ad : advance T impl args i br vals outs k K = k K + step impl K br vals outs := by
        simp [advance, hi, ha]
      have inst := con K (k K + j) (Nat.le_add_right _ _) (by rw [ad]; omega)
      rw [← chain_add] at inst
      exact inst

/-- What `okCall` gives for one kind, in Prop form. -/
inductive CallCase (T : Table) (f : SFunc) (args xs : List Nat) (i : Nat) (K : Kind) : Prop where
  /-- Untracked in caller and callee. -/
  | off : T K f.entry = none → T K i = none → T K (i + 1) = none → CallCase T f args xs i K
  /-- Passed to the callee and returned. -/
  | passed {u r' v r a w : Nat} : T K f.entry = some (u, r') → T K i = some (v, r) →
      (f.params.map (·.1)).count u = 1 → indexIn u (f.params.map (·.1)) = some a →
      args[a]? = some v → xs[r']? = some w → xs.count w = 1 → T K (i + 1) = some (w, r) →
      CallCase T f args xs i K
  /-- Kept by the caller across the call. -/
  | kept {v r : Nat} : T K f.entry = none → T K i = some (v, r) → v ∉ args → v ∉ xs →
      T K (i + 1) = some (v, r) → CallCase T f args xs i K

theorem callCase {T : Table} {f : SFunc} {args xs : List Nat} {i : Nat} {K : Kind}
    (h : okCall T f args xs i K = true) : CallCase T f args xs i K := by
  cases he : T K f.entry with
  | none =>
    cases hi : T K i with
    | none =>
      simp only [okCall, he, hi, beq_iff_eq] at h
      exact .off he hi h
    | some vr =>
      obtain ⟨v, r⟩ := vr
      simp only [okCall, he, hi, Bool.and_eq_true, beq_iff_eq] at h
      exact .kept he hi (not_mem_of_contains h.1.1) (not_mem_of_contains h.1.2) h.2
  | some ur =>
    obtain ⟨u, r'⟩ := ur
    cases hi : T K i with
    | none => simp [okCall, he, hi] at h
    | some vr =>
      obtain ⟨v, r⟩ := vr
      simp only [okCall, he, hi, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨once, pos⟩, h⟩ := h
      cases ha : indexIn u (f.params.map (·.1)) with
      | none => simp [ha] at pos
      | some a =>
        simp only [ha, beq_iff_eq] at pos
        cases hw : xs[r']? with
        | none => simp [hw] at h
        | some w =>
          simp only [hw, Bool.and_eq_true, beq_iff_eq] at h
          exact .passed he hi once ha pos hw h.1 h.2

theorem okAt_covers {T : Table} {p : Sierra} {md : Meta} {i : Nat} (F : AirFns)
    (ok : okAt T p md i = true) :
    Covers F T (strictMeaning p md) (contractMeaning p md F) i := by
  unfold okAt at ok
  split at ok
  · rename_i args hv
    have hs := view_ret hv
    unfold Covers
    rw [hs]
    refine ⟨by simp [contractMeaning, hv, hs], ?_⟩
    intro K v r hK
    have h := allKinds ok K
    simp only [hK, beq_iff_eq] at h
    exact h
  · rename_i impl args brs hv
    simp only [Bool.and_eq_true] at ok
    obtain ⟨need, branches⟩ := ok
    have src := view_inv hv
    obtain ⟨sem, hs, plain⟩ := strict_inv src
    have branchOk : ∀ br sb, brs[br]? = some sb →
        ∀ K, okBranch T impl args i br (sb.target.getD (i + 1)) sb.results K = true := by
      intro br sb g K
      have lt : br < brs.length := (List.getElem?_eq_some_iff.mp g).1
      have h := List.all_eq_true.mp branches br (List.mem_range.mpr lt)
      simp only [g] at h
      exact allKinds h K
    unfold Covers
    rw [hs]
    simp only
    by_cases e : (needs impl).isEmpty = true
    · refine ⟨sem, by simp [contractMeaning, hv, e, hs], fun _ => rfl, ?_⟩
      intro b H br vals outs t xs V k get typed rel target len inv
      obtain ⟨sb, g, rfl, rfl⟩ := branchTargets_get target
      have relI : (∃ K v r, T K i = some (v, r) ∧ v ∈ args) → (impl.sem H).rel br vals outs := by
        rintro ⟨K, v, r, hi, mem⟩
        rcases branchCase (branchOk br sb g K) with ⟨hi', -⟩ | ⟨-, -, -, ho, -, -, -⟩ |
            ⟨hi', ha, -, -⟩
        · rw [hi] at hi'; cases hi'
        · rw [← plain (plain_of_move ho)]; exact rel
        · rw [hi] at hi'
          simp only [Option.some.injEq, Prod.mk.injEq] at hi'
          obtain ⟨rfl, rfl⟩ := hi'
          exact absurd mem (indexIn_none ha)
      obtain ⟨same, up, off, inv'⟩ := branch_step (branchOk br sb g) get len relI inv
      exact ⟨same, _, up, off, inv', fun _ => rel⟩
    · have ne : (needs impl).isEmpty = false := by simpa using e
      have eq := plain (plain_of_needs ne)
      subst eq
      refine ⟨strengthen impl F, by simp [contractMeaning, hv, ne], fun _ => rfl, ?_⟩
      intro b H br vals outs t xs V k get typed rel target len inv
      obtain ⟨sb, g, rfl, rfl⟩ := branchTargets_get target
      obtain ⟨same, up, off, inv'⟩ := branch_step (branchOk br sb g) get len (fun _ => rel) inv
      exact ⟨same, _, up, off, inv', fun con =>
        ⟨rel, post_holds need get inv con⟩⟩
  · rename_i f args xs hv
    have hs := view_call hv
    unfold Covers
    rw [hs]
    simp only
    refine ⟨by simp [contractMeaning, hv, hs], ?_, ?_, ?_⟩
    · intro K
      rcases callCase (allKinds ok K) with ⟨-, hi, ht⟩ | ⟨-, hi, -, -, -, -, -, ht⟩ |
          ⟨-, hi, -, -, ht⟩ <;> simp [hi, ht]
    · intro K hK
      rcases callCase (allKinds ok K) with ⟨he, -, -⟩ | ⟨-, hi, -, -, -, -, -, -⟩ |
          ⟨he, -, -, -, -⟩
      · exact he
      · rw [hK] at hi; cases hi
      · exact he
    · intro b V k vals get inv
      constructor
      · intro K u r' hu
        rcases callCase (allKinds ok K) with ⟨he, -, -⟩ |
            @⟨u', r'', v, r, a, w, he, hi, once, ha, pos, -, -, -⟩ | ⟨he, -, -, -, -⟩
        · rw [he] at hu; cases hu
        · rw [he] at hu
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨x, hx, hval⟩ := get_index get pos
          rw [inv K v r hi] at hx
          cases hx
          have lt : a < vals.length := by
            rw [get_length get]; exact (List.getElem?_eq_some_iff.mp pos).1
          unfold Env.ofList
          rw [find_setAll_at once (indexIn_get ha) lt, hval]
        · rw [he] at hu; cases hu
      · intro rets c rlen rets_ok offs ups K w r hw
        rcases callCase (allKinds ok K) with ⟨-, -, ht⟩ |
            @⟨u, r', v, r0, a, w', he, hi, -, -, -, hw', once, ht⟩ |
            @⟨v, r0, he, hi, nargs, nxs, ht⟩
        · rw [ht] at hw; cases hw
        · rw [ht] at hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          have lt : r' < rets.length := by
            rw [rlen]; exact (List.getElem?_eq_some_iff.mp hw').1
          rw [find_setAll_at once hw' lt]
          exact rets_ok K u r' he
        · rw [ht] at hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          rw [find_setAll_not nxs, find_drop_not nargs, inv K _ _ hi, offs K he]
  · rename_i hv
    unfold Covers
    rw [view_none hv]
    trivial

theorem strict_none {p : Sierra} {md : Meta} {i : Nat} (h : p.stmts.size ≤ i) :
    strictMeaning p md i = none := by
  have g : p.stmts[i]? = none := by simp [h]
  apply view_none
  simp [viewAt, g]

/-- **The check gives the local obligation at every statement.** -/
theorem check_covers {T : Table} {p : Sierra} {md : Meta} (F : AirFns)
    (ok : check T p md = true) (i : Nat) :
    Covers F T (strictMeaning p md) (contractMeaning p md F) i := by
  by_cases lt : i < p.stmts.size
  · exact okAt_covers F (List.all_eq_true.mp ok i (List.mem_range.mpr lt))
  · unfold Covers
    rw [strict_none (Nat.le_of_not_lt lt)]
    trivial

/-! ## The lifted program -/

/-- **Contract-conditional semantics.** Every returning execution of the
checked semantics from a statement whose tracked pointers hold the segment
bases returns pointers at instance indices `c`, and is an execution of
`contractMeaning` once the AIR contract holds below `c`. -/
def Lifted (T : Table) (p : Sierra) (md : Meta) : Prop :=
  ∀ (F : AirFns) (ctx : RunContext) (e : Nat) (V : Refine.Env Value) (vs : List Value)
    (b : Kind → Felt),
    (∀ K v r, T K e = some (v, r) → V.find? v = some [b K]) →
    Returns (strictMeaning p md) ctx e V vs →
    ∃ c : Kind → Nat, RetOK T b e vs c ∧
      (Contracts F ctx.heap b (fun _ => 0) c → Returns (contractMeaning p md F) ctx e V vs)

/-- **`check_sound_under`.** A successful provenance check lifts every
returning execution of the semantics of `check_sound`. -/
theorem check_sound_under {T : Table} {p : Sierra} {md : Meta} (ok : check T p md = true) :
    Lifted T p md := by
  intro F ctx e V vs b entry run
  have inv : Inv T b e V (fun _ => 0) := by
    intro K v r h
    rw [entry K v r h, chain_zero]
  obtain ⟨c, -, -, rets, run'⟩ := lift (check_covers F ok) run b (fun _ => 0) inv
  exact ⟨c, rets, run'⟩

/-! ## Computing the table (untrusted) -/

/-- The builtin kind of a Sierra type, by its plain declaration. -/
def kindOf (p : Sierra) (ty : Nat) : Option Kind :=
  Kind.all.find? fun K => plainType p ty K.typeName

/-- A function's own pointer of kind `K`: its unique parameter and return position. -/
def seedOf (p : Sierra) (K : Kind) (f : SFunc) : Option (Nat × Nat) :=
  let ps := f.params.filter fun pt => kindOf p pt.2 == some K
  let rs := (List.range f.rets.length).filter fun r => (f.rets[r]?.bind (kindOf p)) == some K
  match ps, rs with
  | [(u, _)], [r] => some (u, r)
  | _, _ => none

/-- Successor assignments of one statement for one kind. -/
def succs (p : Sierra) (md : Meta) (K : Kind) (seeds : Array (Option (Nat × Nat))) (i : Nat)
    (cur : Nat × Nat) : List (Nat × (Nat × Nat)) :=
  let (v, r) := cur
  match viewAt p md i with
  | .inv impl args brs => (List.range brs.length).filterMap fun br => do
    let sb ← brs[br]?
    let t := sb.target.getD (i + 1)
    match indexIn v args with
    | some a =>
      let o ← moveOf impl K a br
      let u ← sb.results[o]?
      pure (t, (u, r))
    | none => pure (t, (v, r))
  | .call f _ xs =>
    match (seeds[f.entry]?).getD none with
    | some (_, r') => match xs[r']? with
      | some w => [(i + 1, (w, r))]
      | none => []
    | none => [(i + 1, (v, r))]
  | _ => []

/-- Worklist propagation; each cell is assigned at most once. -/
def propagate (p : Sierra) (md : Meta) (K : Kind) (seeds : Array (Option (Nat × Nat))) :
    Nat → Array (Option (Nat × Nat)) → List Nat → Array (Option (Nat × Nat))
  | 0, arr, _ => arr
  | _, arr, [] => arr
  | fuel + 1, arr, i :: rest =>
    match (arr[i]?).getD none with
    | none => propagate p md K seeds fuel arr rest
    | some cur =>
      let (arr', new) := (succs p md K seeds i cur).foldl (fun (acc : Array (Option (Nat × Nat)) × List Nat) (tv : Nat × (Nat × Nat)) =>
        let (a, ns) := acc
        if tv.1 < a.size && (a[tv.1]?).getD none == none then (a.set! tv.1 (some tv.2), tv.1 :: ns)
        else (a, ns)) (arr, [])
      propagate p md K seeds fuel arr' (new ++ rest)

/-- The computed table of one kind. -/
def buildKind (p : Sierra) (md : Meta) (K : Kind) : Array (Option (Nat × Nat)) :=
  let n := p.stmts.size
  let init : Array (Option (Nat × Nat)) := Array.replicate n none
  let seeds := p.funcs.foldl (fun (a : Array (Option (Nat × Nat))) f =>
    match seedOf p K f with
    | some s => if f.entry < a.size then a.set! f.entry (some s) else a
    | none => a) init
  let starts := p.funcs.map (·.entry)
  propagate p md K seeds (n + p.funcs.length + 1) seeds starts

/-- Computed tables for every kind. -/
structure Tables where
  /-- Per kind, per statement. -/
  get : Kind → Array (Option (Nat × Nat))

/-- The table as a function. -/
def Tables.T (tb : Tables) : Table := fun K i => ((tb.get K)[i]?).getD none

/-- Build all kinds. -/
def build (p : Sierra) (md : Meta) : Tables :=
  let pe := buildKind p md .pedersen
  let po := buildKind p md .poseidon
  let bw := buildKind p md .bitwise
  let ec := buildKind p md .ecOp
  let r9 := buildKind p md .rc96
  let am := buildKind p md .addMod
  let mm := buildKind p md .mulMod
  ⟨fun | .pedersen => pe | .poseidon => po | .bitwise => bw | .ecOp => ec | .rc96 => r9
       | .addMod => am | .mulMod => mm⟩

/-! ## Report rows -/

/-- Contract-conditional rows: statement, scope and the contract kinds it needs. -/
def contractRows (T : Table) (p : Sierra) (md : Meta) (r : Report) :
    List (Nat × ProofScope × List Kind) :=
  if check T p md then
    r.uses.filterMap fun (i, s) =>
      match sourceAt p md i with
      | some (impl, _, _) =>
        if !(needs impl).isEmpty && ProofScope.classify impl == some s then
          some (i, s, (needs impl).map (·.1))
        else none
      | none => none
  else []

/-- What a contract row asserts at its statement. -/
def SiteHolds (T : Table) (p : Sierra) (md : Meta) (i : Nat) (s : ProofScope) (ks : List Kind) :
    Prop :=
  Lifted T p md ∧ ∃ impl args brs, sourceAt p md i = some (impl, args, brs) ∧
    ProofScope.classify impl = some s ∧ ks = (needs impl).map (·.1) ∧ (needs impl) ≠ [] ∧
    ∀ F, contractMeaning p md F i = some (.invoke (strengthen impl F) args (branchTargets i brs))

/-- **`contract_discharged`.** Each contract row names an obligation the
kernel reported, the scope of its builtin site, exactly the contracts the
site uses, and the lifted, strengthened semantics at that statement. -/
theorem contract_discharged {T : Table} {p : Sierra} {md : Meta} {r : Report} {i : Nat}
    {s : ProofScope} {ks : List Kind} (mem : (i, s, ks) ∈ contractRows T p md r) :
    (i, s) ∈ r.uses ∧ SiteHolds T p md i s ks := by
  unfold contractRows at mem
  split at mem
  · rename_i ok
    obtain ⟨⟨j, t⟩, used, h⟩ := List.mem_filterMap.mp mem
    simp only at h
    split at h
    · rename_i impl args brs src
      split at h
      · rename_i cond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at cond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨used, check_sound_under ok, impl, args, brs, src, cond.2, rfl, ?_, fun F => ?_⟩
        · intro e; rw [e] at cond; simp at cond
        · simp [contractMeaning, view_of_source src, cond.1]
      · cases h
    · cases h
  · simp at mem

/-! ## The strengthened sites give the libfunc results -/

/-- A builtin record site in the lifted semantics computes the contract function. -/
theorem strengthen_builtin {F : AirFns} {op : Builtin} {ctx : RunContext} {b : Nat}
    {p : Felt} {xs : Value} {ws : List Value}
    (h : (strengthen (.builtin op) F ctx).rel b ([p] :: Sierra.singles xs) ws) :
    (builtinKind op).Instance F ctx.heap p ∧ (Sierra.builtin op ctx.heap).rel b ([p] :: Sierra.singles xs) ws := by
  obtain ⟨rel, post⟩ := h
  refine ⟨?_, rel⟩
  have := post (builtinKind op) 0 (by simp [needs]) p rfl 0 (by simp [step])
  simpa [add_ofNat'_zero] using this

/-- With the Pedersen contract the site output is `F.pedersen` of the actual inputs. -/
theorem strengthen_pedersen {F : AirFns} {ctx : RunContext} {b : Nat} {p x y : Felt}
    {ws : List Value}
    (h : (strengthen (.builtin .pedersen) F ctx).rel b [[p], [x], [y]] ws) :
    b = 0 ∧ ws = [p + Felt.ofNat' Builtin.pedersen.width] :: Sierra.singles (F.pedersen [x, y]) := by
  obtain ⟨inst, rel⟩ := strengthen_builtin (xs := [x, y]) h
  exact Sierra.builtin_result inst rel

/-- A RangeCheck96 verification in the lifted semantics bounds its value. -/
theorem strengthen_u96 {F : AirFns} {ctx : RunContext} {b : Nat} {r x : Felt} {ws : List Value}
    (h : (strengthen .u96Verify F ctx).rel b [[r], [x]] ws) : x.val < 2 ^ 96 := by
  obtain ⟨rel, post⟩ := h
  have inst := post .rc96 0 (by simp [needs]) r rfl 0 (by simp [step])
  simp only [add_zero_mul] at inst
  exact Sierra.Circuit.verify_bound rel inst

end HairyCairoChecker.V1.Provenance
