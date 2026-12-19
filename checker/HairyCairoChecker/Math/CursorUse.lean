import HairyCairoChecker.Math.LocalToken
import HairyCairoSpec.Refine.MathStoreCursor

/-! # Following one stored cursor to its next use

Follow the single successor at each intervening instruction. The variable
must remain live at the shifted reference without being consumed or
redefined. At its first use, independently check the nominal slot in the
owner's returns, a callee's parameters, a store, or a supported verifier.
No claim is made about the execution of that consumer.
-/

namespace HairyCairoChecker.Math.StoreCursor

open HairyCairoSpec HairyCairoSpec.Refine V1
open HairyCairoSpec.Math.StoreCursor

/-- Exact specialization and the particular instance of its operands. -/
structure Instance where
  /-- Concrete store libfunc ID. -/
  libfunc : Nat
  /-- Concrete builtin type ID. -/
  ty : Nat
  /-- Builtin generic ID. -/
  kind : String
  /-- Variable consumed at this invocation. -/
  input : Nat
  /-- Name of the replacement, possibly reusing the input's name. -/
  output : Nat
  /-- Physical operands at the store. -/
  access : Access
  deriving DecidableEq, Repr

private def arity (bs : List SBranch) (n : Nat) : Bool :=
  bs.map (fun b => (b.target, b.results.length)) == [(none,n)]

private def argument (p : V1.Sierra) (q : Instance) (d : V1.Decl)
    (xs : List Nat) (bs : List SBranch) (k : Nat) : Bool := Id.run do
  match d.generic with
  | "function_call" =>
    let [a] := d.args | return false
    let [("UserFunc", _)] := (a.getObj?.toOption.map (·.toList)).getD [] | return false
    let some f := calleeOf p d | return false
    return (p.funcs.filter (·.id == f.id)).length == 1 && xs.length == f.params.length &&
      arity bs f.rets.length && (f.params[k]?.map Prod.snd) == some q.ty
  | "store_temp" =>
    return xs.length == 1 && k == 0 && arity bs 1 && Frame.argument d == some q.ty
  | "store_local" =>
    return xs.length == 2 && k == 1 && arity bs 1 && Frame.argument d == some q.ty
  | "u96_guarantee_verify" =>
    return d.args.isEmpty && xs.length == 2 && arity bs 1 && k == 0 && q.kind == "RangeCheck96"
  | "circuit_failure_guarantee_verify" =>
    return d.args.isEmpty && xs.length == 5 && arity bs 3 &&
      ((k == 0 && q.kind == "RangeCheck96") || (k == 1 && q.kind == "MulMod"))
  | _ => return false

/-- The actual consumer's arguments, only when the exact occupied slot
is of this cursor's type. A separate multiplicity check requires one use. -/
def consumer (p : V1.Sierra) (q : Instance) (i : Nat) : Option (List Nat) := do
  match ← p.stmts[i]? with
  | .ret xs =>
    let [f] := p.funcs.filter (·.entry == Messages.owner p i) | none
    guard (xs.length == f.rets.length && f.rets[xs.idxOf q.output]? == some q.ty)
    return xs
  | .invoke lf xs bs =>
    guard (argument p q (← p.libfuncs.lookup lf) xs bs (xs.idxOf q.output))
    return xs

/-- Crossing a statement requires a unique forward edge in the same
function, and an exact reference shift by that edge's certified AP delta. -/
def advance (p : V1.Sierra) (t : Cert) (r : Report) (q : Instance) (i : Nat) : Option Nat := do
  let .invoke _ xs [branch] ← p.stmts[i]? | none
  let j := branch.target.getD (i+1)
  guard (i < j && Messages.owner p i == Messages.owner p j &&
    !xs.contains q.output && !branch.results.contains q.output)
  let [edge] := (← t.stmts[i]?).branches | none
  let delta ← edge.apChange
  let ref ← LocalStore.binding r i q.output
  guard (LocalStore.binding r j q.output == some (ref.shift delta))
  return j

/-- The path consists entirely of non-consuming steps before its endpoint. -/
inductive Path (p : V1.Sierra) (t : Cert) (r : Report) (q : Instance) : Nat → Nat → Prop where
  /-- The next statement itself consumes the cursor. -/
  | here (i : Nat) : Path p t r q i i
  /-- Continue past a non-consuming statement. -/
  | more {i j k : Nat} (edge : advance p t r q i = some j) (tail : Path p t r q j k) :
      Path p t r q i k

/-- A search budget bounds the work on malformed artifacts. -/
def findUse (p : V1.Sierra) (t : Cert) (r : Report) (q : Instance) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if (consumer p q i).any (fun xs => xs.count q.output == 1) then some i
    else (advance p t r q i).bind (findUse p t r q n)

variable {p : V1.Sierra} {t : Cert} {r : Report} {q : Instance} {i j : Nat}

theorem reaches {n : Nat} (ok : findUse p t r q n i = some j) :
    Path p t r q i j ∧ ∃ xs, consumer p q j = some xs ∧ xs.count q.output = 1 := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [findUse] at ok
    split at ok
    · rename_i used
      cases ok
      exact ⟨.here _, by simpa only [Option.any_eq_true, beq_iff_eq] using used⟩
    · obtain ⟨k, pass, tail⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨.more pass (ih tail).1, (ih tail).2⟩

/-- No intervening edge can consume or redefine this result. The live
reference after it is exactly the shifted input reference. -/
theorem unspent (h : advance p t r q i = some j) :
    i < j ∧ Messages.owner p i = Messages.owner p j ∧
      ∃ lf xs branch st edge delta ref,
        p.stmts[i]? = some (.invoke lf xs [branch]) ∧ j = branch.target.getD (i+1) ∧
        q.output ∉ xs ∧ q.output ∉ branch.results ∧
        t.stmts[i]? = some st ∧ st.branches = [edge] ∧ edge.apChange = some delta ∧
        LocalStore.binding r i q.output = some ref ∧
        LocalStore.binding r j q.output = some (ref.shift delta) := by
  unfold advance at h
  obtain ⟨_, stmt, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  next lf xs branch =>
    obtain ⟨_, fresh, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st, cert, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    next edge one =>
      obtain ⟨delta, ap, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ref, live, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, shifted, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      simp [guard] at fresh shifted
      exact ⟨fresh.1, fresh.2.1, lf, xs, branch, st, edge, delta, ref, stmt, rfl,
        fresh.2.2.1, fresh.2.2.2, cert, one, ap, live, shifted⟩

private theorem firstUse {xs : List Nat} (h : Path p t r q i j)
    (used : consumer p q i = some xs) (one : xs.count q.output = 1) : i = j := by
  cases h with
  | here => rfl
  | more edge _ =>
    obtain ⟨_, _, _, args, _, _, _, _, _, stmt, _, none, _⟩ := unspent edge
    simp only [consumer, stmt, Option.bind_eq_bind, Option.bind_some] at used
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp used
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp [List.count_eq_zero_of_not_mem none] at one

/-- A returned path cannot skip an earlier use, and there is no second
eligible endpoint for the same stored value. -/
theorem unique {k : Nat} {xs ys : List Nat}
    (x : Path p t r q i j) (a : consumer p q j = some xs) (hx : xs.count q.output = 1)
    (y : Path p t r q i k) (b : consumer p q k = some ys) (hy : ys.count q.output = 1) :
    j = k := by
  induction x with
  | here => exact firstUse y a hx
  | more edge path ih =>
    cases y with
    | here => exact (firstUse (.more edge path) b hy).symm
    | more other rest =>
      cases Option.some.inj (edge.symm.trans other)
      exact ih a rest

end HairyCairoChecker.Math.StoreCursor
