import HairyCairoChecker.Math.LocalToken

/-! # Nominal source of a local store

Restrict the proof to a fallthrough producer and a path with no other
entry. Check the exact nominal result and its certified reference, every
intervening AP shift, and the reference consumed at the store.
-/

namespace HairyCairoChecker.Math.LocalStore

open HairyCairoSpec HairyCairoSpec.Refine V1

private def exactArg (a : Lean.Json) : Option Nat := do
  let [("Type", _)] := (← a.getObj?.toOption).toList | none
  typeArg a

private def plain (p : V1.Sierra) (name : String) : Option Nat := do
  let [(id, _)] := p.types.filter fun (_, d) => d.generic == name && d.args.isEmpty | none
  return id

/-- The fallthrough result types and arities of supported producers.
Other branches are not used to infer a stored operand. -/
def outputTypes (p : V1.Sierra) (d : V1.Decl) (argc branches : Nat) : Option (List Nat) := do
  match d.generic with
  | "array_snapshot_pop_front" =>
    guard (argc == 1 && branches == 2)
    Frame.snapshotPop p (← Frame.argument d)
  | "unbox" =>
    guard (argc == 1 && branches == 1)
    let ty ← Frame.argument d
    discard <| Frame.boxId p ty
    return [ty]
  | "struct_deconstruct" =>
    guard (argc == 1 && branches == 1)
    return (← Struct.record p (← Frame.argument d)).2
  | "enum_match" | "enum_match_v2" =>
    let e ← p.types.lookup (← Frame.argument d)
    let u :: variants := e.args | none
    let [("UserType", user)] := (← u.getObj?.toOption).toList | none
    discard <| (magnitudeOfJson (← (user.getObjVal? "id").toOption)).toOption
    guard (e.generic == "Enum" && argc == 1 && branches == variants.length)
    let first :: _ ← variants.mapM exactArg | none
    return [first]
  | "dup" | "store_temp" =>
    let ty ← Frame.argument d
    guard (argc == 1 && branches == 1)
    if d.generic == "dup" then
      guard ((Automatic.properties p ty).any fun flags => flags[2]? == some true)
      return [ty, ty]
    return [ty]
  | "function_call" =>
    let [arg] := d.args | none
    let [("UserFunc", _)] := (← arg.getObj?.toOption).toList | none
    let f ← calleeOf p d
    guard (argc == f.params.length && branches == 1)
    return f.rets
  | "u32_overflowing_add" | "u64_overflowing_add" =>
    guard (d.args.isEmpty && argc == 3 && branches == 2)
    return [← plain p "RangeCheck", ← plain p (if d.generic == "u32_overflowing_add" then "u32" else "u64")]
  | _ => none

/-- The variable, producer and output position together identify a result. -/
structure Source where
  /-- Input variable number. -/
  var : Nat
  /-- Definition supplying this exact use. -/
  producer : Nat
  /-- Position among the fallthrough results. -/
  position : Nat
  deriving DecidableEq, Repr

private def output (p : V1.Sierra) (i x : Nat) : Option Nat := do
  let .invoke _ _ (⟨none, ids⟩ :: _) ← p.stmts[i]? | none
  guard (ids.contains x && ids.Nodup)
  return ids.idxOf x

/-- Candidate selection only. The checked claims below bind all fields. -/
def sourceFor (p : V1.Sierra) (k : Token) (x : Nat) : Option Source := do
  let indices := List.range' k.plan.stop (k.store - k.plan.stop)
  let i ← indices.reverse.find? fun j => (output p j x).isSome
  return ⟨x, i, ← output p i x⟩

private def destinations : SStmt → List Nat
  | .ret _ => []
  | .invoke _ _ bs => bs.filterMap (·.target)

private def first (p : V1.Sierra) (src : Source) : Option (List Nat × List Nat) := do
  let .invoke lf args (⟨none, ids⟩ :: other) ← p.stmts[src.producer]? | none
  guard (ids.Nodup && other.all (·.target.isSome))
  let types ← outputTypes p (← p.libfuncs.lookup lf) args.length (other.length+1)
  guard (ids.length == types.length)
  return (ids, types)

private def reference (t : Cert) (src : Source) : Option RefExpr := do
  let st ← t.stmts[src.producer]?
  (← st.branches.head?).refsOut[src.position]?

private def carries (p : V1.Sierra) (t : Cert) (r : Report) (x i : Nat) : Bool :=
  match p.stmts[i]?, t.stmts[i]?, binding r i x with
  | some (.invoke _ args (⟨none, ids⟩ :: other)), some st, some ref =>
    !args.contains x && !ids.contains x && other.all (·.target.isSome) &&
      (st.branches.head?.bind (·.apChange)).any fun delta =>
        binding r (i+1) x == some (ref.shift delta)
  | _, _, _ => false

/-- Exact output type, no alternative route into the suffix, no reuse
or redefinition of the source variable and no stale AP reference. -/
def Provenance (p : V1.Sierra) (t : Cert) (r : Report) (k : Token) (src : Source)
    (ty : Nat := k.item.ty) : Prop :=
  k.plan.stop < src.producer ∧ src.producer < k.store ∧
    (first p src).bind (fun data => data.1[src.position]?) = some src.var ∧
    (first p src).bind (fun data => data.2[src.position]?) = some ty ∧
    (reference t src).isSome ∧ binding r (src.producer+1) src.var = reference t src ∧
    (p.stmts.toList.flatMap destinations).all (fun j => j ≤ src.producer || k.store < j) ∧
    (List.range' (src.producer+1) (k.store-(src.producer+1))).all (carries p t r src.var)

instance (p : V1.Sierra) (t : Cert) (r : Report) (k : Token) (src : Source) (ty : Nat) :
    Decidable (Provenance p t r k src ty) := by
  unfold Provenance
  infer_instance

variable {p : V1.Sierra} {t : Cert} {r : Report} {k : Token} {src : Source} {ty : Nat}

theorem no_join (h : Provenance p t r k src ty) {lf args bs}
    (inv : SStmt.invoke lf args bs ∈ p.stmts.toList) {b : SBranch} (br : b ∈ bs)
    {j : Nat} (taken : b.target = some j) : j ≤ src.producer ∨ k.store < j := by
  have hit : j ∈ p.stmts.toList.flatMap destinations :=
    List.mem_flatMap.mpr ⟨_, inv, List.mem_filterMap.mpr ⟨b, br, taken⟩⟩
  simpa using List.all_eq_true.mp h.2.2.2.2.2.2.1 j hit

/-- The named result and the declared type occupy the same position
in the fallthrough of this actual invocation. -/
theorem producer (h : Provenance p t r k src ty) :
    ∃ lf args ids bs d tys,
      p.stmts[src.producer]? = some (.invoke lf args (⟨none, ids⟩ :: bs)) ∧
      p.libfuncs.lookup lf = some d ∧
      outputTypes p d args.length (bs.length+1) = some tys ∧
      ids[src.position]? = some src.var ∧ tys[src.position]? = some ty := by
  obtain ⟨_, _, left, right, _⟩ := h
  obtain ⟨⟨ids, tys⟩, found, x⟩ := Option.bind_eq_some_iff.mp left
  rw [found, Option.bind_some] at right
  unfold first at found
  obtain ⟨st, inv, part⟩ := Option.bind_eq_some_iff.mp found
  split at part <;> try contradiction
  next lf args vs tail =>
    obtain ⟨_, _, part⟩ := Option.bind_eq_some_iff.mp part
    obtain ⟨d, decl, part⟩ := Option.bind_eq_some_iff.mp part
    obtain ⟨ys, typed, part⟩ := Option.bind_eq_some_iff.mp part
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp part
    cases eq
    exact ⟨lf, args, ids, tail, d, tys, inv, decl, typed, x, right⟩

/-- The reference starts at the certified fallthrough output position. -/
theorem at_origin (h : Provenance p t r k src ty) :
    ∃ st br ref, t.stmts[src.producer]? = some st ∧ st.branches.head? = some br ∧
      br.refsOut[src.position]? = some ref ∧ binding r (src.producer+1) src.var = some ref := by
  obtain ⟨_, _, _, _, present, same, _⟩ := h
  obtain ⟨ref, eq⟩ := Option.isSome_iff_exists.mp present
  rw [eq] at same
  obtain ⟨st, key, found⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨br, branch, output⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨st, br, ref, key, branch, output, same⟩

/-- The input is neither used nor reintroduced on the fallthrough
suffix, and it moves by exactly the certified AP adjustment. -/
theorem survives (h : Provenance p t r k src ty) {i : Nat} (lo : src.producer < i) (hi : i < k.store) :
    ∃ lf args ids bs st ref delta,
      p.stmts[i]? = some (.invoke lf args (⟨none, ids⟩ :: bs)) ∧
      src.var ∉ args ∧ src.var ∉ ids ∧ t.stmts[i]? = some st ∧
      st.branches.head?.bind (·.apChange) = some delta ∧
      binding r i src.var = some ref ∧ binding r (i+1) src.var = some (ref.shift delta) := by
  have ok := List.all_eq_true.mp h.2.2.2.2.2.2.2 i (List.mem_range'_1.mpr (by omega))
  unfold carries at ok
  split at ok <;> try contradiction
  next lf args ids bs st ref inv atStmt source =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨unused, fresh⟩, _⟩, shifted⟩ := ok
    cases amount : st.branches.head?.bind (·.apChange) with
    | none => simp [amount] at shifted
    | some n =>
      exact ⟨lf, args, ids, bs, st, ref, n, inv, by simpa using unused, by simpa using fresh, atStmt,
        amount, source, by simpa [amount] using shifted⟩

end HairyCairoChecker.Math.LocalStore
