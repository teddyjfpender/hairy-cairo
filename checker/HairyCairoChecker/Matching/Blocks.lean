import HairyCairoChecker.LirSierra
import HairyCairoChecker.Matching.Placed
import HairyCairoSpec.Simulation.RelocateSound

/-! # Block-level Lowered programs against Sierra

`LirSierra` gives a meaning to the linear stream that `replay` builds from the blocks. Here the
blocks have a meaning of their own, in their own order and with their own variable names, and the
relation to the linear Sierra program is checked against an untrusted witness. `replay`, its slot
numbering and its fallthrough, jump and alignment choices are not trusted for this result.

Still shared by both sides: the reader of the declarations and blocks, the identity of each
operation, and the relation that applies to an operation at its statement, since gas amounts and
guarantee pairing are given per statement.
-/

namespace HairyCairoChecker.Matching

open Lean (Json)
open HairyCairoChecker.V1 HairyCairoChecker.LirSierra
open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Simulation
open HairyCairoSpec.Source (Defined Preserves)

/-! ## Sierra as a listing -/

/-- Declarations that only move control. -/
def silent (d : Decl) : Bool := d.generic == "jump" || d.generic == "branch_align"

/-- One statement. A statement that is neither silent nor a direct call is an operation at its own
site, including a statement without a meaning. -/
def row (p : V1.Sierra) (i : Nat) : SStmt → Row
  | .ret args => .ret args
  | .invoke lf args brs =>
    let op := Row.op lf i args (branchTargets i brs)
    match p.libfuncs.lookup lf with
    | none => op
    | some d =>
      if silent d then
        match args, brs with
        | [], [⟨t, []⟩] => .skip (t.getD (i + 1))
        | _, _ => op
      else match calleeOf p d, brs with
        | some f, [⟨none, xs⟩] => .call f.entry (f.params.map (·.1)) args xs
        | _, _ => op

/-- The target of the pass. -/
def listing (p : V1.Sierra) : Listing where
  rows := p.stmts.mapIdx (row p)
  funcs := (p.funcs.map fun f => (f.entry, f.params.map (·.1))).toArray

/-- The relation of each operation under given metadata. -/
def relations (p : V1.Sierra) (md : Meta) (i : Nat) : Option ExecSem :=
  match strictMeaning p md i with
  | some (.invoke sem _ _) => some sem
  | _ => none

private theorem silent_meaning {p : V1.Sierra} {md : Meta} {i lf : Nat} {args : List Nat}
    {brs : List SBranch} {d : Decl} (hs : p.stmts[i]? = some (.invoke lf args brs))
    (hd : p.libfuncs.lookup lf = some d) (h : silent d = true) :
    strictMeaning p md i = some (.invoke (fun _ => nothing) args (branchTargets i brs)) := by
  obtain ⟨impl, hi, plain⟩ : ∃ impl, sourceAt p md i = some (impl, args, brs) ∧
      (impl = .jump ∨ ∃ k, impl = .branchAlign k) := by
    unfold silent at h
    rcases (Bool.or_eq_true _ _).mp h with g | g
    · refine ⟨.jump, ?_, .inl rfl⟩
      simp [sourceAt, hs, hd, Sierra.implFor, show families.lookup d.generic = some (.fixed .jump) by
        rw [beq_iff_eq.mp g]; rfl]
    · refine ⟨.branchAlign (metaCtx md i).align, ?_, .inr ⟨_, rfl⟩⟩
      simp [sourceAt, hs, hd, Sierra.implFor, show families.lookup d.generic = some .branchAlign by
        rw [beq_iff_eq.mp g]; rfl]
  have m := meaning_of_sourceAt hi
  rcases plain with rfl | ⟨k, rfl⟩ <;>
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, hi, m, Impl.sem]

private def callOf (f : SFunc) (args : List Nat) : List SBranch → Option PStmt
  | [⟨none, xs⟩] => some (.call f.entry (f.params.map (·.1)) args xs)
  | _ => none

private theorem uncertified : ["function_call", "coupon_call", "dummy_function_call"].all
    (fun name => (families.lookup name).isNone) = true := by decide +kernel

private theorem call_meaning {p : V1.Sierra} {md : Meta} {i lf : Nat} {args : List Nat}
    {brs : List SBranch} {d : Decl} {f : SFunc} (hs : p.stmts[i]? = some (.invoke lf args brs))
    (hd : p.libfuncs.lookup lf = some d) (hf : calleeOf p d = some f) :
    strictMeaning p md i = callOf f args brs := by
  have calls : d.calls = true := by
    unfold calleeOf calleeFrom at hf
    cases h : d.calls with
    | true => rfl
    | false => rw [h] at hf; cases hf
  have no : ∀ ctx, p.implFor d ctx = none := by
    intro ctx
    have : families.lookup d.generic = none :=
      Option.isNone_iff_eq_none.mp (List.all_eq_true.mp uncertified _ (List.contains_iff_mem.mp calls))
    simp [Sierra.implFor, this]
  have src : sourceAt p md i = none := by simp [sourceAt, hs, hd, no]
  have base : strictMeaning p md i = meaning p md i := by
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src]
  rw [base]
  unfold meaning
  rw [hs]
  dsimp only
  rw [hd]
  dsimp only
  rw [no]
  dsimp only
  rw [hf]
  unfold callOf
  split
  · rename_i e; cases e; rfl
  · rename_i no'
    split
    · rename_i xs; exact (no' f xs rfl rfl).elim
    · rfl

private theorem op_meaning {p : V1.Sierra} {md : Meta} {i lf : Nat} {args : List Nat}
    {brs : List SBranch} (hs : p.stmts[i]? = some (.invoke lf args brs))
    (h : ∀ d, p.libfuncs.lookup lf = some d → calleeOf p d = none) :
    strictMeaning p md i = none ∨
      ∃ sem, strictMeaning p md i = some (.invoke sem args (branchTargets i brs)) := by
  cases src : sourceAt p md i with
  | none =>
    left
    simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src]
    simp only [meaning, hs]
    cases hd : p.libfuncs.lookup lf with
    | none => rfl
    | some d =>
      have : p.implFor d (metaCtx md i) = none := by
        cases hi : p.implFor d (metaCtx md i) with
        | none => rfl
        | some => simp [sourceAt, hs, hd, hi] at src
      simp [this, h d hd]
  | some a =>
    right
    obtain ⟨impl, args', brs'⟩ := a
    obtain ⟨rfl, rfl⟩ : args' = args ∧ brs' = brs := by
      simp only [sourceAt, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at src
      obtain ⟨_, _, _, _, _, rfl, rfl⟩ := src
      exact ⟨rfl, rfl⟩
    have m := meaning_of_sourceAt src
    unfold strictMeaning
    split
    · exact ⟨_, m⟩
    · unfold arithmeticMeaning
      split
      · rename_i d a b hd
        unfold deferredAt at hd
        rw [src] at hd
        split at hd <;> cases hd <;> rename_i e <;> cases e <;> exact ⟨_, rfl⟩
      · unfold withInversion
        rw [src]
        split
        · rename_i e; cases e; exact ⟨_, rfl⟩
        · exact ⟨_, m⟩

/-- The listing keeps the meaning used by the downstream kernel, for all metadata. -/
theorem listing_code (p : V1.Sierra) (md : Meta) :
    (listing p).code (relations p md) = strictMeaning p md := by
  funext i
  have hr : (listing p).rows[i]? = p.stmts[i]?.map (row p i) := by simp [listing]
  unfold Listing.code
  rw [hr]
  cases hs : p.stmts[i]? with
  | none =>
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, sourceAt,
      meaning, hs]
  | some s =>
    show (row p i s).code (relations p md) = _
    cases s with
    | ret args => exact (strictRet hs).symm
    | invoke lf args brs =>
      have asOp (h : ∀ d, p.libfuncs.lookup lf = some d →
          calleeOf p d = none ∨ strictMeaning p md i = none) :
          (Row.op lf i args (branchTargets i brs)).code (relations p md) =
            strictMeaning p md i := by
        by_cases none : strictMeaning p md i = none
        · simp [Row.code, relations, none]
        · rcases op_meaning hs fun d hd => (h d hd).resolve_right none with h | ⟨sem, h⟩
          · exact (none h).elim
          · simp [Row.code, relations, h]
      unfold row
      dsimp only
      split
      · rename_i hd
        exact asOp fun d h => by rw [hd] at h; cases h
      · rename_i d hd
        split
        · rename_i quiet
          have m := silent_meaning (md := md) hs hd quiet
          split
          · rw [m]; rfl
          · simp [Row.code, relations, m]
        · split
          · rename_i f xs hf
            exact (call_meaning (md := md) hs hd hf).symm
          · rename_i no
            refine asOp fun d' h => ?_
            rw [hd] at h; cases h
            cases hf : calleeOf p d with
            | none => exact .inl rfl
            | some f =>
              right
              rw [call_meaning (md := md) hs hd hf]
              unfold callOf
              split
              · exact (no f _ hf rfl).elim
              · rfl

section Target

variable {I E R : Type} {inv : I → Nat × List Refine.Value} {enforced reference : I → RunContext → Prop}
  {sub : ∀ i H, reference i H → enforced i H} {ev : Events E}
  {decode : RunContext → List Refine.Value → R → Prop} {p : V1.Sierra} {md : Meta}

private theorem emit_eq (quiet : ∀ H i t, (listing p).rows[i]? = some (.skip t) → ev H i [] 0 [] = [])
    {H : RunContext} {s t : SierraSteps.State} (a : SierraSteps.Step (strictMeaning p md) H s t) :
    (listing p).emit ev H s t = ev.sierra (strictMeaning p md) H s t := by
  cases a with
  | @invoke pc V sem args brs vals b outs k hp hv _ rel =>
    have hc := hp
    rw [← listing_code] at hc
    unfold Listing.code at hc
    simp only [Listing.emit, Events.sierra, hp, hv]
    cases hr : (listing p).rows[pc]? with
    | none => rw [hr] at hc; cases hc
    | some r =>
      rw [hr] at hc
      cases r with
      | op lib site args' brs' =>
        have site : site = pc := by
          have hr' : p.stmts[pc]?.map (row p pc) = some (.op lib site args' brs') := by
            rw [← hr]; simp [listing]
          obtain ⟨st, _, h⟩ := Option.map_eq_some_iff.mp hr'
          unfold row at h
          repeat' split at h
          all_goals cases h
          all_goals rfl
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hc
        cases h
        simp only [hv, site]
      | skip t =>
        cases hc
        cases hv
        obtain ⟨rfl, _, rfl⟩ := rel
        exact (quiet H pc t hr).symm
      | _ => cases hc
  | _ => rfl

/-- The listing and the program have the same meaning, if silent statements are given no events. -/
theorem listing_twin
    (quiet : ∀ H i t, (listing p).rows[i]? = some (.skip t) → ev H i [] 0 [] = []) :
    Twin (Listing.machine (relations p md) inv enforced reference sub ev decode)
      (target md inv enforced reference sub ev decode) (listing p) p (fun _ v w => v = w)
      (fun _ _ _ x y => x = y) := by
  have entries : ∀ i : I, ((listing p).funcs[(inv i).1]?.map
      fun f => (f.1, Env.ofList f.2 (inv i).2)) =
      (entry inv p i).map fun e => (e.1, Env.ofList e.2.1 e.2.2) := by
    intro i; simp [listing, entry, Function.comp_def]
  refine ⟨fun _ v h => ⟨v, h, rfl⟩, fun _ w h => ⟨w, h, rfl⟩, fun _ v h => ⟨v, h, rfl⟩,
    fun _ w h => ⟨w, h, rfl⟩, ?_, ?_, ?_⟩
  · rintro i v w x rfl ⟨e, h, hx⟩; exact ⟨x, ⟨e, (entries i).symm.trans h, hx⟩, rfl⟩
  · rintro i v w x rfl ⟨e, h, hx⟩; exact ⟨x, ⟨e, (entries i).trans h, hx⟩, rfl⟩
  · rintro i v w rfl
    refine ⟨fun m => m ▸ Iff.rfl, ?_, ?_⟩
    · rintro x y e x' rfl ⟨he, a⟩
      have a : SierraSteps.Step (strictMeaning p md) v x x' := listing_code p md ▸ a
      exact ⟨x', ⟨he.trans (emit_eq quiet a), a⟩, rfl⟩
    · rintro x y e x' rfl ⟨he, a⟩
      exact ⟨x', ⟨he.trans (emit_eq quiet a).symm, (listing_code p md).symm ▸ a⟩, rfl⟩

/-- **Block-level Lowered programs are preserved by the Sierra program**, for every witness the
checker accepts, all metadata, invocations, arguments and prover contexts, and any call depth. -/
theorem blocks_preserved {s : Listing} {w : Witness Place} {j : Json}
    (ok : Relocate.checker.refusals s (listing p) w = []) (parsed : V1.Sierra.parse j = .ok p)
    (quiet : ∀ H i t, (listing p).rows[i]? = some (.skip t) → ev H i [] 0 [] = [])
    (d : Defined (Listing.machine (relations p md) inv enforced reference sub ev decode).semantics s)
    (settled : (Listing.machine (relations p md) inv enforced reference sub ev decode).Settled s) :
    Preserves (Listing.machine (relations p md) inv enforced reference sub ev decode).semantics
      (target md inv enforced reference sub ev decode).semantics s p :=
  have first := Relocate.relocated ok d settled
  first.trans ((listing_twin quiet).preserves ⟨j, parsed⟩ first.target
    (Machine.settled_of_preserves first))

end Target

/-! ## The Lowered blocks as a listing -/

private def isCall (op : Op) : Option Nat :=
  if ["function_call", "coupon_call", "dummy_function_call"].contains op.name then
    match op.args with
    | .fn id :: _ => some id
    | _ => none
  else none

/-- Row of the first statement of each block, and of the entry of each function. Every block takes
one row for each operation and one for its end. -/
private def offsets (fs : Array Body) : Array (Nat × Std.HashMap Nat Nat) := Id.run do
  let mut result := #[]
  let mut next := 0
  for f in fs do
    let first := next
    let mut rows : Std.HashMap Nat Nat := {}
    for b in f.blocks do
      rows := rows.insert b.id next
      next := next + b.body.length + 1
    result := result.push (first, rows)
  return result

/-- The blocks in their own order with their own variables. A `goto` is always explicit and there
is no alignment. The site of an operation is the statement address that `body` assigns to it. The
witness checker compares it with the actual one. -/
def blocks (tab : Table) (fs : Array Body) : Except String Listing := do
  let at_ := offsets fs
  let params ← fs.mapM fun f => f.signature.params.mapM fun (k, _) => do
    return (← fetch f.vars.scope k).source
  let mut rows := #[]
  for f in fs, (_, starts) in at_ do
    let find := fun (b : Nat) => do
      let some r := starts[b]? | throw s!"LIR: no block {b}"
      return r
    for b in f.blocks do
      let some address := f.starts[b.id]? | throw "LIR: block without an address"
      let mut site := address + (if f.aligned.contains b.id then 1 else 0)
      let library := fun (op : Op) => do
        let some id := tab.libs[op]? | throw s!"LIR: undeclared operation {op.name}"
        return id
      for s in b.body do
        match isCall s.op with
        | some callee =>
          rows := rows.push (.call (← fetch at_ callee).1 (← fetch params callee) s.inputs s.outputs)
        | none =>
          rows := rows.push (.op (← library s.op) site s.inputs [(rows.size + 1, s.outputs)])
        site := site + 1
      match b.last with
      | .ret args => rows := rows.push (.ret args)
      | .goto dest => rows := rows.push (.skip (← find dest))
      | .branch op args arms =>
        rows := rows.push (.op (← library op) site args
          (← arms.mapM fun a => do return (← find a.dest, a.outputs)))
  return ⟨rows, (at_.zip params).map fun ((first, _), ps) => (first, ps)⟩

/-- Read both programs. Only the declarations and the blocks are used. -/
def read (lir sierra : Json) : Except String (V1.Sierra × Array Body × Listing) := do
  let p ← V1.Sierra.parse sierra
  certFields lir "LIR" ["format", "upstream", "metered", "types", "functions"]
  unless (← lir.getObjValAs? String "format") == "hc-lir/placed/v1" do throw "LIR: format mismatch"
  let tab ← declarations p lir sierra (← Upstream.parse lir)
  let src ← getList lir "functions"
  let dst ← getList sierra "funcs"
  unless !src.isEmpty && src.length == dst.length do throw "LIR: unmatched function table"
  let mut fs : Array Body := #[]
  let mut start := 0
  for j in src, f in dst do
    let fn ← body tab j f fs.size start
    fs := fs.push fn
    if let some b := fn.blocks.back? then
      start := fn.starts.getD b.id start + (if fn.aligned.contains b.id then 1 else 0) +
        b.body.length + 1
  return (p, fs, ← blocks tab fs)

end HairyCairoChecker.Matching
