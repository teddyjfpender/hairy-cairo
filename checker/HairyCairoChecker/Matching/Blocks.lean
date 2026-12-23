import HairyCairoChecker.LirSierra
import HairyCairoChecker.Matching.Operations
import HairyCairoChecker.Matching.Placed
import HairyCairoSpec.Simulation.RelocateSound

/-! # Block-level Lowered programs against Sierra

`LirSierra` gives a meaning to the linear stream that `replay` builds from the blocks. Here the
blocks have a meaning of their own, in their own order and with their own variable names, and the
relation to the linear Sierra program is checked against an untrusted witness. `replay`, its slot
numbering and its fallthrough, jump and alignment choices are not trusted for this result.

What an operation does follows from its own declaration (`Declarations.operation`), so a block that
adds is not preserved by Sierra that subtracts (`ControlsCompiled.miscompiled_wrong`). Still shared
by both sides: the reader of the declarations and blocks, and the metadata of each site, which is
given per statement address.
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

private theorem silent_local {p : V1.Sierra} {d : Decl} (h : silent d = true) :
    calleeOf p d = none := by
  have : d.calls = false := by
    unfold silent at h
    rcases (Bool.or_eq_true _ _).mp h with g | g <;> rw [Decl.calls, beq_iff_eq.mp g] <;> decide
  simp only [calleeOf, calleeFrom, this]
  rfl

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

/-- The listing keeps the meaning used by the downstream kernel, for all metadata. -/
theorem listing_code (p : V1.Sierra) (md : Meta) :
    (listing p).code ((declarationsOf p).operation (sitesOf p md)) = strictMeaning p md := by
  funext i
  have hr : (listing p).rows[i]? = p.stmts[i]?.map (row p i) := by simp [listing]
  unfold Listing.code
  rw [hr]
  cases hs : p.stmts[i]? with
  | none =>
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, sourceAt,
      meaning, hs]
  | some s =>
    show (row p i s).code ((declarationsOf p).operation (sitesOf p md)) = _
    cases s with
    | ret args => exact (strictRet hs).symm
    | invoke lf args brs =>
      have asOp : (∀ d, p.libfuncs.lookup lf = some d →
          calleeOf p d = none ∨ strictMeaning p md i = none) → _ := operation_meaning (md := md) hs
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
          · refine asOp fun d' h => .inl ?_
            rw [hd] at h; cases h
            exact silent_local quiet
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

/-! ## The two levels -/

/-- The Lowered blocks: declarations, and statements in their own order with their own names. -/
structure Blocks where
  /-- What the operations refer to. -/
  decls : Declarations
  /-- The statements and functions. -/
  code : Listing

variable {I E R : Type}

/-- The level of blocks. Nothing here refers to a Sierra program, so the target of an earlier pass
can be a program of this level. -/
def blockMachine (sites : Sites) (inv : I → Nat × List Refine.Value)
    (enforced reference : I → RunContext → Prop) (sub : ∀ i H, reference i H → enforced i H)
    (shown : Decl → Events E) (decode : List Refine.Value → R → Prop) : Machine Blocks I E R :=
  sierraMachine (fun _ => True) (fun b => b.code.code (b.decls.operation sites))
    (fun b i => b.code.funcs[(inv i).1]?.map fun f => (f.1, Env.ofList f.2 (inv i).2))
    (fun _ => enforced) (fun _ => reference) (sub _ _)
    (fun b => b.code.emit (b.decls.events shown)) fun _ => decode

section Target

variable {inv : I → Nat × List Refine.Value} {enforced reference : I → RunContext → Prop}
  {sub : ∀ i H, reference i H → enforced i H} {shown : Decl → Events E}
  {decode : List Refine.Value → R → Prop} {p : V1.Sierra} {md : Meta} {legal : V1.Sierra → Prop}

/-- With the declarations fixed, blocks are a listing. -/
private abbrev listed (d : Declarations) (sites : Sites) (inv : I → Nat × List Refine.Value)
    (enforced reference : I → RunContext → Prop) (sub : ∀ i H, reference i H → enforced i H)
    (shown : Decl → Events E) (decode : List Refine.Value → R → Prop) : Machine Listing I E R :=
  Listing.machine (d.operation sites) inv enforced reference sub (d.events shown) decode

private theorem emit_eq (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = [])
    {H : RunContext} {s t : SierraSteps.State} (a : SierraSteps.Step (strictMeaning p md) H s t) :
    (listing p).emit ((declarationsOf p).events shown) s t =
      (statementEvents shown p).sierra (strictMeaning p md) s t := by
  cases a with
  | @invoke pc V sem args brs vals b outs k hp hv _ rel =>
    have hc := hp
    rw [← listing_code] at hc
    unfold Listing.code at hc
    simp only [Listing.emit, Events.sierra, hp, hv]
    have hr : (listing p).rows[pc]? = p.stmts[pc]?.map (row p pc) := by simp [listing]
    rw [hr] at hc ⊢
    cases hs : p.stmts[pc]? with
    | none => rw [hs] at hc; cases hc
    | some st =>
      rw [hs] at hc
      simp only [Option.map_some, Option.bind_some] at hc ⊢
      cases st with
      | ret => cases hc
      | invoke lf args' brs' =>
        have key : statementEvents shown p pc = (declarationsOf p).events shown lf pc := by
          simp only [statementEvents, hs]
        unfold row at hc ⊢
        dsimp only at hc ⊢
        rw [key]
        split at hc
        · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hc
          cases h
          simp only [*]
        · rename_i d hd
          split at hc
          · rename_i still
            split at hc
            · cases hc
              cases hv
              obtain ⟨rfl, _, rfl⟩ := rel
              simp only [hd, still, ite_true, Declarations.events, declarationsOf]
              exact (quiet d still pc).symm
            · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hc
              cases h
              simp only [*, ite_true]
          · split at hc
            · cases hc
            · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp hc
              cases h
              simp only [*]
              show (match V.get args with
                | some ins => (declarationsOf p).events shown lf pc ins b outs
                | none => []) = _
              rw [hv]
  | _ => rfl

/-- The listing and the program have the same meaning, if silent statements are given no events. -/
theorem listing_twin (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = []) :
    Twin (Listing.machine ((declarationsOf p).operation (sitesOf p md)) inv enforced reference sub
        ((declarationsOf p).events shown) decode)
      (target legal md inv enforced reference sub shown decode) (listing p) p (fun _ v w => v = w)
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

variable {b : Blocks} {w : Witness Place}

/-- **Block-level Lowered programs are preserved by the Sierra program**, for every witness the
checker accepts, all metadata, invocations, arguments and prover contexts, and any call depth. Both
programs use one declaration table. -/
theorem blocks_preserved (ok : Relocate.checker.refusals b.code (listing p) w = [])
    (table : b.decls = declarationsOf p) (readable : legal p)
    (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = [])
    (d : Defined (blockMachine (sitesOf p md) inv enforced reference sub shown decode).semantics b)
    (settled : (blockMachine (sitesOf p md) inv enforced reference sub shown decode).Settled b) :
    Preserves (blockMachine (sitesOf p md) inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics b p := by
  obtain ⟨_, code⟩ := b
  cases table
  have d : Defined (listed (declarationsOf p) (sitesOf p md) inv enforced reference sub shown
      decode).semantics code := ⟨d.inhabited, trivial, d.total, d.safe⟩
  have first := Relocate.relocated ok d settled
  have whole := first.trans ((listing_twin quiet).preserves readable first.target
    (Machine.settled_of_preserves first))
  exact ⟨⟨d.inhabited, trivial, d.total, d.safe⟩, whole.legal, whole.safe, whole.reflect, whole.realize⟩

/-- **The same from facts about the Sierra program alone.** `Accepted.lean` supplies them for every
program that the semantic gate accepts. -/
theorem blocks_preserved_back (ok : Relocate.checker.refusals b.code (listing p) w = [])
    (table : b.decls = declarationsOf p)
    (quiet : ∀ d, silent d = true → ∀ i, shown d i [] 0 [] = [])
    (d : Defined (target legal md inv enforced reference sub shown decode).semantics p)
    (settled : (target legal md inv enforced reference sub shown decode).Settled p) :
    Preserves (blockMachine (sitesOf p md) inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics b p := by
  obtain ⟨_, code⟩ := b
  cases table
  have twin := (listing_twin (legal := legal) (md := md) (inv := inv) (enforced := enforced)
    (reference := reference) (sub := sub) (decode := decode) (p := p) quiet).flip
  have q := twin.defined trivial d
  have back := Relocate.defined_back ok q
  exact blocks_preserved ok rfl d.legal quiet ⟨back.inhabited, trivial, back.total, back.safe⟩
    (Relocate.settled_back ok q (twin.settled settled))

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

/-- Read both programs. The operations of the blocks are resolved by name and arguments in the
declaration table, which `declarations` compares with the types of the Lowered document. -/
def read (lir sierra : Json) : Except String (V1.Sierra × Array Body × Blocks) := do
  let p ← V1.Sierra.parse sierra
  certFields lir "LIR" ["format", "upstream", "metered", "types", "functions"]
  unless (← lir.getObjValAs? String "format") == "hc-lir/placed/v1" do throw "LIR: format mismatch"
  let _ ← Upstream.parse lir
  let tab ← declarations p lir sierra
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
  return (p, fs, ⟨declarationsOf p, ← blocks tab fs⟩)

end HairyCairoChecker.Matching
