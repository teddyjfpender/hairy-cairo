import HairyCairoChecker.Math.CursorUse

/-! # Nominal cursor slots in supported Sierra signatures

A producer must return this cursor on the selected branch and take its
prior token at the designated argument. These are slot and arity facts.
The arithmetic, memory and host behavior of those producers remain
separate from the proof of the subsequent stack write.
-/

namespace HairyCairoChecker.Math.StoreCursor.Origin

open HairyCairoSpec V1

/-- Input and output positions of a single linear cursor. -/
structure Role where
  /-- Complete argument count. -/
  argc : Nat
  /-- Result counts in branch order. -/
  arities : List Nat
  /-- Cursor position among arguments. -/
  input : Nat
  /-- Cursor position among results of each branch. -/
  output : Nat
  deriving Repr, DecidableEq

private def call (p : V1.Sierra) (d : V1.Decl) (ty : Nat) : Option Role := do
  let [arg] := d.args | none
  let [("UserFunc", _)] := (← arg.getObj?.toOption).toList | none
  let f ← calleeOf p d
  let ins := f.params.map Prod.snd
  guard ((p.funcs.filter (·.id == f.id)).length == 1 &&
    ins.count ty == 1 && f.rets.count ty == 1 && (f.params.map Prod.fst).Nodup)
  return ⟨ins.length,[f.rets.length],ins.idxOf ty,f.rets.idxOf ty⟩

private def dictionary (p : V1.Sierra) (d : V1.Decl) : Bool := Id.run do
  let some id := Frame.argument d | return false
  let some ty := p.types.lookup id | return false
  return Boolean.nominal p .conj == some id ||
    (["felt252","u8","u16","u32","u64","u128"].contains ty.generic && ty.args.isEmpty)

private def value (d : V1.Decl) : Option Int := do
  let [arg] := d.args | none
  let [("Value", _)] := (← arg.getObj?.toOption).toList | none
  valueArg arg

/-- Derive the cursor positions from the actual registry selection and
the declared type, never from a suggested output position in a receipt. -/
def role (p : V1.Sierra) (target : Upstream) (ctx : ImplCtx) (q : Instance)
    (d : V1.Decl) : Option Role := do
  if d.generic == "function_call" then return ← call p d q.ty
  let plain := d.args.isEmpty
  let fixed := fun (kind : String) (argc results : Nat) => do
    guard (plain && q.kind == kind)
    return (⟨argc,[results],0,0⟩ : Role)
  match ← p.implFor d ctx with
  | .storeTemp =>
    guard (Frame.argument d == some q.ty)
    return ⟨1,[1],0,0⟩
  | .storeLocal =>
    guard (Frame.argument d == some q.ty)
    return ⟨2,[1],1,0⟩
  | .builtin .bitwise => fixed "Bitwise" 3 4
  | .builtin .poseidon => fixed "Poseidon" 4 4
  | .builtin .pedersen => fixed "Pedersen" 3 2
  | .byteReverse => fixed "Bitwise" 2 2
  | .ecAddMul => fixed "EcOp" 4 2
  | .syscallFrame op =>
    guard (plain && q.kind == "System")
    return ⟨op.inputs.length+2,[op.outputs.length+2,3],1,1⟩
  | .dictNew =>
    guard (q.kind == "SegmentArena" && dictionary p d)
    return ⟨1,[2],0,0⟩
  | .dictSquash =>
    guard (q.kind == "SegmentArena" && dictionary p d)
    return ⟨4,[4],2,2⟩
  | .u96Verify =>
    guard (target == .cairo219)
    fixed "RangeCheck96" 2 1
  | .u96All n =>
    guard (target == .cairo222 && q.kind == "RangeCheck96" && 1 ≤ n && n ≤ 4 &&
      value d == some n)
    return ⟨2,[1],0,0⟩
  | .circuitInit _ =>
    guard (q.kind == "RangeCheck96" && (Frame.argument d).isSome)
    return ⟨1,[2],0,0⟩
  | .circuitEval _ =>
    guard (["AddMod","MulMod"].contains q.kind && (Frame.argument d).isSome)
    let i := if q.kind == "AddMod" then 0 else 1
    return ⟨7,[3,4],i,i⟩
  | .circuitFailure =>
    guard (plain && ["RangeCheck96","MulMod"].contains q.kind)
    let i := if q.kind == "RangeCheck96" then 0 else 1
    return ⟨5,[3],i,i⟩
  | _ => none

/-- On this branch, exactly one occurrence of the selected variable
occupies each end of the declared nominal channel. -/
def Connects (k : Role) (xs : List Nat) (bs : List SBranch) (br : SBranch) (x y : Nat) : Prop :=
  xs.length = k.argc ∧ bs.map (·.results.length) = k.arities ∧
    xs[k.input]? = some x ∧ xs.count x = 1 ∧
    br.results[k.output]? = some y ∧ br.results.count y = 1

instance (k : Role) (xs : List Nat) (bs : List SBranch) (br : SBranch) (x y : Nat) :
    Decidable (Connects k xs bs br x y) := by
  unfold Connects
  infer_instance

theorem call_positions {p : V1.Sierra} {target : Upstream} {ctx : ImplCtx} {q : Instance}
    {d : V1.Decl} {k : Role} (name : d.generic = "function_call")
    (h : role p target ctx q d = some k) :
    ∃ f, calleeOf p d = some f ∧
      (f.params.map Prod.snd).count q.ty = 1 ∧ f.rets.count q.ty = 1 ∧
      k = ⟨f.params.length,[f.rets.length],(f.params.map Prod.snd).idxOf q.ty,f.rets.idxOf q.ty⟩ := by
  have ok : call p d q.ty = some k := by simpa [role, name] using h
  unfold call at ok
  split at ok <;> try contradiction
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨f, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, valid, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  simp [guard] at valid
  exact ⟨f, found, valid.2.1, valid.2.2.1, by simp⟩

end HairyCairoChecker.Math.StoreCursor.Origin
