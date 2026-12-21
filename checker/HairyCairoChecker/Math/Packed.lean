import HairyCairoChecker.Math.CompositeShape
import HairyCairoSpec.Refine.MathPacked

/-! # Exact packed arithmetic declaration and execution witnesses -/

namespace HairyCairoChecker.Math.PackedArithmetic

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra MathPacked V1

/-- The base and extension-field operations share one opcode family. -/
def version := "hc-math/packed/v1"

/-- Each pair selects a domain and operation independently. -/
def ops : List (Bool × Qm.Op) :=
  [true,false].flatMap fun b => [Qm.Op.add,.sub,.mul,.div].map (b,·)

/-- Name in the Sierra registry. -/
def name (k : Bool × Qm.Op) : String :=
  (if k.1 then "m31_" else "qm31_") ++
    match k.2 with
    | .add => "add"
    | .sub => "sub"
    | .mul => "mul"
    | .div => "div"

private def find (p : V1.Sierra) (kind : String) (args : List Composite.Arg) : Option Nat := do
  let n ← Composite.unique p.types kind args
  guard (p.sizes.lookup n == some ⟨1,true⟩ && p.declared.lookup n == some [true,true,true,false])
  return n

/-- Recover the exact nominal result and second operand. Division alone
takes the nonzero wrapper of that same type. -/
def signature (p : V1.Sierra) (k : Bool × Qm.Op) : Option (Nat × Nat) := do
  let id ← if k.1 then find p "BoundedInt" [.value 0,.value (2^31-2)] else find p "qm31" []
  let rhs ← if k.2 == .div then find p "NonZero" [.ty id] else some id
  return (id,rhs)

/-- Resolve the actual generic arguments before selecting a machine operation. -/
def resolve (p : V1.Sierra) (d : V1.Decl) : Option (Bool × Qm.Op) := do
  let k ← ops.find? fun op => name op == d.generic
  guard (d.args.isEmpty && (p.types.map Prod.fst).Nodup && (p.declared.map Prod.fst).Nodup &&
    (p.sizes.map Prod.fst).Nodup && (p.libfuncs.map Prod.fst).Nodup)
  discard <| Composite.unique p.libfuncs d.generic []
  discard <| signature p k
  return k

/-- Require exact output, reconstruction of the operands in the inverse
cases, and a raw machine witness on the same inputs. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (k : Bool × Qm.Op) : Prop :=
  resolve p d = some k ∧ p.implFor d ctx = some (.qmBinary k.1 k.2) ∧
  (∃ a b, Admits k.1 k.2 a b) ∧ ∀ a b, Admits k.1 k.2 a b →
    (∀ z, Equation a b z k.2 ↔ z = k.2.value a b) ∧
    MathUnsigned.Exact (Qm.binary k.1 k.2) [[a.pack],[b.pack]] ⟨0,[[(k.2.value a b).pack]]⟩ ∧
    Realized k.1 k.2 a b

/-- No rule can be obtained by consulting the backend opcode alone. -/
def certify (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) :
    Option {k // Evidence p d ctx k} := do
  match h : resolve p d with
  | none => none
  | some k =>
    if b : p.implFor d ctx = some (.qmBinary k.1 k.2) then
      return ⟨k,h,b,populated _ _,fun _ _ ok => ⟨unique ok,result ok,realized ok⟩⟩
    else none

end HairyCairoChecker.Math.PackedArithmetic
