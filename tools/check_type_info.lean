import HairyCairoChecker.Math.CompositeShape

/-! Opaque-leaf permissions are recomputed, never taken from the producer.

The layout domain moves opaque leaves (dictionaries, arrays, boxes,
uninitialized locals, builtin handles) as cell packets. Their store, drop
and copy permissions come from upstream's type rules applied to the
concrete declarations (`HairyCairoSpec.Sierra.declInfo`); the producer's
`declared_type_info` is only cross-checked.

1. Synthetic controls: a linear leaf falsely declared duplicatable, and a
   non-droppable leaf falsely declared droppable, are refused, although
   the operation itself would admit them under the declared flags.
2. With an optional corpus folder: the recomputation agrees with every
   declared vector in every corpus program, and reports the generic types
   it does not know (it refuses those).
-/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.Math

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] type info: {label}")

private def ty (i : Nat) : Lean.Json := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def user (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [i])])]

/-- felt252, Felt252Dict<felt252>, RangeCheck, Array<felt252>, a struct of a
dictionary and a felt252, Box<Felt252Dict<felt252>>, Uninitialized<felt252>. -/
private def types : List (Nat × V1.Decl) :=
  [(1, ⟨"felt252", []⟩), (2, ⟨"Felt252Dict", [ty 1]⟩), (3, ⟨"RangeCheck", []⟩),
   (4, ⟨"Array", [ty 1]⟩), (5, ⟨"Struct", [user 9, ty 2, ty 1]⟩), (6, ⟨"Box", [ty 2]⟩),
   (7, ⟨"Uninitialized", [ty 1]⟩)]

/-- What upstream declares for each of them. -/
private def honest : List (Nat × List Bool) :=
  [(1, [true,true,true,false]), (2, [true,false,false,false]), (3, [true,false,false,false]),
   (4, [true,true,false,false]), (5, [true,false,false,false]), (6, [true,false,false,false]),
   (7, [false,true,false,false])]

private def program (declared : List (Nat × List Bool)) : V1.Sierra :=
  { types, declared, libfuncs := [], stmts := #[], funcs := []
    sizes := Sierra.typeSizes (types.map fun (i,t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

/-- Replace one declared vector. -/
private def lie (id : Nat) (flags : List Bool) : List (Nat × List Bool) :=
  honest.map fun (n,fs) => (n, if n == id then flags else fs)

private def op (g : String) (id : Nat) : V1.Decl := ⟨g, [ty id]⟩

/-- The operation would be admitted under the declared flags alone. -/
private def admitsDeclared (p : V1.Sierra) (id : Nat) (g : String) : Bool := Id.run do
  let some [store,drop,copy,_] := p.declared.lookup id | return false
  let some sz := p.sizes.lookup id | return false
  let s : Composite.Shape := ⟨(id,sz.size),(p.types.lookup id).map (·.generic) |>.getD "",copy,[]⟩
  return (Composite.layoutOp id s store drop copy none g []).isSome

private def synthetic : IO Unit := do
  let p := program honest
  for (n,fs) in honest do
    require s!"type {n}: recomputed {(Composite.recompute p n).map (·.flags)} differs from upstream {fs}"
      ((Composite.recompute p n).map (·.flags) == some fs)
  -- Honest declarations: the layout domain grants exactly upstream's permissions.
  require "honest dictionary store refused" (Composite.layoutRule p (op "store_temp" 2)).isSome
  require "honest dictionary drop admitted" (Composite.layoutRule p (op "drop" 2)).isNone
  require "honest dictionary dup admitted" (Composite.layoutRule p (op "dup" 2)).isNone
  require "honest array drop refused" (Composite.layoutRule p (op "drop" 4)).isSome
  require "honest uninitialized drop refused" (Composite.layoutRule p (op "drop" 7)).isSome
  require "honest uninitialized store admitted" (Composite.layoutRule p (op "store_temp" 7)).isNone
  -- A linear leaf falsely declared duplicatable.
  for (id,label) in [(2,"dictionary"),(3,"range check"),(4,"array"),(6,"boxed dictionary")] do
    let some [st,dr,_,em] := honest.lookup id | throw (IO.userError "fixture")
    let q := program (lie id [st,dr,true,em])
    require s!"{label} falsely declared duplicatable: declared flags alone would not admit dup"
      (admitsDeclared q id "dup")
    require s!"{label} falsely declared duplicatable was accepted" (Composite.permissions q id).isNone
    require s!"{label} falsely declared duplicatable: dup admitted" (Composite.layoutRule q (op "dup" id)).isNone
    require s!"{label} falsely declared duplicatable: store admitted" (Composite.layoutRule q (op "store_temp" id)).isNone
  -- A non-droppable leaf falsely declared droppable.
  for (id,label) in [(2,"dictionary"),(3,"range check"),(6,"boxed dictionary")] do
    let some [st,_,cp,em] := honest.lookup id | throw (IO.userError "fixture")
    let q := program (lie id [st,true,cp,em])
    require s!"{label} falsely declared droppable: declared flags alone would not admit drop"
      (admitsDeclared q id "drop")
    require s!"{label} falsely declared droppable was accepted" (Composite.permissions q id).isNone
    require s!"{label} falsely declared droppable: drop admitted" (Composite.layoutRule q (op "drop" id)).isNone
  -- A struct over a linear member cannot be declared droppable either.
  require "struct over a dictionary falsely declared droppable was accepted"
    (Composite.permissions (program (lie 5 [true,true,false,false])) 5).isNone
  -- An uninitialized local is never storable.
  require "uninitialized local falsely declared storable: store admitted"
    (Composite.layoutRule (program (lie 7 [true,true,false,false])) (op "store_temp" 7)).isNone
  -- Declarations that upstream refuses to specialize have no permissions at all.
  let value (n : Nat) : Lean.Json := Lean.Json.mkObj [("Value", .arr #[Lean.toJson (if n == 0 then 0 else 1),
    Lean.toJson (if n == 0 then ([] : List Nat) else [n])])]
  let func : Lean.Json := Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", Lean.toJson 9)])]
  let info (d : V1.Decl) : Option (List Bool) :=
    (Composite.recompute { program honest with types := types ++ [(8,d)] } 8).map (·.flags)
  for (label,d,flags) in [
      ("u32 guarantee",(⟨"BoundedIntGuarantee",[value 0,value 4294967295]⟩ : V1.Decl),[true,false,false,false]),
      ("coupon",⟨"Coupon",[func]⟩,[true,true,false,true]),
      ("unit struct",⟨"Struct",[user 9]⟩,[true,true,true,true])] do
    require s!"{label}: recomputed {info d}" (info d == some flags)
  let malformed : List (String × V1.Decl) := [
    ("guarantee outside u32",⟨"BoundedIntGuarantee",[value 0,value 255]⟩),
    ("reversed range",⟨"BoundedInt",[value 2,value 1]⟩),
    ("struct named by a function",⟨"Struct",[func,ty 1]⟩),
    ("coupon of a user type",⟨"Coupon",[user 9]⟩),
    ("enum of a non-storable member",⟨"Enum",[user 9,ty 7]⟩),
    ("array of a non-storable element",⟨"Array",[ty 7]⟩),
    ("dictionary of arrays",⟨"Felt252Dict",[ty 4]⟩),
    ("snapshot of a duplicatable type",⟨"Snapshot",[ty 1]⟩),
    ("self-referential box",⟨"Box",[ty 8]⟩),
    ("unknown generic type",⟨"Mystery",[]⟩)]
  -- A circuit of real components, and the same declarations over anything else.
  let outputs : Lean.Json := user 9
  let circuit : List (Nat × V1.Decl) := [(20,⟨"CircuitInput",[value 0]⟩),(21,⟨"AddModGate",[ty 20,ty 20]⟩),
    (22,⟨"InverseGate",[ty 21]⟩),(23,⟨"Struct",[outputs,ty 22]⟩),(24,⟨"Circuit",[ty 23]⟩)]
  let gates (d : V1.Decl) : Option (List Bool) :=
    (Composite.recompute { program honest with types := types ++ circuit ++ [(8,d)] } 8).map (·.flags)
  for (label,d,flags) in [
      ("gate",(⟨"MulModGate",[ty 20,ty 22]⟩ : V1.Decl),[false,false,false,true]),
      ("circuit",⟨"Circuit",[ty 23]⟩,[false,false,false,true]),
      ("circuit data",⟨"CircuitData",[ty 24]⟩,[true,true,false,false]),
      ("circuit outputs",⟨"CircuitOutputs",[ty 24]⟩,[true,true,true,false]),
      ("circuit descriptor",⟨"CircuitDescriptor",[ty 24]⟩,[true,true,true,false])] do
    require s!"{label}: recomputed {gates d}" (gates d == some flags)
  for (label,d) in [
      ("gate of a felt",(⟨"AddModGate",[ty 20,ty 1]⟩ : V1.Decl)),
      ("inverse of a felt",⟨"InverseGate",[ty 1]⟩),
      ("circuit of a bare gate",⟨"Circuit",[ty 21]⟩),
      ("data of something other than a circuit",⟨"CircuitData",[ty 23]⟩),
      ("descriptor of a felt",⟨"CircuitDescriptor",[ty 1]⟩)] do
    require s!"{label} received permissions" (gates d).isNone
  for (label,d) in malformed do
    require s!"{label} received permissions" (info d).isNone
  IO.println "synthetic permission controls refused: 4 false duplicatable, 3 false droppable, 2 aggregate, 15 malformed declarations"

private def corpus (folder : System.FilePath) : IO Unit := do
  let mut agree := 0
  let mut unknown : List (String × Nat) := []
  let mut programs := 0
  let entries ← folder.readDir
  for e in entries.qsort (·.fileName < ·.fileName) do
    let f := e.path / "program.sierra.json"
    unless ← f.pathExists do continue
    let p ← IO.ofExcept (V1.Sierra.parse (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f))))
    programs := programs + 1
    for (n,d) in p.types do
      let some flags := p.declared.lookup n | continue
      match Composite.recompute p n with
      | some i =>
        require s!"{e.fileName}: type {n} ({d.generic}) declared {flags}, upstream rules give {i.flags}"
          (i.flags == flags)
        agree := agree + 1
      | none =>
        unknown := match unknown.lookup d.generic with
          | some k => (d.generic, k+1) :: unknown.filter (·.1 != d.generic)
          | none => (d.generic, 1) :: unknown
  let sorted := unknown.toArray.qsort (·.1 < ·.1) |>.toList
  IO.println s!"corpus: {programs} programs, {agree} declared vectors recomputed and equal, 0 disagreements"
  IO.println s!"corpus: refused as unrecomputable: {sorted.map fun (g,k) => s!"{g}={k}"}"

def main (argv : List String) : IO Unit := do
  synthetic
  if let [folder] := argv then
    if ← System.FilePath.isDir folder then corpus folder
