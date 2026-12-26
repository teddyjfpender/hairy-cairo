import HairyCairoChecker.SourceSierra.Transfer.Interface
import HairyCairoChecker.LirSierra.Format

/-!
# Resolve the original Sierra transfer declarations

A declaration's position identifies its role in this profile. Its ID can
be sparse and only has to be unique within its own namespace. Compare the
original references to those declarations. Do not rewrite or reparse the
program to obtain a different semantic input.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open Lean (Json)

-- Labels do not determine the meaning of a declaration. When present, a
-- label on a reference must agree with the corresponding declaration.
private def labels (sierra : Json) (nOps : Nat) : Except String Unit := do
  let tys ← getList sierra "type_declarations"
  let ops ← getList sierra "libfunc_declarations"
  let fns ← getList sierra "funcs"
  unless tys.length == 11 && ops.length == nOps && fns.length == 4 do
    throw "OBL-SIERRA-FORMAT: expected the unmetered u128 transfer declaration counts"
  let declared := fun (rows : List Json) => rows.map (·.getObjValD "id")
  let known : List Json → Json → Except String Unit := fun rows ref => do
    unless (declared rows).contains ref do
      throw "OBL-SIERRA-FORMAT: unresolved identifier or inconsistent debug name"
  for row in tys ++ ops do
    for a in ← getList (← row.getObjVal? "long_id") "generic_args" do
      if let .ok ty := a.getObjVal? "Type" then known tys ty
      if let .ok fn := a.getObjVal? "UserFunc" then known fns fn
  for fn in fns do
    let sig ← fn.getObjVal? "signature"
    for t in (← getList sig "param_types") ++ (← getList sig "ret_types") do known tys t
    for v in ← getList fn "params" do known tys (← v.getObjVal? "ty")
  for row in ← getList sierra "statements" do
    if let .ok inv := row.getObjVal? "Invocation" then known ops (← inv.getObjVal? "libfunc_id")

/-- Scarb 2.22.0 can add three empty lists. Accept only those lists when
the field is present. All ordinary Sierra wire checks still apply. -/
def wireFor (sierra : Json) (nOps : Nat) : Except String Unit := do
  certFields sierra "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
    ["debug_info"]
  unless (← sierra.getObjValAs? Nat "version") == 1 do throw "OBL-AUTO-VERSION: expected Sierra JSON v1"
  if let .ok info := sierra.getObjVal? "debug_info" then
    let keys := ["type_names","libfunc_names","user_func_names"]
    certFields info "Sierra debug_info" keys
    for key in keys do
      unless (← getList info key).isEmpty do throw "OBL-SIERRA-FORMAT: nonempty Sierra debug_info"
  (LirSierra.typedShape sierra).mapError fun e => s!"OBL-SIERRA-FORMAT: {e}"
  labels sierra nOps

/-- The ordinary transfer has no jump operation. -/
def wire (sierra : Json) : Except String Unit := wireFor sierra 22

private inductive Parameter where
  | ty (index : Nat)
  | fn (index : Nat)
  | user (name : String)
  | val (n : Int)

private def refers (p : V1.Sierra) (expected : Parameter) (arg : Json) : Bool :=
  match expected with
  | .ty k => (p.types[k]?).any fun d => typeArg arg == some d.1
  | .fn k => (p.funcs[k]?).any fun f => ((arg.getObjVal? "UserFunc").bind idOf).toOption == some f.id
  | .user name => (arg.getObjVal? "UserType").toOption.any fun u =>
      (u.getObjValAs? String "debug_name").toOption == some name &&
      (u.getObjValAs? (List Nat) "id").toOption == some (Keccak.userId name)
  | .val n => valueArg arg == some n

/-- The fixed declaration layout selected by a payment checker. -/
structure Layout where
  /-- A fee adds one output balance and a shared jump on failure. -/
  fee : Bool
  /-- The first operation determines the order of the error helpers. -/
  addFirst : Bool
  /-- Entry of the first panic helper. -/
  helper : Nat
  /-- Each statement's typed operation index, or no index at a return. -/
  sites : List (Option Nat)

-- Entries are declaration positions, not the numeric IDs in the file.
private def types (shape : Layout) : List (String × List Parameter) :=
  let name := if shape.fee then
    "core::panics::PanicResult::<((core::integer::u128, core::integer::u128, core::integer::u128),)>"
    else "core::panics::PanicResult::<((core::integer::u128, core::integer::u128),)>"
  let balances := List.replicate (if shape.fee then 3 else 2) (Parameter.ty 0)
  let first := if shape.addFirst then credit else debit
  let second := if shape.addFirst then debit else credit
  [("u128", []), ("Struct", [.user "core::panics::Panic"]), ("Array", [.ty 5]),
   ("Const", [.ty 5,.val first.val]), ("Const", [.ty 5,.val second.val]), ("felt252", []),
   ("Struct", [.user "Tuple",.ty 1,.ty 2]), ("Struct", .user "Tuple" :: balances),
   ("Struct", [.user "Tuple",.ty 7]), ("Enum", [.user name,.ty 8,.ty 6]),
   ("RangeCheck", [])]

private def operations (shape : Layout) : List (String × List Parameter) :=
  let add := "u128_overflowing_add"
  let sub := "u128_overflowing_sub"
  [("dup", [.ty 0]), (if shape.addFirst then add else sub, []), ("branch_align", []),
   (if shape.addFirst then sub else add, []), ("struct_construct", [.ty 7]),
   ("struct_construct", [.ty 8]), ("enum_init", [.ty 9,.val 0]), ("store_temp", [.ty 10]),
   ("store_temp", [.ty 9]), ("drop", [.ty 0])] ++ (if shape.fee then [("jump",[])] else []) ++
  [("function_call", [.fn 1]), ("enum_init", [.ty 9,.val 1]), ("function_call", [.fn 2]),
   ("const_as_immediate", [.ty 4]), ("store_temp", [.ty 5]), ("function_call", [.fn 3]),
   ("const_as_immediate", [.ty 3]), ("array_new", [.ty 5]), ("array_append", [.ty 5]),
   ("struct_construct", [.ty 1]), ("struct_construct", [.ty 6]), ("store_temp", [.ty 6])]

-- Pin the typed operation at each invocation as well as its behaviour in
-- Code.lean. Several operations, such as store_temp, share a cell semantics.
private def sites : List (Option Nat) :=
  [[0,1,2,3,2,4,5,6,7,8], [2,9,9,10,11,7,8], [2,9,9,9,12,11,7,8],
    [13,14,15], [16,14,15], [17,18,19,20,21]].flatMap fun xs => xs.map some ++ [none]

private def declarations (p : V1.Sierra) (expected : List (String × List Parameter))
    (rows : List (Nat × Decl)) : Bool :=
  expected.length == rows.length && (expected.zip rows).all fun ((name,args),(_,d)) =>
    d.generic == name && args.length == d.args.length &&
    (args.zip d.args).all fun (a,b) => refers p a b

private def functionTable (p : V1.Sierra) (helper : Nat) : Bool :=
  let field := typeAt p 5
  let failure := typeAt p 6
  match p.funcs with
  | [_,a,b,c] => a.entry == helper && b.entry == helper+4 && c.entry == helper+8 &&
    a.params == [] && b.params == [] && c.params == [(0,field)] &&
    [a,b,c].all fun f => f.rets == [failure]
  | _ => false

private def calls (p : V1.Sierra) (uses : List (Option Nat)) : Bool :=
  uses.length == p.stmts.size && (uses.zip p.stmts.toList).all fun
    | (none,.ret _) => true
    | (some i,.invoke id _ _) => (p.libfuncs[i]?).any fun d => d.1 == id
    | _ => false

/-- These unmetered listings always reach the adjacent statement by
fallthrough. An explicit destination at the same index would be erased
by `branchTargets`, yet the upstream compiler rejects that wire form. -/
def fallthrough (p : V1.Sierra) : Bool :=
  p.stmts.toList.zipIdx.all fun
    | (.invoke _ _ branches,i) => branches.all fun b => b.target != some (i+1)
    | (.ret _,_) => true

-- The properties are storable, droppable, duplicatable and zero-sized,
-- in the same order as typeProperties. No properties are silently inferred.
private def properties (p : V1.Sierra) : List (Nat × List Bool) :=
  let copy := [true,true,true,false]
  let move := [true,true,false,false]
  let constant := [false,false,false,false]
  (p.types.map Prod.fst).zip [copy, [true,true,true,true], move, constant, constant,
    copy, move, copy, copy, move, [true,false,false,false]]

/-- Unique declarations in their own namespaces and the exact typed
references of the specified listing. The main signature is checked in `layout`. -/
def Layout.Resolved (shape : Layout) (p : V1.Sierra) : Prop :=
  (p.types.map Prod.fst).Nodup ∧ (p.libfuncs.map Prod.fst).Nodup ∧
  (p.funcs.map SFunc.id).Nodup ∧ p.declared = properties p ∧ fallthrough p = true ∧
  declarations p (types shape) p.types = true ∧
  declarations p (operations shape) p.libfuncs = true ∧ functionTable p shape.helper = true ∧
  calls p shape.sites = true

instance (shape : Layout) (p : V1.Sierra) : Decidable (shape.Resolved p) := by
  unfold Layout.Resolved; infer_instance

/-- The exact two-balance, debit-first transfer declarations. -/
def Resolved (p : V1.Sierra) : Prop :=
  Layout.Resolved ⟨false,false,28,sites⟩ p

instance (p : V1.Sierra) : Decidable (Resolved p) := by
  unfold Resolved; infer_instance

end HairyCairoChecker.V1.SourceSierra.Transfer
