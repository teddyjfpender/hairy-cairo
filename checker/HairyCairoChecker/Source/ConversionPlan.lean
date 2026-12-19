import HairyCairoChecker.Source.InvocationPlan
import HairyCairoSpec.Source.Conversions

/-! # Exact declarations and dataflow of conversions

Use the identifiers of the parsed artifact, whether dense or sparse.
All four constant types, all option user types, tuple fields, usage flags
and branch destinations are part of the checked plan.
-/

namespace HairyCairoChecker.Source.ConversionPlan

open HairyCairoSpec.Source.Conversions HairyCairoChecker.V1 ProgramProof InvocationPlan

private def option8 := [984355874,910545020,566788301,563540866,3286940376,807018759,2077592775,62512633]
private def option32 := [1973348684,2372715026,2151233904,1622058185,1250014282,4192710537,3122141780,26974948]
private def option64 := [3467799374,3536687140,1362216670,4153269392,2260195085,3660381787,2628346272,22460082]

/-- A nominal target width together with its constant and option type. -/
structure Target where
  /-- Original scalar name. -/
  name : String
  /-- Actual word type. -/
  scalar : Nat
  /-- Actual type of the fallback value. -/
  fallback : Nat
  /-- Actual nominal Option type. -/
  option : Nat

/-- All original IDs referenced by the source and the generic operations. -/
structure Types where
  /-- The u128 source word. -/
  input : Nat
  /-- The sole closed call argument. -/
  literal : Nat
  /-- Exactly the empty tuple. -/
  unit : Nat
  /-- Target for the first narrowing. -/
  byte : Target
  /-- Target for the second narrowing. -/
  small : Target
  /-- Target for the third narrowing. -/
  wide : Target
  /-- The widened scalar. -/
  field : Nat
  /-- Exact product of the three options and the widened scalar. -/
  tuple : Nat
  /-- Range-check cursor. -/
  rc : Nat

private def constant (p : V1.Sierra) (id ty : Nat) (n : Int) : Bool := Id.run do
  let some ⟨"Const",[t,v]⟩ := p.types.lookup id | return false
  return parse t == some (.ty ty) && parse v == some (.value n) &&
    p.declared.lookup id == some [false,false,false,false]

private def regular (p : V1.Sierra) (id size : Nat) : Bool :=
  p.typeSize id == some size && p.declared.lookup id == some [true,true,true,false]

private def exactTarget (p : V1.Sierra) (t : Target) (unit : Nat) (key : List Nat) (n : Nat) : Bool :=
  plainType p t.scalar t.name && regular p t.scalar 1 &&
    fields p t.option "Enum" key == some [t.scalar,unit] && regular p t.option 2 &&
    constant p t.fallback t.scalar n

/-- Exactly the nominal types of this release pair, including all
properties that could change linearity. Debug names are ignored. -/
def types (p : V1.Sierra) : Option Types := do
  let ids := p.types.map Prod.fst
  let [input,c3,c2,c1,sampleId,u8,unit,o8,u32,o32,u64,o64,field,tuple,rc] := ids | none
  let t : Types := ⟨input,sampleId,unit,⟨"u8",u8,c1,o8⟩,⟨"u32",u32,c2,o32⟩,
    ⟨"u64",u64,c3,o64⟩,field,tuple,rc⟩
  guard (decide ids.Nodup && p.declared.length == ids.length)
  guard (plainType p input "u128" && regular p input 1 && constant p sampleId input sample.val)
  guard (fields p unit "Struct" tupleId == some [] && p.typeSize unit == some 0 &&
    p.declared.lookup unit == some [true,true,true,true])
  guard (exactTarget p t.byte unit option8 1 && exactTarget p t.small unit option32 2 &&
    exactTarget p t.wide unit option64 3)
  guard (plainType p field "felt252" && regular p field 1 &&
    fields p tuple "Struct" tupleId == some [o8,o32,o64,field] && regular p tuple 7)
  guard (plainType p rc "RangeCheck" && p.typeSize rc == some 1 &&
    p.declared.lookup rc == some [true,false,false,false])
  return t

private def castRows (t : Types) (k : Target) (i rc n : Nat) : List Row :=
  [next "dup" [.ty t.input] [1] [1,n],
   .invoke "downcast" [.ty t.input,.ty k.scalar] [rc,n] [(none,[n+1,n+2]),(some (i+7),[n+3])],
   align,
   next "enum_init" [.ty k.option,.value 0] [n+2] [n+4],
   store t.rc (n+1) (n+5),store k.option (n+4) (n+6),jump (i+12),
   align,next "struct_construct" [.ty t.unit] [] [n+7],
   next "enum_init" [.ty k.option,.value 1] [n+7] [n+8],
   store t.rc (n+3) (n+5),store k.option (n+8) (n+6)]

private def unwrapRows (v : Upstream) (t : Types) (k : Target) (i x n : Nat) : List Row :=
  let op := if v == .cairo222 then "enum_match_v2" else "enum_match"
  [.invoke op [.ty k.option] [x] [(none,[n]),(some (i+4),[n+1])],
   align,store k.scalar n (n+2),jump (i+8),align,next "drop" [.ty t.unit] [n+1] [],
   next "const_as_immediate" [.ty k.fallback] [] [n+3],store k.scalar (n+3) (n+2),
   next (k.name ++ "_to_felt252") [] [n+2] [n+4]]

/-- Full ordered statement sequence. Each join uses the same IDs for
both alternatives, but only one arm carries the successful operand. -/
def plan (v : Upstream) (t : Types) (callee : Nat) : List Row :=
  castRows t t.byte 0 0 2 ++ castRows t t.small 12 7 11 ++ castRows t t.wide 24 16 20 ++
    [next "u128_to_felt252" [] [1] [29],next "struct_construct" [.ty t.tuple] [8,17,26,29] [30],
     store t.rc 25 25,store t.tuple 30 30,.ret [25,30],
     next "const_as_immediate" [.ty t.literal] [] [1],store t.rc 0 0,store t.input 1 1,
     next "function_call" [.fn callee] [0,1] [2,3],
     next "struct_deconstruct" [.ty t.tuple] [3] [4,5,6,7]] ++
    unwrapRows v t t.byte 46 4 8 ++ unwrapRows v t t.small 55 5 13 ++ unwrapRows v t t.wide 64 6 18 ++
    [next "felt252_add" [] [12,17] [23],store t.field 23 23,
     next "felt252_add" [] [23,22] [24],store t.field 24 24,
     next "felt252_add" [] [24,7] [25],store t.rc 2 2,store t.field 25 25,.ret [2,25]]

/-- Exact function signatures and declaration table. -/
def signature (p : V1.Sierra) (t : Types) (helper main : SFunc) : Bool :=
  p.libfuncs.length == 39 && helper.id != main.id &&
    helper.params == [(0,t.rc),(1,t.input)] && helper.rets == [t.rc,t.tuple] &&
    main.params == [(0,t.rc)] && main.rets == [t.rc,t.field]

/-- Signature and body together, including the direct call target. -/
def abi (v : Upstream) (p : V1.Sierra) (helper main : SFunc) : Bool :=
  (types p).any fun t => signature p t helper main && decide (Matches p (plan v t helper.id))

theorem binding {v : Upstream} {p : V1.Sierra} {helper main : SFunc}
    (h : abi v p helper main) :
    ∃ t, types p = some t ∧ signature p t helper main ∧ Matches p (plan v t helper.id) := by
  simpa only [abi,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

end HairyCairoChecker.Source.ConversionPlan
