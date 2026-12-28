import HairyCairoChecker.Source.InvocationPlan
import HairyCairoSpec.Source.Addresses

/-!
# The Sierra program expected for `sn_addresses`

Four signatures, all operations and all six calls. The literals, the results of branches, the joins and the user
functions are resolved in the declarations of the program at hand. The two paths that need equal `ap` changes fix
the alignment policy.
-/

namespace HairyCairoChecker.Source.AddressPlan

open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address HairyCairoChecker.V1
open ProgramProof InvocationPlan

/-- Concrete type IDs, named by their role in the source. -/
structure Types where
  /-- Range-check pointer. -/
  rc : Nat
  /-- Canonical field residue. -/
  field : Nat
  /-- ContractAddress. -/
  address : Nat
  /-- ClassHash. -/
  hash : Nat
  /-- Address default. -/
  one : Nat
  /-- Hash default. -/
  two : Nat
  /-- The five caller arguments in source order. -/
  a : Nat
  /-- Negative one. -/
  b : Nat
  /-- The excluded endpoint. -/
  c : Nat
  /-- The small hash. -/
  d : Nat
  /-- Negative five. -/
  e : Nat

private def constant (p : V1.Sierra) (id ty : Nat) (n : Int) : Bool := Id.run do
  let some ⟨"Const",[t,v]⟩ := p.types.lookup id | return false
  return parse t == some (.ty ty) && parse v == some (.value n) &&
    p.declared.lookup id == some [false,false,false,false]

private def scalar (p : V1.Sierra) (id : Nat) (name : String) : Bool :=
  plainType p id name && p.typeSize id == some 1 &&
    p.declared.lookup id == some [true,true,true,false]

/-- All eleven types, including the seven signed mathematical constants. -/
def types (p : V1.Sierra) : Option Types := do
  let ids := p.types.map Prod.fst
  let [rc,e,d,c,b,a,two,hash,one,address,field] := ids | none
  guard (decide ids.Nodup && p.declared.length == ids.length)
  guard (plainType p rc "RangeCheck" && p.typeSize rc == some 1 &&
    p.declared.lookup rc == some [true,false,false,false])
  guard (scalar p address "ContractAddress" && scalar p hash "ClassHash" && scalar p field "felt252")
  guard (constant p one field 1 && constant p two field 2)
  guard (constant p a field 0x123 && constant p b field (-1) && constant p c field limit &&
    constant p d field 0x456 && constant p e field (-5))
  return ⟨rc,field,address,hash,one,two,a,b,c,d,e⟩

private def helper (t : Types) (stem : String) (fallback entry : Nat) : List Row :=
  [.invoke (stem ++ "_try_from_felt252") [] [0,1] [(none,[2,3]),(some (entry+6),[4])],
    align,next (stem ++ "_to_felt252") [] [3] [5],store t.rc 2 2,store t.field 5 5,.ret [2,5],
    align,next "const_as_immediate" [.ty fallback] [] [6],store t.rc 4 4,
    store t.field 6 6,.ret [4,6]]

private def invoke (t : Types) (target literal rc n : Nat) : List Row :=
  [next "const_as_immediate" [.ty literal] [] [n],store t.rc rc rc,store t.field n n,
    next "function_call" [.fn target] [rc,n] [n+1,n+2]]

private def add (x y z : Nat) := next "felt252_add" [] [x,y] [z]

/-- All 63 statements, with precise fallthroughs, failures and caller order. -/
def plan (t : Types) (address hash consts : Nat) : List Row :=
  helper t "contract_address" t.one 0 ++ helper t "class_hash" t.two 11 ++
  [next "contract_address_const" [.value 0xabc] [] [0],next "contract_address_to_felt252" [] [0] [1],
   next "class_hash_const" [.value 0xdef] [] [2],next "class_hash_to_felt252" [] [2] [3],
   store t.field 1 1,add 1 3 4,store t.field 4 4,.ret [4]] ++
  invoke t address t.a 0 1 ++ invoke t address t.b 2 4 ++ invoke t address t.c 5 7 ++
  invoke t hash t.d 8 10 ++ invoke t hash t.e 11 13 ++
  [next "function_call" [.fn consts] [] [16],add 3 6 17,store t.field 17 17,
   add 17 9 18,store t.field 18 18,add 18 12 19,store t.field 19 19,
   add 19 15 20,store t.field 20 20,add 20 16 21,store t.rc 14 14,store t.field 21 21,.ret [14,21]]

/-- Exact signatures in declaration order, including implicit arguments. -/
def signature (p : V1.Sierra) (t : Types) (address hash consts main : SFunc) : Bool :=
  p.libfuncs.length == 20 && decide [address.id,hash.id,consts.id,main.id].Nodup &&
    [address,hash].all (fun f => f.params == [(0,t.rc),(1,t.field)] && f.rets == [t.rc,t.field]) &&
    consts.params.isEmpty && consts.rets == [t.field] &&
    main.params == [(0,t.rc)] && main.rets == [t.rc,t.field]

/-- The nominal signatures and the exact entire statement list. -/
def abi (p : V1.Sierra) (address hash consts main : SFunc) : Bool :=
  (types p).any fun t => signature p t address hash consts main &&
    decide (Matches p (plan t address.id hash.id consts.id))

theorem binding {p : V1.Sierra} {address hash consts main : SFunc}
    (h : abi p address hash consts main) :
    ∃ t, types p = some t ∧ signature p t address hash consts main ∧
      Matches p (plan t address.id hash.id consts.id) := by
  simpa only [abi,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

/-- Four alignment rows are charged, including the two zeros. -/
def alignments := [(1,1),(6,0),(12,1),(17,0)]

/-- The only branch deltas on top of the conversion are one cell of padding
on each accepted arm. The machine proof executes this allocation. -/
def change (i : Nat) : Nat := (alignments.lookup i).getD 0

/-- All certificate amounts, including the zero amount at every non-align site. -/
def certified (t : Cert) : Bool :=
  t.stmts.size == 63 && (List.range 63).all fun i => t.stmts[i]?.map (·.align) == some (change i)

/-- Metering, including the branch alignments absent from the empty gas ledger. -/
def solve := ProgramProof.aligned change

end HairyCairoChecker.Source.AddressPlan
