import HairyCairoChecker.SierraCasm.Sierra
import HairyCairoSpec.Refine.AutomaticDomain

/-! # Declarations of the metered wrapper

Exact nominal declarations of the metered empty-return wrapper in Cairo 2.22.
The fixed numbers refer to the original Sierra ids. No code or heap judgment
follows from this check. The outcome checker inspects every instruction separately. -/

namespace HairyCairoChecker.V1.MeteredLayout

open HairyCairoSpec HairyCairoSpec.Refine.TypedFlow

/-- The Cairo short string `Input too long for arguments`. -/
def trailing : Int := 7733229381460288120802334208475838166080759535023995805565484692595

/-- The Cairo short string `Out of gas`. -/
def lowGas : Int := 375233589013918064796019

private inductive Arg where
  | ty (id : Nat)
  | func (id : Nat)
  | tag (limbs : List Nat)
  | value (k : Int)
  deriving DecidableEq

private def project (j : Lean.Json) : Option Arg := do
  let obj ← j.getObj?.toOption
  guard (obj.size == 1)
  if let some t := typeArg j then return .ty t
  if let some f := (j.getObjVal? "UserFunc" >>= idOf).toOption then return .func f
  if let some u := (j.getObjVal? "UserType").toOption then
    return .tag (← (u.getObjValAs? (List Nat) "id").toOption)
  return .value (← valueArg j)

private def row (d : Nat × Decl) : Option (String × List Arg) := do
  return (d.2.generic, ← d.2.args.mapM project)

private def tuple : Arg :=
  .tag [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]

private def types : List (String × List Arg) :=
  [("RangeCheck", []),
   ("Struct", [.tag [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629]]),
   ("Const", [.ty 11,.value lowGas]), ("Const", [.ty 11,.value trailing]),
   ("Array", [.ty 11]), ("Snapshot", [.ty 4]),
   ("Struct", [.tag [3300335458,1649952866,1586379173,11667290,4275777335,629657412,779741659,29027239],.ty 5]),
   ("Struct", [tuple,.ty 6]), ("System", []), ("Struct", [tuple,.ty 1,.ty 4]),
   ("Enum", [.tag [2427169254,4171638567,3196828207,1198346347,11934289,1525052596,1102648067,10039750],
             .ty 7,.ty 9]),
   ("felt252", []), ("Box", [.ty 11]), ("GasBuiltin", [])]

private def libfuncs : List (String × List Arg) :=
  [("revoke_ap_tracking", []), ("withdraw_gas", []), ("branch_align", []),
   ("struct_deconstruct", [.ty 6]), ("array_snapshot_pop_front", [.ty 11]),
   ("drop", [.ty 5]), ("drop", [.ty 12]), ("function_call", [.func 1]),
   ("enum_init", [.ty 10,.value 1]), ("store_temp", [.ty 0]), ("store_temp", [.ty 13]),
   ("store_temp", [.ty 8]), ("store_temp", [.ty 10]), ("redeposit_gas", []),
   ("array_new", [.ty 11]), ("snapshot_take", [.ty 4]), ("drop", [.ty 4]),
   ("struct_construct", [.ty 6]), ("struct_construct", [.ty 7]), ("enum_init", [.ty 10,.value 0]),
   ("drop", [.ty 6]), ("function_call", [.func 2]), ("const_as_immediate", [.ty 3]),
   ("store_temp", [.ty 11]), ("function_call", [.func 3]), ("const_as_immediate", [.ty 2]),
   ("array_append", [.ty 11]), ("struct_construct", [.ty 1]), ("struct_construct", [.ty 9]),
   ("store_temp", [.ty 9])]

/-- Exact wrapper and helper signatures, including argument and result order. -/
def declared (p : Sierra) : Bool :=
  p.stmts.size == 52 && p.funcs.length == 4 &&
  p.types.map Prod.fst == List.range 14 && p.libfuncs.map Prod.fst == List.range 30 &&
  p.types.mapM row == some types && p.libfuncs.mapM row == some libfuncs &&
  (List.range 14).map p.typeSize ==
    [some 1,some 0,none,none,some 2,some 2,some 2,some 2,some 1,some 2,some 3,some 1,some 1,some 1] &&
  p.funcs.map (fun f => (f.id,f.entry,f.params,f.rets)) ==
    [(0,0,[(0,0),(1,13),(2,8),(3,6)],[0,13,8,10]),(1,38,[],[9]),(2,42,[],[9]),(3,46,[(0,11)],[9])]

/-- The full representable host domain after paying the wrapper's 10,000
precharge. The explicit bound leaves room for the 8,630 refund. This
signature exists only for the entry, never for a general GasBuiltin. -/
def inputs : List Ty :=
  [scalar .rc, scalar (.carry (2^64-10001) (by decide)), scalar (.handle .system),
   .mk (some 6) [.field,.field]]

/-- Additional parameter domain for a previously undecoded nominal calldata
span. The wrapper only tests its endpoints and drops the returned box. -/
def parameters (p : Sierra) (f : SFunc) : Option (List Ty) := do
  guard (f.entry == 0 && f.params == [(0,0),(1,13),(2,8),(3,6)] && f.rets == [0,13,8,10] &&
    declared p)
  return inputs

/-- Type properties of the linear felt array and its error and result
aggregates. The snapshot, calldata and success tuple can also be copied. -/
def arrayProperties (p : Sierra) (n : Nat) : Option (List Bool) := do
  guard (4 ≤ n && n ≤ 10 && n != 8 && declared p)
  return [true,true,n == 5 || n == 6 || n == 7,false]

-- Declarations used on the funded empty-calldata path of the separate
-- counter. Keep this path-specific recognition out of the all-functions
-- analysis above.
private def getterTypes : List (Nat × String × List Arg) :=
  [(0,"RangeCheck",[]), (8,"felt252",[]), (11,"StorageBaseAddress",[]), (18,"u128",[]),
   (31,"Struct",[.tag [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629]]),
   (32,"Array",[.ty 8]), (33,"Struct",[tuple,.ty 31,.ty 32]), (35,"Snapshot",[.ty 32]),
   (36,"Struct",[.tag [3300335458,1649952866,1586379173,11667290,4275777335,629657412,779741659,29027239],.ty 35]),
   (37,"Struct",[tuple,.ty 36]), (38,"Const",[.ty 39,.value 0]), (39,"u32",[]),
   (40,"StorageAddress",[]),
   (41,"Struct",[.tag [2843127536,1201337803,3345126991,3644968720,88077036,1395244502,3188110924,33385695],.ty 11]),
   (42,"System",[]),
   (43,"Enum",[.tag [2427169254,4171638567,3196828207,1198346347,11934289,1525052596,1102648067,10039750],
               .ty 37,.ty 33]), (45,"GasBuiltin",[])]

private def getterProps (i : Nat) : List Bool :=
  if i == 38 then [false,false,false,false]
  else if [0,42,45].contains i then [true,false,false,false]
  else [true,true,![32,33,43].contains i,i == 31]

private def getterOps (key : Int) : List (Nat × String × List Arg) :=
  [(0,"revoke_ap_tracking",[]), (1,"withdraw_gas",[]), (2,"branch_align",[]),
   (3,"struct_deconstruct",[.ty 36]), (4,"array_snapshot_pop_front",[.ty 8]),
   (5,"drop",[.ty 35]), (9,"store_temp",[.ty 0]), (10,"store_temp",[.ty 45]),
   (11,"store_temp",[.ty 42]), (12,"store_temp",[.ty 43]), (13,"storage_base_address_const",[.value key]),
   (14,"struct_construct",[.ty 41]), (15,"snapshot_take",[.ty 41]), (16,"drop",[.ty 41]),
   (17,"struct_deconstruct",[.ty 41]), (18,"rename",[.ty 11]), (19,"storage_address_from_base",[]),
   (20,"const_as_immediate",[.ty 38]), (21,"store_temp",[.ty 39]), (22,"store_temp",[.ty 40]),
   (23,"storage_read_syscall",[]), (24,"store_temp",[.ty 8]), (25,"u128s_from_felt252",[]),
   (26,"redeposit_gas",[]), (27,"u128_to_felt252",[]), (28,"array_new",[.ty 8]),
   (29,"array_append",[.ty 8]), (30,"snapshot_take",[.ty 32]), (31,"drop",[.ty 32]),
   (32,"struct_construct",[.ty 36]), (33,"struct_construct",[.ty 37]), (34,"enum_init",[.ty 43,.value 0])]

private def getterSites : List (Nat × Nat) :=
  [(0,0),(1,1),(2,2),(3,3),(4,4),(15,2),(16,5),(17,13),(18,14),(19,15),(20,16),(21,17),
   (22,18),(23,19),(24,20),(25,21),(26,22),(27,23),(28,2),(29,24),(30,25),(31,2),(32,10),
   (33,26),(34,27),(35,28),(36,29),(37,30),(38,31),(39,32),(40,33),(41,34),(42,9),(43,10),
   (44,11),(45,12)]

/-- Nominal input, result and intermediate types and libfunc identities
on the paid getter path. No check of the other 15 functions is implied. -/
def getter (p : Sierra) (key : Int) : Bool :=
  p.types.map Prod.fst == List.range 46 && p.libfuncs.map Prod.fst == List.range 121 &&
  p.declared.map Prod.fst == List.range 46 && p.funcs.map SFunc.id == List.range 16 &&
  p.funcs.head?.any (fun f => f.entry == 0 && f.params == [(0,0),(1,45),(2,42),(3,36)] &&
    f.rets == [0,45,42,43]) &&
  (getterTypes.all fun (i,d) => (p.types.lookup i).bind (fun x => row (i,x)) == some d &&
    p.declared.lookup i == some (getterProps i)) &&
  getterTypes.map (p.typeSize ·.1) == [some 1,some 1,some 1,some 1,some 0,some 2,some 2,
    some 2,some 2,some 2,none,some 1,some 1,some 1,some 1,some 3,some 1] &&
  ((getterOps key).all fun (i,d) => (p.libfuncs.lookup i).bind (fun x => row (i,x)) == some d) &&
  getterSites.all fun (i,id) => match p.stmts[i]? with
    | some (.invoke seen _ _) => seen == id
    | _ => false

end HairyCairoChecker.V1.MeteredLayout
