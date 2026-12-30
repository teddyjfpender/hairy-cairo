import HairyCairoSpec.Contract.Entry
import HairyCairoSpec.Contract.Rewrite

/-!
# Controls for class hashes and for methods with two meanings

The other half of the controls for `Rewrite.lean`: `RewriteControls.lean` has the first one. See
docs/spec/24-source-to-sierra.md, section 24.8.3.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

private def text (s : String) : ByteArray := s.toUTF8

/-- A hash for the controls. The checker uses Keccak. -/
private def short (s : String) : Nat := s.length

private def pair : Hash := fun x y => 100 * x + y

/-- A host with cells by address. It replaces the class unless the hash is 13. -/
private def cells : Host (List (Felt × Felt)) := fun w op args => match op.name, args with
  | "StorageRead", [_, [a]] => (.done [[(w.lookup a).getD 0]], w)
  | "StorageWrite", [_, [a], [x]] => (.done [], (a, x) :: w)
  | "ReplaceClass", [[x]] => (if x = 13 then .failed [99] else .done [], w)
  | "EmitEvent", _ => (.done [], w)
  | _, _ => (.failed [], w)

/-! ## Class hashes -/

private def imports : String := "use starknet::{ClassHash, SyscallResultTrait};"
private def replacement : String := "starknet::syscalls::replace_class_syscall(new).unwrap_syscall();"

/-- What `f` does with this parameter. `before` stands in front of the contract. -/
private def swapped (use body : String) (x : Felt) (storage : String := "sum: u128") (before : String := "") (type_ : String := "ClassHash") :
    Option (List (Felt × List (List Felt)) × Final) :=
  match readSource short none [(["crate"], text (before ++ " #[starknet::contract] mod c { " ++ use ++ " use core::num::traits::Zero;
      #[storage] struct Storage { " ++ storage ++ " }
      #[event] #[derive(Drop, starknet::Event)] enum Event { Swapped: Swapped } #[derive(Drop, starknet::Event)] struct Swapped { by: ClassHash }
      #[external(v0)] fn f(ref self: ContractState, new: " ++ type_ ++ ") { " ++ body ++ " } }"))] with
  | .ok c => (c.entries.find? (·.name = "f")).bind fun e => match e.act with
      | .ok a => (a.run pair c.program 60 cells [] [x] []).map fun (t, r, _) => (t.map fun e => (e.request.selector, e.request.args), r)
      | .error _ => none
  | .error _ => none

private def selector (op : String) : Felt := Elab.why op

/-- The class is replaced, and then the event goes out. A failure of the host ends the call with its data. -/
example : swapped imports ("assert(new.is_non_zero(), 'no'); " ++ replacement ++ " self.emit(Swapped { by: new });") 12 =
    some ([(selector "ReplaceClass", [[12]]), (selector "EmitEvent", [[7], [12]])], .returned []) := by decide +kernel
example : swapped imports (replacement ++ " self.emit(Swapped { by: new });") 13 =
    some ([(selector "ReplaceClass", [[13]])], .panicked [99]) := by decide +kernel
example : swapped imports ("assert(new.is_non_zero(), 'no'); " ++ replacement) 0 = some ([], .panicked [Elab.why "no"]) := by decide +kernel
/-- The range of the parameter is the one of a class hash. -/
example : swapped imports replacement (Felt.ofNat' (2 ^ 251)) = some ([], .panicked [Elab.why "Failed to deserialize param #1"]) := by
  decide +kernel
/-- The function under its own name, if it comes from its own path. -/
example : swapped (imports ++ " use starknet::syscalls::replace_class_syscall;") "replace_class_syscall(new).unwrap_syscall();" 12 =
    some ([(selector "ReplaceClass", [[12]])], .returned []) := by decide +kernel
example : swapped (imports ++ " use starknet::syscalls::library_call_syscall as replace_class_syscall;") "replace_class_syscall(new).unwrap_syscall();" 12 =
    none := by decide +kernel

/-- `ClassHash` from another place, or with another name. -/
example : swapped "use super::q::ClassHash; use starknet::SyscallResultTrait;" replacement 12 "sum: u128" "mod q { pub struct ClassHash { x: felt252 } }" =
    none := by decide +kernel
example : swapped "use starknet::EthAddress as ClassHash; use starknet::SyscallResultTrait;" replacement 12 = none := by decide +kernel
example : swapped "use starknet::SyscallResultTrait;" replacement 12 = none := by decide +kernel

/-- Another method for the result: one of the project, one without the import, and `unwrap`, whose panic has other data. -/
example : swapped imports replacement 12 "sum: u128" "mod q { pub trait Q<T> { fn unwrap_syscall(self: T); } }" = none := by decide +kernel
example : swapped "use starknet::ClassHash;" replacement 12 = none := by decide +kernel
example : swapped imports "starknet::syscalls::replace_class_syscall(new).unwrap();" 12 = none := by decide +kernel
/-- A result that nobody looks at, another system call, and a call inside a block. -/
example : swapped imports "let _r = starknet::syscalls::replace_class_syscall(new);" 12 = none := by decide +kernel
example : swapped imports "starknet::syscalls::library_call_syscall(new).unwrap_syscall();" 12 = none := by decide +kernel
example : swapped imports ("if new.is_non_zero() { " ++ replacement ++ " }") 12 = none := by decide +kernel

/-- A class hash in storage is not read, because a word that is none gives another panic. A variable that the class would share its address
with is refused: here the names have as many letters. -/
example : swapped imports "self.at_.write(new);" 12 "at_: ClassHash" = none := by decide +kernel
example : swapped imports replacement 12 "sixtyy: u128" = none := by decide +kernel
example : swapped imports replacement 12 "fifty: u128" = none := by decide +kernel

/-! ## A method of a component with the name of an entry point -/

/-- A contract with the entry point `go`, whose body is `call`, and a component with a function `go`. `others` stand in front, and `inner` in the component. -/
private def namesake (call others inner contract more : String) (alias_ : String := "impl I = part::Inner<ContractState>;")
    (generated : Bool := false) : Except Refusal Elab.Contract :=
  let go := if generated then "#[abi(per_item)] #[generate_trait] impl Go of OwnTrait { #[external(v0)]"
    else "#[abi(embed_v0)] impl Go of super::IGo<ContractState> {"
  readSource short none [(["crate"], text ("mod p { #[starknet::component] pub mod part { use starknet::storage::StoragePointerWriteAccess;
      #[storage] pub struct Storage { sum: u8 } #[event] #[derive(Drop, starknet::Event)] pub enum Event { }
      #[generate_trait] pub impl Inner<T, +HasComponent<T>> of InnerTrait<T> { fn go(ref self: ComponentState<T>, x: u8) { self.sum.write(x); }
        fn twice(ref self: ComponentState<T>, x: u8) { self.go(x); } } " ++ inner ++ " } }
    #[starknet::interface] pub trait IGo<T> { fn go(ref self: T, x: u8); fn stop(self: @T) -> u8 " ++ more ++ " } " ++ others ++ "
    #[starknet::contract] mod c { use super::p::part; component!(path: part, storage: p, event: PartEvent); " ++ alias_ ++ "
      #[storage] struct Storage { #[substorage(v0)] p: part::Storage }
      #[event] #[derive(Drop, starknet::Event)] enum Event { PartEvent: part::Event } " ++ contract ++ "
      " ++ go ++ " fn go(ref self: ContractState, x: u8) { " ++ call ++ " }
        fn stop(self: @ContractState) -> u8 { 1 } } }"))]

/-- What the entry point `go` of `namesake` does with 4. -/
private def both (call : String) (others : String := "") (inner : String := "") (contract : String := "") (more : String := "")
    (generated : Bool := false) : Option (List (List (List Felt)) × Final) :=
  match namesake call others inner contract more (generated := generated) with
  | .ok c => (c.entries.find? (·.name = "go")).bind fun e => match e.act with
      | .ok a => (a.run pair c.program 60 cells [] [4] []).map fun (t, r, _) => (t.map (·.request.args), r)
      | .error _ => none
  | .error _ => none

private def once : Option (List (List (List Felt)) × Final) := some ([[[0], [3], [4]]], .returned [])

example : both "self.p.go(x);" "" "" "" ";" = once := by decide +kernel
/-- A generated trait in the caller need not have a state argument. The exception applies only there. -/
example : both "self.p.go(x);" "" "" "" ";" true = once := by decide +kernel
example : both "self.p.go(x);" "mod q { #[generate_trait] impl More of MoreTrait { fn go(ref self: ContractState, x: u8) { } } }" "" "" ";" true = none := by
  decide +kernel
/-- A function of the component that calls the other one there. In its text the name has one meaning, also if the contract calls both. -/
example : both "self.p.twice(x);" "" "" "" ";" = once := by decide +kernel
example : both "self.p.go(x); self.p.twice(x);" "" "" "" ";" = some ([[[0], [3], [4]], [[0], [3], [4]]], .returned []) := by decide +kernel
/-- Not read: a call at another place, and one that calls the contract itself. -/
example : both "let _y = self.p.go(x);" "" "" "" ";" = none := by decide +kernel
example : both "if x == 4 { self.p.go(x); }" "" "" "" ";" = none := by decide +kernel
example : both "self.go(x);" "" "" "" ";" = none := by decide +kernel
/-- The interface has another impl, which can be one for the storage of the component. -/
example : both "self.p.go(x);" "mod q { impl More<T> of super::IGo<T> { fn go(ref self: T, x: u8) { } fn stop(self: @T) -> u8 { 2 } } }" "" "" ";" = none := by
  decide +kernel
example : both "self.p.go(x);" "mod q { impl More of super::IGo<u8> { fn go(ref self: u8, x: u8) { } fn stop(self: @u8) -> u8 { 2 } } }" "" "" ";" = none := by
  decide +kernel
example : both "self.p.go(x);" "mod q { pub(crate) impl More<T> of super::IGo<T> { fn go(ref self: T, x: u8) { } fn stop(self: @T) -> u8 { 2 } } }" "" "" ";" =
    none := by decide +kernel
/-- Two functions of this name in the component. -/
example : both "self.p.go(x);" "" "#[generate_trait] pub impl Second<T, +HasComponent<T>> of SecondTrait<T> { fn go(ref self: ComponentState<T>, x: u8) { } }" ""
    ";" = none := by decide +kernel
example : both "self.p.twice(x);" "" "#[generate_trait] pub impl Second<T, +HasComponent<T>> of SecondTrait<T> { fn go(ref self: ComponentState<T>, x: u8) { } }" ""
    ";" = none := by decide +kernel
/-- A trait for the state of the contract whose function has another `self`: the state of the component, or its storage. With the state itself it is read. -/
private def more (self_ : String → String) : Option (List (List (List Felt)) × Final) :=
  both "self.p.go(x);" ("mod q { use super::p::part; use starknet::storage::{FlattenedStorage, Mutable}; pub trait IMore<T> { fn go(" ++ self_ "T" ++ ", x: u8); } }
    mod d { use super::p::part; use starknet::storage::{FlattenedStorage, Mutable}; impl More of super::q::IMore<ContractState> { fn go(" ++ self_ "ContractState" ++ ", x: u8) { } } }")
    "" "" ";"
example : more ("ref self: " ++ ·) = once := by decide +kernel
example : more ("self: @" ++ ·) = once := by decide +kernel
example : more ("ref self: part::ComponentState<" ++ · ++ ">") = none := by decide +kernel
example : more ("self: @part::ComponentState<" ++ · ++ ">") = none := by decide +kernel
example : more (fun _ => "self: FlattenedStorage<Mutable<part::Storage>>") = none := by decide +kernel

/-- The reason has no name that the reader made. Here the contract does not name the impl of the component. -/
example : (match namesake "self.p.go(x);" "" "" "" ";" "" with
  | .ok c => c.entries.filterMap fun e => match e.act with | .error why => some (e.name, why) | .ok _ => none
  | .error _ => []) = [("go", .unsupported "`self.p.go`")] := by decide +kernel

/-! ## The request to replace the class -/

/-- Only a write of one cell to the address of the class changes. -/
example : (match Elab.restored 6 (.ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [.word 6], [.word 1]] none (.ret [])) with
  | .ask op [[.word x]] none (.ret []) => some (op, x) | _ => none) = some (Elab.replaceClass, 1) := by decide +kernel
example : (match Elab.restored 6 (.ask ⟨"StorageWrite", [1, 1, 1], []⟩ [[.word 0], [.word 7], [.word 1]] none (.ret [])) with
  | .ask op _ _ _ => some op.name | _ => none) = some "StorageWrite" := by decide +kernel

end HairyCairoSpec.Contract
