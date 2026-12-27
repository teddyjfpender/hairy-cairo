import HairyCairoSpec.Contract.Entry
import HairyCairoSpec.Contract.Reader

/-!
# Controls for the reader of contracts

Small contracts with their system calls and results, and texts that the reader refuses. See
docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

private def text (s : String) : ByteArray := s.toUTF8

/-- A hash for the controls. The checker uses Keccak. -/
private def short (s : String) : Nat := s.length

private def head : String :=
  "#[starknet::contract] mod c { use starknet::storage::{Map, StorageMapReadAccess, StoragePathEntry, StoragePointerReadAccess,
     StoragePointerWriteAccess};
   use starknet::{ContractAddress, get_caller_address}; use core::num::traits::Zero;
   #[storage] struct Storage { sum: u128, other: felt252, wide: Map<u128, Map<(felt252, u8), u256>> }
   #[event] #[derive(Drop, starknet::Event)] enum Event { Long: Moved }
   #[derive(Drop, starknet::Event)] struct Moved { #[key] who: ContractAddress, by: u128 }
   #[generate_trait] impl Inner of InnerTrait {
     fn bump(ref self: ContractState, by: u128) -> u128 {
       if by == 0 { return 7; } self.sum.write(by); self.sum.read() }
     fn again(ref self: ContractState) { self.again(); } } "

private def file (body : String) : ByteArray :=
  text (head ++ "#[external(v0)] fn grow(ref self: ContractState, by: u128) -> u128 { " ++ body ++ " } }")

/-- A hash for the controls. It keeps the order of the keys. -/
private def pair : Hash := fun x y => 100 * x + y

/-- A host with cells by address. The caller is 77. -/
private def cells : Host (List (Felt × Felt)) := fun w op args => match op.name, args with
  | "StorageRead", [_, [a]] => (.done [[(w.lookup a).getD 0]], w)
  | "StorageWrite", [_, [a], [x]] => (.done [], (a, x) :: w)
  | "GetExecutionInfo", [] => (.done (List.replicate 10 [] ++ [[77, 78, 79]]), w)
  | "EmitEvent", _ => (.done [], w)
  | _, _ => (.failed [], w)

private def ran (body : String) (data : List Felt) (w : List (Felt × Felt)) :
    Option (List (List (List Felt)) × Final) :=
  match readContract short none [(["crate"], file body)] with
  | .ok c => match c.entries with
    | [e] => match e.act with
      | .ok a => (a.run pair c.program 60 cells [] data w).map fun (t, r, _) => (t.map (·.request.args), r)
      | .error _ => none
    | _ => none
  | .error _ => none

/-- Reads and writes in the order of the text, and a result. The hash of `sum` is 3 here. -/
example : ran "let new = self.sum.read() + by; self.sum.write(new); new" [5] [(3, 7)] =
    some ([[[0], [3]], [[0], [3], [12]]], .returned [12]) := by decide +kernel

/-- An overflow panics after the read, and nothing is written. -/
example : ran "let new = self.sum.read() + by; self.sum.write(new); new" [5] [(3, 2 ^ 128 - 1)] =
    some ([[[0], [3]]], .panicked [Elab.why "u128_add Overflow"]) := by decide +kernel

/-- A cell that is no `u128`. -/
example : ran "self.sum.read()" [5] [(3, -1)] =
    some ([[[0], [3]]], .panicked [Elab.why "StoreU128 - non u128"]) := by decide +kernel

/-- The two panics of the wrapper. -/
example : ran "by" [] [] = some ([], .panicked [Elab.why "Failed to deserialize param #1"]) := by decide +kernel
example : ran "by" [1, 2] [] = some ([], .panicked [Elab.why "Input too long for arguments"]) := by decide +kernel

/-- Only the taken branch asks the host, and the rest of the block follows both. -/
example : ran "if by > 1 { self.other.write(9); } self.sum.write(by); by" [2] [] =
    some ([[[0], [5], [9]], [[0], [3], [2]]], .returned [2]) := by decide +kernel
example : ran "if by > 1 { self.other.write(9); } self.sum.write(by); by" [1] [] =
    some ([[[0], [3], [1]]], .returned [1]) := by decide +kernel

/-- The address of an entry of a map: the keys in their order, and the two halves of the value behind each other. -/
example : ran "self.wide.entry(by).read((2, 3)); by" [1] [] =
    some ([[[0], [4010203]], [[0], [4010204]]], .returned [1]) := by decide +kernel
example : ran "self.wide.entry(by).entry((2, 3)).write(9); by" [1] [] =
    some ([[[0], [4010203], [9]], [[0], [4010204], [0]]], .returned [1]) := by decide +kernel
example : ran "self.wide.entry(by).write(9); by" [1] [] = none := by decide +kernel

/-- Another function with `self`: its body stands at the place of the call, and `return` leaves only it. -/
example : ran "self.bump(by) + self.bump(0)" [4] [(3, 1)] =
    some ([[[0], [3], [4]], [[0], [3]]], .returned [11]) := by decide +kernel
example : ran "self.again(); by" [4] [] = none := by decide +kernel

/-- The caller, `Zero`, and an event: the selector and the keys, and then the data. -/
example : ran "let who = get_caller_address(); if who.is_non_zero() { self.emit(Moved { by, who }); } by" [4] [] =
    some ([[], [[4, 77], [4]]], .returned [4]) := by decide +kernel
example : ran "self.emit(Event::Long(Moved { who: Zero::zero(), by })); by" [4] [] =
    some ([[[4, 0], [4]]], .returned [4]) := by decide +kernel
example : ran "self.emit(Moved { by }); by" [4] [] = none := by decide +kernel

/-- What the reader does not know is refused: another method of `self`, a system call inside a loop, and a
value of another type for a storage variable. -/
example : ran "self.clear(); by" [1] [] = none := by decide +kernel
example : ran "loop { self.sum.write(by); break; } by" [1] [] = none := by decide +kernel
example : ran "self.other.write(by); by" [1] [] = none := by decide +kernel

/-- The entry points of the contract with one more declaration, or `none` if the reader refuses it. -/
private def listed (more : String) : Option (List String) :=
  match readContract short none [(["crate"], text ("trait I<T> { fn get(self: @T) -> u128; } " ++ head ++ more ++ " }"))] with
  | .ok c => some (c.entries.map (·.name))
  | .error _ => none

private def get : String := "fn get(self: @ContractState) -> u128 { self.sum.read() } }"

/-- An attribute of the impl decides which functions are entry points. -/
example : listed ("#[abi(embed_v0)] impl A of super::I<ContractState> { " ++ get) = some ["get"] := by decide +kernel
example : listed ("#[generate_trait] #[abi(per_item)] impl A of I { #[external(v0)] " ++ get) = some ["get"] := by
  decide +kernel
example : listed ("#[generate_trait] #[abi(per_item)] impl A of I { " ++ get) = some [] := by decide +kernel
example : listed ("#[generate_trait] impl A of I { " ++ get) = some [] := by decide +kernel

/-- The plugin ignores `#[external(v0)]` in an impl without `#[abi(per_item)]`. The reader refuses it. -/
example : listed ("#[generate_trait] impl A of I { #[external(v0)] " ++ get) = none := by decide +kernel

/-- `#[cfg(..)]` can remove a declaration, so it is refused at every place. -/
example : listed ("#[cfg(test)] #[abi(embed_v0)] impl A of super::I<ContractState> { " ++ get) = none := by decide +kernel
example : listed ("#[abi(embed_v0)] impl A of super::I<ContractState> { #[cfg(test)] " ++ get) = none := by
  decide +kernel
example : listed "#[cfg(test)] #[constructor] fn constructor(ref self: ContractState) { }" = none := by decide +kernel
example : listed "#[cfg(test)] fn two() -> u128 { 2 }" = none := by decide +kernel
example : listed "#[cfg(test)] #[derive(Drop, starknet::Event)] struct A { }" = none := by decide +kernel

/-! ## Components -/

/-- A component in a file of its own: a variable, an event, a constant, a hook and a function that a contract can embed.
The hash of a name is its length, so `sum` has the address 3 and `Up` the selector 2. `params` are the parameters of the
impl `Inner`, and `more` are further declarations. -/
private def partOf (params more : String) : String :=
  "pub trait Any<T> { fn limit(self: @T) -> u128; } #[starknet::component] pub mod part { use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
   #[storage] pub struct Storage { sum: u128 }
   #[event] #[derive(Drop, starknet::Event)] pub enum Event { Up: Up }
   #[derive(Drop, starknet::Event)] pub struct Up { by: u128 }
   pub trait Hook<T> { const LIMIT: u128; fn before(ref self: ComponentState<T>, by: u128) { } }
   #[embeddable_as(GetImpl)] impl Get<T, +HasComponent<T>, impl H: Hook<T>> of super::Any<ComponentState<T>> {
     fn limit(self: @ComponentState<T>) -> u128 { H::LIMIT } }
   #[generate_trait] pub impl Inner<" ++ params ++ "> of InnerTrait<T> {
     fn up(ref self: ComponentState<T>, by: u128) {
       H::before(ref self, by); self.sum.write(self.sum.read() + by); self.emit(Up { by }); } } " ++ more ++ " }"

private def hooked : String := "T, +HasComponent<T>, impl H: Hook<T>"

private def part : String := partOf hooked ""

/-- A contract with this component. `tag` stands before its variant, and `more` are further declarations. -/
private def whole (tag more : String) : String :=
  "#[starknet::contract] mod c { use parts::inner::part; use starknet::storage::StoragePointerReadAccess;
   component!(path: part, storage: p, event: PartEvent);
   #[abi(embed_v0)] impl G = part::GetImpl<ContractState>; impl I = part::Inner<ContractState>;
   #[storage] struct Storage { #[substorage(v0)] p: part::Storage }
   #[event] #[derive(Drop, starknet::Event)] enum Event { " ++ tag ++ " PartEvent: part::Event }
   #[external(v0)] fn go(ref self: ContractState, by: u128) { self.p.up(by); } " ++ more ++ " }"

private def bare : String := "impl H of part::Hook<ContractState> { const LIMIT: u128 = 7; }"

private def hook : String := "impl H of part::Hook<ContractState> { const LIMIT: u128 = 7;
  fn before(ref self: part::ComponentState<ContractState>, by: u128) { assert(self.sum.read() != by, 'no'); } }"

/-- One call of an entry point, with the files of the package. -/
private def built (library source name : String) (data : List Felt) (w : List (Felt × Felt)) :
    Option (List (List (List Felt)) × Final) :=
  match readContract short none [(["crate"], text source), (["parts"], text library), (["parts", "inner"], text part)] with
  | .ok c => (c.entries.find? (·.name = name)).bind fun e => match e.act with
      | .ok a => (a.run pair c.program 60 cells [] data w).map fun (t, r, _) => (t.map (·.request.args), r)
      | .error _ => none
  | .error _ => none

/-- The variant of the contract comes first in the keys of an event, and `#[flat]` leaves it out. -/
example : built "pub mod inner;" (whole "" bare) "go" [5] [(3, 1)] =
    some ([[[0], [3]], [[0], [3], [6]], [[9, 2], [5]]], .returned []) := by decide +kernel
example : built "pub mod inner;" (whole "#[flat]" bare) "go" [5] [(3, 1)] =
    some ([[[0], [3]], [[0], [3], [6]], [[2], [5]]], .returned []) := by decide +kernel

/-- The hook of the contract runs at its place, and it can stop the call. -/
example : built "pub mod inner;" (whole "" hook) "go" [5] [(3, 1)] =
    some ([[[0], [3]], [[0], [3]], [[0], [3], [6]], [[9, 2], [5]]], .returned []) := by decide +kernel
example : built "pub mod inner;" (whole "" hook) "go" [5] [(3, 5)] =
    some ([[[0], [3]]], .panicked [Elab.why "no"]) := by decide +kernel

/-- An embedded function of the component is an entry point. Its constant is the one of the contract. -/
example : built "pub mod inner;" (whole "" bare) "limit" [] [] = some ([], .returned [7]) := by decide +kernel

/-- Without an impl for the hook, or with two, the function is refused, and so is a module that can be absent. -/
example : built "pub mod inner;" (whole "" "") "go" [5] [] = none := by decide +kernel
example : built "pub mod inner;" (whole "" (bare ++ "impl K of part::Hook<ContractState> { }")) "go" [5] [] = none := by
  decide +kernel
example : built "#[cfg(test)] pub mod inner;" (whole "" bare) "go" [5] [] = none := by decide +kernel

/-- Other characters than ASCII are allowed in comments only. -/
example : (listed "// l’été\n").isSome = true := by decide +kernel
example : (listed "fn é() { }").isNone = true := by decide +kernel

/-- A body that the parser cannot read stays as text. Its braces have to fit, so it cannot hide what comes next. -/
example : (Body.text [.sym "}", .sym "{"] (.unsupported "")).toks = none := by decide
example : listed "fn odd() { [1] } #[external(v0)] fn get(self: @ContractState) -> u128 { self.sum.read() }" =
    some ["get"] := by decide +kernel

/-! ## Names with another meaning

Cairo accepts each of these declarations. The reader refuses the contract, or the function that uses the name. -/

/-- The function `f` of a small contract, with declarations before and in it, and whether the reader knows what it does. -/
private def told (before inside body : String) (more : List (List String × ByteArray) := []) : Option Bool :=
  match readContract short none ((["crate"], text (before ++ " #[starknet::interface] trait IO<T> { fn g(self: @T) -> u128; }
     #[starknet::contract] mod c { use starknet::ContractAddress; use starknet::storage::StoragePointerWriteAccess;
     #[storage] struct Storage { sum: u128 } " ++ inside ++
     " #[external(v0)] fn f(ref self: ContractState, a: ContractAddress) -> u128 { " ++ body ++ " } }")) :: more) with
  | .ok c => (c.entries.find? (·.name = "f")).map (·.act.toOption.isSome)
  | .error _ => none

/-- An import gives a name its meaning only from the path of this name. -/
example : told "" "use starknet::get_caller_address;" "let _b = get_caller_address(); 1" = some true := by decide +kernel
example : told "" "use starknet::get_contract_address as get_caller_address;" "let _b = get_caller_address(); 1" = none := by
  decide +kernel

/-- The types of an interface have the meaning of its file. -/
example : told "use starknet::ContractAddress;" "use super::{IODispatcher, IODispatcherTrait};" "IODispatcher { contract_address: a }.g()" =
    some true := by decide +kernel
example : told "use core::integer::u64 as u128;" "use super::{IODispatcher, IODispatcherTrait};"
    "IODispatcher { contract_address: a }.g()" = some false := by decide +kernel

/-- A constant has the type that its own module names. -/
example : told "" "mod M { pub const X: u8 = 255; }" "M::X.into()" = some true := by decide +kernel
example : told "" "mod M { use core::felt252 as u8; pub const X: u8 = 255; }" "M::X.into()" = some false := by decide +kernel

/-- `None` is no constant and no import. -/
example : told "" "const None: Option<u128> = Option::Some(9);" "1" = none := by decide +kernel

/-- A file cannot take the place of a module that is written in its parent. -/
example : told "mod N { pub const Y: u128 = 1; }" "" "1" [(["crate", "N"], text "pub const Y: u128 = 2;")] = none := by decide +kernel
example : told "mod N;" "" "1" [(["crate", "N"], text "pub const Y: u128 = 2;")] = some true := by decide +kernel
example : told "#[cfg(test)] mod N;" "" "1" [(["crate", "N"], text "pub const Y: u128 = 2;")] = none := by decide +kernel

/-! ## Meanings that depend on an order or on a search -/

/-- A variable in a tuple is read when the tuple is used, so a later element can change it. Such a tuple has no meaning here. -/
example : ran "let mut a: u128 = 1; let (p, _q) = (a, { a = 5; self.sum.read() }); p" [2] [] = none := by decide +kernel
example : ran "let a: u128 = 1; let (p, _q) = (a, { self.sum.write(5); self.sum.read() }); p" [2] [] =
    some ([[[0], [3], [5]], [[0], [3]]], .returned [1]) := by decide +kernel

/-- A dispatcher has no meaning if the module of its interface has an impl for it. This one would change the key of a map. -/
private def keyed (before : String) : Option Bool :=
  told before "use super::IODispatcher;" "let _d = IODispatcher { contract_address: a }; 1"
example : keyed "" = some true := by decide +kernel
example : keyed "impl H<S> of core::hash::Hash<IODispatcher, S> { fn update_state(state: S, value: IODispatcher) -> S { state } }" =
    some false := by decide +kernel

/-- Whether the reader knows what `go` does, with another text of the component. -/
private def knows (params more : String) : Option Bool :=
  match readContract short none [(["crate"], text (whole "" bare)), (["parts"], text "pub mod inner;"),
      (["parts", "inner"], text (partOf params more))] with
  | .ok c => (c.entries.find? (·.name = "go")).map (·.act.toOption.isSome)
  | .error _ => none

/-- Cairo looks for the impl of a hook at each call. So each caller has the parameter, the trait has the state as its only
argument, and the project has one impl of it. -/
example : knows hooked "" = some true := by decide +kernel
example : knows "T, +HasComponent<T>" "" = some false := by decide +kernel
example : knows "T, +HasComponent<T>, impl H: Hook<T, u8>" "" = some false := by decide +kernel
example : knows hooked "impl Two<T> of Hook<T> { const LIMIT: u128 = 8; }" = some false := by decide +kernel

/-! ## Types that come from another branch or from text behind

A number without a suffix gets its type from anywhere in the function. In each of these, `x - 5` is a subtraction of `u128`. -/

/-- The branches of a choice have one type, whichever runs: here, through another variable, in a tuple, and in an operand. -/
example : ran "let x = if by == 1 { self.sum.read() } else { 3 }; let _y = x - 5; by" [2] [] =
    some ([], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let x = if by == 1 { 4 } else { 3 }; let _z = if by == 1 { x } else { self.sum.read() }; let _y = x - 5; by" [2] [] =
    some ([[[0], [3]]], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let (x, _z) = if by == 1 { (self.sum.read(), 1) } else { (3, 2) }; let _y = x - 5; by" [2] [] =
    some ([], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let _y = (if by == 1 { self.sum.read() } else { 3 }) - 5; by" [2] [] =
    some ([], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let x: felt252 = if by == 1 { self.sum.read().into() } else { 3 }; let _y = x - 5; by" [2] [] =
    some ([], .returned [2]) := by decide +kernel

/-- Text that no run reaches gives types too. -/
example : ran "let x = 3; let _y = x - 5; { return by; }; self.sum.write(x); by" [2] [] =
    some ([], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let x = 3; let _y = x - 5; if by == 1 { return 1; } else { return 2; }; self.sum.write(x); by" [2] [] =
    some ([], .panicked [Elab.why "u128_sub Overflow"]) := by decide +kernel
example : ran "let x = 3; let _y = x - 5; { return by; }; by" [2] [] = some ([], .returned [2]) := by decide +kernel

/-- A field that returns, in front of another one, has no meaning here. The last field can return. -/
example : ran "self.emit(Moved { by: { return 1; }, who: Zero::zero() }); by" [2] [] = none := by decide +kernel
example : ran "self.emit(Moved { by, who: { if by == 2 { return 1; } Zero::zero() } }); by" [2] [] = some ([], .returned [1]) := by decide +kernel

/-! ## Steps between modules -/

/-- Whether the reader knows what `f` does in a contract of the file `u::a::c`, which uses a constant of `u::a::b`. The root of the
package has this text. -/
private def under (root : String) : Option Bool :=
  match readContract short none [(["u", "a", "c"], text "use super::b; #[starknet::contract] mod k { use super::b; const Y: u128 = b::X;
      #[storage] struct Storage { } #[external(v0)] fn f(self: @ContractState) -> u128 { Y } }"), (["u"], text root)] with
  | .ok c => (c.entries.find? (·.name = "f")).map (·.act.toOption.isSome)
  | .error _ => none

/-- Every module on the way is declared once and without an attribute, also if a path reaches it through `super`. -/
example : under "mod a { pub mod c; pub mod b { pub const X: u128 = 1; } }" = some true := by decide +kernel
example : under "#[cfg(test)] mod a { pub mod c; pub mod b { pub const X: u128 = 1; } } mod a { pub mod c; pub mod b { pub const X: u128 = 2; } }" =
    none := by decide +kernel
example : under "#[cfg(test)] mod a { pub mod c; pub mod b { pub const X: u128 = 1; } }" = none := by decide +kernel
example : under "mod a { pub mod c; #[cfg(test)] pub mod b { pub const X: u128 = 1; } pub mod b { pub const X: u128 = 2; } }" = none := by
  decide +kernel
example : under "mod a { pub mod c { } pub mod b { pub const X: u128 = 1; } }" = none := by decide +kernel
example : under "mod a { pub use d as c; pub mod d { } pub mod b { pub const X: u128 = 1; } }" = none := by decide +kernel

end HairyCairoSpec.Contract
