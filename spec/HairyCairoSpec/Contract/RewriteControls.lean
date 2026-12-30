import HairyCairoSpec.Contract.Entry
import HairyCairoSpec.Contract.Rewrite

/-!
# Controls for conditions on `Drop` and for traits of constants

Small contracts with their system calls and results, and next to each its neighbours that the reader must refuse. See
docs/spec/24-source-to-sierra.md, section 24.8.3.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

private def text (s : String) : ByteArray := s.toUTF8

/-- A hash for the controls. The checker uses Keccak. -/
private def short (s : String) : Nat := s.length

private def pair : Hash := fun x y => 100 * x + y

/-- A host with cells by address. -/
private def cells : Host (List (Felt × Felt)) := fun w op args => match op.name, args with
  | "StorageRead", [_, [a]] => (.done [[(w.lookup a).getD 0]], w)
  | "StorageWrite", [_, [a], [x]] => (.done [], (a, x) :: w)
  | _, _ => (.failed [], w)

/-- A component whose impl `Get` has these parameters behind `T`. The function `f` has this body, and `more` are further declarations. -/
private def part (params body more : String) : String :=
  "#[starknet::component] pub mod part { use starknet::storage::StoragePointerReadAccess;
   #[storage] pub struct Storage { sum: u128 } #[event] #[derive(Drop, starknet::Event)] pub enum Event { }
   #[embeddable_as(GetImpl)] impl Get<T, +HasComponent<T>" ++ params ++ "> of super::I<ComponentState<T>> {
     fn f(self: @ComponentState<T>) -> u128 { " ++ body ++ " } } " ++ more ++ " } #[starknet::interface] pub trait I<T> { fn f(self: @T) -> u128; }"

/-- What `f` does in a contract with this component, and `more` in the contract. The storage has 5 for `sum`. -/
private def ran (component more : String) (extra : String := "") : Option (List (List (List Felt)) × Final) :=
  match readSource short none [(["crate"], text ("mod p { " ++ component ++ " } " ++ extra ++ " #[starknet::contract] pub mod c { use super::p::part;
      component!(path: part, storage: p, event: PartEvent); #[abi(embed_v0)] impl G = part::GetImpl<ContractState>;
      #[storage] struct Storage { #[substorage(v0)] p: part::Storage }
      #[event] #[derive(Drop, starknet::Event)] enum Event { PartEvent: part::Event } " ++ more ++ " }"))] with
  | .ok c => (c.entries.find? (·.name = "f")).bind fun e => match e.act with
      | .ok a => (a.run pair c.program 60 cells [] [] [(3, 5)]).map fun (t, r, _) => (t.map (·.request.args), r)
      | .error _ => none
  | .error _ => none

/-! ## Conditions on `Drop` -/

private def dropping (more : String) (extra : String := "") (params : String := ", +Drop<T>") (inside : String := "") :
    Option (List (List (List Felt)) × Final) := ran (part params "self.sum.read()" inside) more extra

private def five : Option (List (List (List Felt)) × Final) := some ([[[0], [3]]], .returned [5])

/-- The state can always be dropped. An impl of another trait changes nothing. -/
example : dropping "" = five := by decide +kernel
example : dropping "" "mod q { pub trait Q<T> { } pub impl R<T> of Q<T> { } } mod r { struct A { } impl B of core::traits::Copy<A> { } }" = five := by
  decide +kernel

/-- Another impl of `Drop`: in the contract, in the component, in another module, under another name of the trait, and by an alias. -/
example : dropping "impl D of Drop<ContractState> { }" = none := by decide +kernel
example : dropping "" "" ", +Drop<T>" "impl D<S> of Drop<S> { }" = none := by decide +kernel
example : dropping "" "mod q { impl D of Drop<crate::c::ContractState> { } }" = none := by decide +kernel
example : dropping "" "mod q { use core::traits::Drop as E; impl D of E<crate::c::ContractState> { } }" = none := by decide +kernel
example : dropping "" "mod q { impl D of core::traits::Drop<crate::c::ContractState> { } }" = none := by decide +kernel
example : dropping "" "mod q { pub use core::traits::Drop as E; } mod r { impl D of super::q::E<crate::c::ContractState> { } }" = none := by
  decide +kernel
example : dropping "" "mod q { pub use core::traits::Drop as E; } mod s { pub use super::q::*; } mod r { impl D of super::s::E<crate::c::ContractState> { } }" =
    none := by decide +kernel
example : dropping "" "mod q { impl D = core::Some::Impl<crate::c::ContractState>; }" = none := by decide +kernel

/-- An impl that runs code when a value goes out of scope, and one that the parser cannot read. -/
example : dropping "" "mod q { impl D of Destruct<crate::c::ContractState> { fn destruct(self: crate::c::ContractState) nopanic { } } }" = none := by
  decide +kernel
example : dropping "" "mod q { impl D<const N: u8> of Drop<crate::c::ContractState> { } }" = none := by decide +kernel

/-- A text that the parser cannot read, and that names none of these traits, is no such impl. -/
example : dropping "" "mod q { pub trait Q<T> { } pub(crate) impl R<T> of Q<T> { } }" = five := by decide +kernel

/-- `Drop` with another meaning in the component. -/
example : dropping "" "" ", +Drop<T>" "pub trait Drop<S> { }" = none := by decide +kernel
example : dropping "" "mod q { pub trait E<S> { } }" ", +Drop<T>" "use crate::q::E as Drop;" = none := by decide +kernel

/-- Other conditions: a negative one, one with a name, one on another type, one on another trait, and one on a snapshot. -/
example : dropping "" "" ", -Drop<T>" = none := by decide +kernel
example : dropping "" "" ", impl D: Drop<T>" = none := by decide +kernel
example : dropping "" "" ", +Drop<u8>" = none := by decide +kernel
example : dropping "" "" ", S, +Drop<S>" = none := by decide +kernel
example : dropping "" "" ", +Copy<T>" = none := by decide +kernel
example : dropping "" "" ", +Destruct<T>" = none := by decide +kernel
example : dropping "" "" ", +Drop<@T>" = none := by decide +kernel

/-! ## Traits of constants -/

private def trait_ : String := "pub trait Config { const UNIT: u128; }"

private def config (more : String) (extra : String := "") (params : String := ", impl X: Config") (inside : String := trait_) :
    Option (List (List (List Felt)) × Final) := ran (part params "X::UNIT" inside) more extra

private def mine (n : String) : String := "impl Mine of part::Config { const UNIT: u128 = " ++ n ++ "; }"

private def back (x : Felt) : Option (List (List (List Felt)) × Final) := some ([], .returned [x])

/-- The constant is the one of the only impl, which stands in the contract, or in another module from which the contract imports it. -/
example : config (mine "7") = back 7 := by decide +kernel
example : config (mine "8") = back 8 := by decide +kernel
example : config "use super::q::Theirs;" "mod q { use super::p::part; pub impl Theirs of part::Config { const UNIT: u128 = part::NINE; } }"
    ", impl X: Config" (trait_ ++ " pub const NINE: u128 = 9;") = back 9 := by decide +kernel
/-- No impl, or two: in the contract, in the component, and in a module that nothing imports. -/
example : config "" = none := by decide +kernel
example : config (mine "7" ++ " impl Two of part::Config { const UNIT: u128 = 8; }") = none := by decide +kernel
example : config (mine "7") "" ", impl X: Config" (trait_ ++ " impl Two of Config { const UNIT: u128 = 8; }") = none := by decide +kernel
example : config (mine "7") "mod q { impl Two of super::p::part::Config { #[cfg(test)] const UNIT: u128 = 8; const UNIT: u128 = 9; } }" = none := by
  decide +kernel
example : config (mine "7") "mod q { impl Two<S> of super::p::part::Config { const UNIT: u128 = 8; } }" = none := by decide +kernel

/-- With these modules the constant is not read, and a function that does not use it still is. -/
private def undecided (extra : String) : Bool :=
  config (mine "7") extra = none && ran (part ", impl X: Config" "self.sum.read()" trait_) (mine "7") extra = five

private def behind : String := "mod r { pub use super::p::part::Config as Foo; } "

/-- An impl whose trait the reader does not find: behind an import of everything, behind a module that the parser cannot read, and in a text that it cannot
read. The compiler does not look there, but the reader refuses. -/
example : undecided (behind ++ "mod w { mod q { use super::super::r::*; pub impl Two of Foo { const UNIT: u128 = 8; } } }") := by decide +kernel
example : undecided (behind ++ "mod w { pub mod s { pub use super::super::r::*; } } mod q { impl Two of super::w::s::Foo { const UNIT: u128 = 8; } }") := by
  decide +kernel
example : undecided (behind ++ "mod q { use super::r::Foo; pub(crate) impl Two of Foo { const UNIT: u128 = 8; } }") := by decide +kernel
/-- A scoped impl of a distinct, resolved trait is harmless. With an unresolved target or an extra attribute it still blocks the rewrite. -/
private def scopedImpl (attr : String) (target : String) : String :=
  "mod q { pub trait Other<T> { fn value(self: @T) -> u128; } " ++ attr ++ " pub(crate) impl Two<T> of " ++ target ++
  "<T> { fn value(self: @T) -> u128 { 8 } } }"
example : config (mine "7") (scopedImpl "" "Other") = back 7 := by decide +kernel
example : undecided (scopedImpl "" "Unknown") := by decide +kernel
example : undecided (scopedImpl "#[cfg(test)]" "Other") := by decide +kernel
/-- A destructor alias blocks erasure of the Drop bound. It cannot provide
the unrelated component constant. Require its exact binding and body. -/
private def destructor (imports : String) (body : String := "") : String :=
  "mod q { " ++ imports ++ " impl D<U> of Another<U> { fn destruct(self: U) nopanic { " ++ body ++ " } } }"

private def importedDestructor := "use core::traits::Destruct as Another;"

example : config (mine "7") (destructor importedDestructor) = back 7 := by decide +kernel
example : dropping "" (destructor importedDestructor) = none := by decide +kernel
example : undecided (destructor "") := by decide +kernel
example : undecided (destructor "use super::p::part::Config as Another;") := by decide +kernel
example : undecided (destructor (importedDestructor ++ "struct Another {}")) := by decide +kernel
example : undecided (destructor ("mod core {} " ++ importedDestructor)) := by decide +kernel
example : undecided (destructor ("#[cfg(test)] " ++ importedDestructor)) := by decide +kernel
example : undecided (destructor importedDestructor "let _x = self;") := by decide +kernel

/-- An alias that leads to the impl, one that leads to nothing that is known, and a second impl. -/
example : undecided "mod q { impl Other = crate::c::Mine; }" := by decide +kernel
example : undecided "mod w { pub mod s { pub use core::traits::*; } } mod q { impl Other = super::w::s::More; }" := by decide +kernel
example : undecided "mod q { impl Two of super::p::part::Config { const UNIT: u128 = 8; } }" := by decide +kernel
/-- Impls of traits of the corelib, and an unreadable module without an impl, change nothing. -/
example : config (mine "7") "mod q { use core::traits::Into as Foo; struct A { } impl B of Copy<A> { } impl C of core::traits::Drop<A> { } impl D of Foo<A, u8> { } }" =
    back 7 := by decide +kernel
example : config (mine "7") "mod w { mod q { use core::traits::*; const FOUR: u8 = 4; } }" = back 7 := by decide +kernel

/-- One impl that the contract does not have in scope, or that can be absent. -/
example : config "" "mod q { pub impl Theirs of super::p::part::Config { const UNIT: u128 = 9; } }" = none := by decide +kernel
example : config ("#[cfg(test)] " ++ mine "7") = none := by decide +kernel
example : config (mine "7") "mod q { #[cfg(test)] impl Two of super::p::part::Config { const UNIT: u128 = 8; } }" = none := by decide +kernel

/-- A shadowed name: another trait `Config` in the module of the contract. Its impl is none for the component. -/
example : config "use super::q::Config; impl Mine of Config { const UNIT: u128 = 7; }" "mod q { pub trait Config { const UNIT: u128; } }" = none := by
  decide +kernel
/-- The trait stands in another module than the component, asks for something else, or has functions or a parameter of its own. -/
example : config "impl Mine of super::q::Config { const UNIT: u128 = 7; }" "mod q { pub trait Config { const UNIT: u128; } }" ", impl X: Config"
    "use crate::q::Config;" = none := by decide +kernel
example : config (mine "7") "" ", impl X: Config<u8>" = none := by decide +kernel
example : config (mine "7") "" ", -Config" = none := by decide +kernel
example : config "impl Mine of part::Config { const UNIT: u128 = 7; fn g() { } }" "" ", impl X: Config" "pub trait Config { const UNIT: u128; fn g(); }" =
    none := by decide +kernel
example : config "impl Mine of part::Config<u8> { const UNIT: u128 = 7; }" "" ", impl X: Config<u8>" "pub trait Config<S> { const UNIT: u128; }" =
    none := by decide +kernel

/-- A function that calls another one has to ask for the impl too. -/
private def through (params : String) : Option (List (List (List Felt)) × Final) :=
  ran (part params "Deep::g(self)" (trait_ ++ " #[generate_trait] impl Deep<T, +HasComponent<T>, impl X: Config> of DeepTrait<T> {
    fn g(self: @ComponentState<T>) -> u128 { X::UNIT } }")) (mine "7")
example : through ", +Config" = back 7 := by decide +kernel
example : through "" = none := by decide +kernel

end HairyCairoSpec.Contract
