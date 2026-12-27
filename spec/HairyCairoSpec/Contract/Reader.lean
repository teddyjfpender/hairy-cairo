import HairyCairoSpec.Contract.Elaborate
import HairyCairoSpec.Contract.Parser

/-!
# Contracts from source bytes

`readContract` turns the bytes of a file into the entry points of one contract, or refuses it with a reason.
The tree of the parser is written back and compared with the tokens of the file, as in `Cairo/Reader.lean`,
so the parser is not trusted. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

/-- **Reads a contract.** `hash` is the Starknet Keccak hash of a name, and `which` names the module. -/
def readContract (hash : String → Nat) (which : Option String) (src : ByteArray) : Except Refusal Elab.Contract :=
  match decode src with
  | .error e => .error e
  | .ok cs => match tokenize cs with
    | .error e => .error e
    | .ok ts =>
      let ts := ts.map mark
      match Parser.parse ts with
      | .error e => .error e
      | .ok f =>
        if f.toks = some ts then Elab.contract hash f which (4 * ts.length + 8)
        else .error (.mismatch "the tree differs from the text")

/-- **An accepted contract is that of a tree whose text is the file.** The parser does not occur here. -/
theorem readContract_sound {hash : String → Nat} {which : Option String} {src : ByteArray} {c : Elab.Contract}
    (h : readContract hash which src = .ok c) : ∃ cs ts f, decode src = .ok cs ∧ tokenize cs = .ok ts ∧
      f.toks = some (ts.map mark) ∧ Elab.contract hash f which (4 * (ts.map mark).length + 8) = .ok c := by
  unfold readContract at h
  split at h
  · cases h
  · next cs d =>
    split at h
    · cases h
    · next ts t =>
      simp only at h
      split at h
      · cases h
      · next f _ =>
        split at h
        · next same => exact ⟨cs, ts, f, d, t, same, h⟩
        · cases h

/-- No text has the spelling that stands for `self`. So marking keeps texts apart. -/
theorem mark_injective {a b : Token} (ha : a ≠ .word me) (hb : b ≠ .word me) (h : mark a = mark b) : a = b := by
  unfold mark at h
  split at h <;> split at h
  · rfl
  · exact absurd h.symm hb
  · exact absurd h ha
  · exact h

/-! ## Controls -/

private def text (s : String) : ByteArray := s.toUTF8

/-- A hash for the controls. The checker uses Keccak. -/
private def short (s : String) : Nat := s.length

private def head : String :=
  "#[starknet::contract] mod c { use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
   #[storage] struct Storage { sum: u128, other: felt252 } "

private def file (body : String) : ByteArray :=
  text (head ++ "#[external(v0)] fn grow(ref self: ContractState, by: u128) -> u128 { " ++ body ++ " } }")

/-- A host with cells by address. -/
private def cells : Host (List (Felt × Felt)) := fun w op args => match op.name, args with
  | "StorageRead", [_, [a]] => (.done [[(w.lookup a).getD 0]], w)
  | "StorageWrite", [_, [a], [x]] => (.done [], (a, x) :: w)
  | _, _ => (.failed [], w)

private def ran (body : String) (data : List Felt) (w : List (Felt × Felt)) :
    Option (List (List (List Felt)) × Final) :=
  match readContract short none (file body) with
  | .ok c => match c.entries with
    | [e] => match e.act with
      | .ok a => (a.run c.program 60 cells [] data w).map fun (t, r, _) => (t.map (·.request.args), r)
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

/-- What the reader does not know is refused: another method of `self`, a system call inside a loop, and a
value of another type for a storage variable. -/
example : ran "self.clear(); by" [1] [] = none := by decide +kernel
example : ran "loop { self.sum.write(by); break; } by" [1] [] = none := by decide +kernel
example : ran "self.other.write(by); by" [1] [] = none := by decide +kernel

/-- The entry points of the contract with one more declaration, or `none` if the reader refuses it. -/
private def listed (more : String) : Option (List String) :=
  match readContract short none (text (head ++ more ++ " }")) with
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

end HairyCairoSpec.Contract
