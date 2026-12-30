import HairyCairoSpec.Contract.ByteCodec
import HairyCairoSpec.Calls.Behaviour

/-!
# Calldata of the ERC20Upgradeable constructor

The preset in `conformance/contract-source/openzeppelin/packages/presets/src/erc20.cairo`
takes two byte arrays, a u256, and two contract addresses. This file gives their
wire format and the first failing parameter. Zero is a legal serialized address.
The later checks of the owner and recipient belong to the function body.
-/

namespace HairyCairoSpec.Contract.Metadata

open HairyCairoSpec.Contract.Bytes (Words decode decode_sound decode_encode)
open HairyCairoSpec.Calls.Behaviour (badParam tooLong)

/-- The arguments of the preset's constructor, in source order. -/
structure Args where
  /-- Token name. -/
  name : Words
  /-- Ticker symbol. -/
  symbol : Words
  /-- Least significant 128 bits of fixed supply. -/
  lo : Felt
  /-- Most significant 128 bits of fixed supply. -/
  hi : Felt
  /-- Recipient of the supply. -/
  recipient : Felt
  /-- Initial owner. -/
  owner : Felt
  deriving Repr, DecidableEq

/-- A valid ABI value. Business rules are separate. -/
def Args.Valid (p : Args) : Prop :=
  p.name.Valid ∧ p.symbol.Valid ∧ p.lo.val < 2 ^ 128 ∧ p.hi.val < 2 ^ 128 ∧
    p.recipient.val < 2 ^ 251 ∧ p.owner.val < 2 ^ 251

/-- The wire representation of a call. -/
def Args.encode (p : Args) : List Felt :=
  p.name.encode ++ (p.symbol.encode ++ [p.lo, p.hi, p.recipient, p.owner])

/-- The amount interpreted as an unsigned integer. -/
def Args.amount (p : Args) : Nat := p.lo.val + 2 ^ 128 * p.hi.val

/-- Both limbs are preserved and no carry can escape a valid u256. -/
theorem amount_parts {p : Args} (valid : p.Valid) :
    Calls.low p.amount = p.lo.val ∧ Calls.high p.amount = p.hi.val ∧ p.amount < 2 ^ 256 := by
  obtain ⟨_, _, lo, hi, _, _⟩ := valid
  unfold Calls.low Calls.high Args.amount
  omega

/-- The result of the generated wrapper up to the first instruction of the body. -/
inductive Parsed where
  /-- Deserialization stopped at this parameter or found an extra word. -/
  | rejected (word : Nat)
  /-- Exactly one call with all parameters decoded. -/
  | accepted (args : Args)
  deriving Repr, DecidableEq

/-- Check the fixed-width suffix in order. Both supply limbs belong to parameter three. -/
def suffix (name symbol : Words) : List Felt → Parsed
  | lo :: hi :: rest =>
    if lo.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 then
      match rest with
      | recipient :: more =>
        if recipient.val < 2 ^ 251 then
          match more with
          | owner :: last =>
            if owner.val < 2 ^ 251 then
              if last = [] then .accepted ⟨name, symbol, lo, hi, recipient, owner⟩
              else .rejected tooLong
            else .rejected (badParam 5)
          | [] => .rejected (badParam 5)
        else .rejected (badParam 4)
      | [] => .rejected (badParam 4)
    else .rejected (badParam 3)
  | _ => .rejected (badParam 3)

/-- Parse both variable prefixes before reading any supply or address word. -/
def parse (input : List Felt) : Parsed :=
  match decode input with
  | none => .rejected (badParam 1)
  | some (name, rest) =>
    match decode rest with
    | none => .rejected (badParam 2)
    | some (symbol, last) => suffix name symbol last

private theorem suffix_sound {name symbol : Words} (x : name.Valid) (y : symbol.Valid)
    {tail : List Felt} {p : Args} (h : suffix name symbol tail = .accepted p) :
    p.Valid ∧ name.encode ++ (symbol.encode ++ tail) = p.encode := by
  unfold suffix at h
  split at h
  · split at h
    · next amount =>
      split at h
      · split at h
        · next recipient =>
          split at h
          · split at h
            · next owner =>
              split at h
              · next exactLength =>
                cases h
                subst exactLength
                exact ⟨⟨x, y, amount.1, amount.2, recipient, owner⟩, rfl⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Acceptance implies the call contains precisely these arguments, including every
word in both byte arrays, with no unused cell. -/
theorem parse_sound {input : List Felt} {p : Args} (h : parse input = .accepted p) :
    p.Valid ∧ input = p.encode := by
  unfold parse at h
  split at h
  · cases h
  · next name rest first =>
    split at h
    · cases h
    · next symbol last second =>
      obtain ⟨x, a⟩ := decode_sound first
      obtain ⟨y, b⟩ := decode_sound second
      rw [a, b]
      exact suffix_sound x y h

/-- The wrapper accepts every well-formed wire value. -/
theorem parse_encode {p : Args} (h : p.Valid) : parse p.encode = .accepted p := by
  obtain ⟨x, y, lo, hi, recipient, owner⟩ := h
  simp [parse, Args.encode, decode_encode x, decode_encode y, suffix, lo, hi, recipient, owner]

/-- No split between name, symbol, amount or either address is left open by the parser. -/
theorem parse_iff {input : List Felt} {p : Args} :
    parse input = .accepted p ↔ p.Valid ∧ input = p.encode :=
  ⟨parse_sound, fun ⟨h, e⟩ => e.symm ▸ parse_encode h⟩

/-- Truncation distinguishes the two variable prefixes, both halves of the amount
and each address. A trailing word is an error in its own right. -/
example : parse [0, 0] = .rejected (badParam 1) ∧
    parse [0, 0, 0, 0, 0] = .rejected (badParam 2) ∧
    parse [0, 0, 0, 0, 0, 0, 7] = .rejected (badParam 3) ∧
    parse [0, 0, 0, 0, 0, 0, 7, 8] = .rejected (badParam 4) ∧
    parse [0, 0, 0, 0, 0, 0, 7, 8, 9] = .rejected (badParam 5) ∧
    parse [0, 0, 0, 0, 0, 0, 7, 8, 9, 0, 1] = .rejected tooLong ∧
    parse [0, 0, 0, 0, 0, 0, 7, 8, 0, 0] = .accepted ⟨⟨[], 0, 0⟩, ⟨[], 0, 0⟩, 7, 8, 0, 0⟩ := by
  decide +kernel

end HairyCairoSpec.Contract.Metadata
