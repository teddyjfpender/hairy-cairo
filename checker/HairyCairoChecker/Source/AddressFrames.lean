import HairyCairoChecker.Source.AddressPlan
import HairyCairoChecker.Source.RangeRun
import HairyCairoChecker.Math.Address

/-!
# The images of `sn_addresses`

The frames of the address conversions, and a range witness for each input. A value can have more than one split
that the code accepts. `correct` proves the bounds of the split that is constructed here. `AddressLaw` speaks about
every returning run and every permitted split.
-/

namespace HairyCairoChecker.Source.AddressFrames

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address V1
open RangeRun (push)

/-- An unreduced address or any source field representative at entry. -/
def field (x : Raw) : Felt := ⟨x.val,x.isLt⟩

theorem ofNat_field (x : Raw) : Felt.ofNat' x.val = field x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- The original high and low cells. -/
structure Parts where
  /-- The capped high coefficient. -/
  hi : Felt
  /-- The residue, allowing the entire final partial block. -/
  lo : Felt

/-- High-part scalar in the CPU constraint. -/
def factor (bound : Nat) := Felt.ofInt (bound / top : Nat)

/-- Bias for the third column in the CPU constraint. -/
def shift (bound : Nat) := Felt.ofInt (2^128 - (bound % top : Nat) : Int)

/-- A deterministic legal choice for constructing an image. -/
def parts (bound v : Nat) : Parts :=
  let q := bound / top
  if top*q ≤ v then ⟨Felt.ofNat' top,Felt.ofNat' (v-top*q)⟩
  else ⟨Felt.ofNat' (v/q),Felt.ofNat' (v%q)⟩

/-- Mathematical constraint behind a valid concrete witness. -/
def Valid (bound : Nat) (v : Felt) (a : Parts) : Prop :=
  a.hi.val < 2^128 ∧ a.lo.val < 2^128 ∧ (a.lo+shift bound).val < 2^128 ∧
    a.hi * factor bound + a.lo = v

theorem correct {bound : Nat} {v : Felt} (inside : v.val < bound) (small : bound < PRIME)
    (room : 0 < bound / top ∧ bound / top ≤ bound % top) :
    Valid bound v (parts bound v.val) := by
  obtain ⟨a,b,ha,hb,eq,witness⟩ : ∃ a b, a ≤ top ∧ b < bound % top ∧
      v.val = a * (bound / top) + b ∧ parts bound v.val = ⟨Felt.ofNat' a,Felt.ofNat' b⟩ := by
    by_cases full : top * (bound / top) ≤ v.val
    · have := Nat.div_add_mod bound top
      exact ⟨top,v.val - top * (bound / top),Nat.le_refl _,by omega,by omega,by simp [parts,full]⟩
    · refine ⟨v.val / (bound / top),v.val % (bound / top),
        Nat.le_of_lt ((Nat.div_lt_iff_lt_mul room.1).mpr (Nat.lt_of_not_ge full)),
        Nat.lt_of_lt_of_le (Nat.mod_lt _ room.1) room.2,?_,by simp [parts,full]⟩
      rw [Nat.mul_comm,Nat.div_add_mod]
  rw [witness]
  have prime := two_pow_251_lt_PRIME
  have max : top < 2^128 := by decide
  have rem : bound % top < 2^128 := Nat.lt_trans (Nat.mod_lt bound (by decide : 0 < top)) max
  have high : (Felt.ofNat' a).val = a := Nat.mod_eq_of_lt (by omega)
  have low : (Felt.ofNat' b).val = b := Nat.mod_eq_of_lt (by omega)
  change (Felt.ofNat' a).val < 2^128 ∧ (Felt.ofNat' b).val < 2^128 ∧
    (Felt.ofNat' b + shift bound).val < 2^128 ∧ Felt.ofNat' a * factor bound + Felt.ofNat' b = v
  refine ⟨by omega,by omega,?_,?_⟩
  · have h : (shift bound).val = 2^128 - bound % top := by
      unfold shift
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
    rw [Felt.val_add_of_lt (by omega)]
    omega
  · have lt : bound / top < PRIME := Nat.lt_of_le_of_lt (Nat.div_le_self ..) small
    have prod : a * (bound / top) < PRIME := by omega
    apply Fin.ext
    unfold factor
    rw [Felt.val_add,Felt.val_mul,high,low,Felt.ofInt_natCast,Felt.val_ofNat',Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt prod,← eq,Nat.mod_eq_of_lt v.isLt]

/-- The unchecked part of the field on a failed conversion. -/
def residue (x : Raw) := Felt.ofNat' (x.val-limit)

theorem restored {x : Raw} (outside : ¬ x.val < limit) :
    (residue x).val < PRIME-limit ∧ residue x + Felt.ofInt limit = field x := by
  have prime : limit < PRIME := two_pow_251_lt_PRIME
  have original : x.val < PRIME := x.isLt
  have value : (residue x).val = x.val - limit := Nat.mod_eq_of_lt (by omega)
  have offset : (Felt.ofInt limit).val = limit := by
    rw [Felt.ofInt_natCast,Felt.val_ofNat',Nat.mod_eq_of_lt prime]
  refine ⟨by omega,Fin.ext ?_⟩
  rw [Felt.val_add_of_lt (by omega)]
  change _ = x.val
  omega

/-- Exact hardware words for each branch tail, including AP alignment. -/
def pad : Instr := ⟨.addAp (.imm 1),false⟩

/-- Push the pointer advanced by the three range cells in that branch. -/
def advance : Instr := push (.binOp .add ⟨.fp,-4⟩ (.imm 3))

/-- All words of a checked conversion, with separate return instructions. -/
def helper (k : Kind) :=
  MathAddress.compiled.code ++ [pad,advance,push (.deref ⟨.fp,-3⟩),retInstr,
    advance,push (.imm k.fallback),retInstr]

private def add (a b : Int) := push (.binOp .add ⟨.ap,a⟩ (.deref ⟨.ap,b⟩))

private def invoke (x delta : Int) :=
  [push (.deref ⟨.ap,-2⟩),push (.imm x),callInstr delta]

/-- Both literal helpers and every relative call, including ordinal offsets. -/
def words : List Int := wordsOf (helper .address ++ helper .hash ++
  [push (.imm 0xabc),push (.binOp .add ⟨.ap,-1⟩ (.imm 0xdef)),retInstr,
   push (.deref ⟨.fp,-3⟩),push (.imm 0x123),callInstr (-74)] ++
  invoke (-1) (-79) ++ invoke limit (-84) ++ invoke 0x456 (-56) ++ invoke (-5) (-61) ++
  [callInstr (-30),add (-53) (-41),add (-1) (-30),add (-1) (-19),add (-1) (-8),
    push (.deref ⟨.ap,-10⟩),add (-2) (-6),retInstr])

/-- Exact hint text, both relative triplets and no extra locations. -/
def hints : List (Nat × List String) :=
  [0,33].flatMap fun pc => Math.Address.hints.entries.map fun (off,h) => (pc+off,[h])

/-- Original Sierra and machine offsets of the two open helpers. -/
def site : Kind → Nat
  | .address => 0
  | .hash => 11

/-- Original machine offsets of the two open helpers. -/
def entry : Kind → Nat
  | .address => 0
  | .hash => 33

/-- Machine offsets selected by the source entry. -/
def offset : Input → Nat
  | .cast k _ => entry k
  | .consts => 66
  | .caller => 71

/-- The exact number of instructions before executing the outer RET. -/
def steps : Input → Nat
  | .cast _ x => if x.val < limit then 10 else 11
  | .consts => 2
  | .caller => 83

/-- Hardware layout of the terminating instruction of the selected branch. -/
def final (k : Kind) (success : Bool) : Registers :=
  ⟨1 + entry k + (if success then 27 else 32),118,110⟩

/-- Failure skips the earlier successful RET. The liveness proof
checks the exclusion at every executed state of that arm. -/
def body (k : Kind) (success : Bool) : RangeTrace.Body :=
  ⟨words,entry k,(final k success).pc,
    [⟨⟨1+entry k,110,110⟩,⟨.fp,-4⟩,0,3,118⟩],if success then [] else [1+entry k+27]⟩

/-- All six temporaries, including the unused padding of a successful arm. -/
structure Buffer where
  /-- Two split limbs. -/
  pair : Parts
  /-- Product constrained by the VM. -/
  product : Felt
  /-- The shifted residue. -/
  check : Felt
  /-- The untrusted branch selector, explicitly verified. -/
  selector : Felt
  /-- Complementary interval input, unused on success. -/
  extra : Felt

/-- Six temporaries and the two-word return group. -/
def Buffer.stack (a : Buffer) (cursor z : Felt) : List Felt :=
  [a.pair.hi,a.pair.lo,a.product,a.check,a.selector,a.extra,cursor+3,z]

/-- Three range-check cells in the order written by the code. -/
def Buffer.checks (a : Buffer) := [a.pair.hi,a.pair.lo,a.check]

/-- Form the multiplicative and additive temporaries from the split. -/
def pack (bound : Nat) (a : Parts) (selector extra : Felt) : Buffer :=
  ⟨a,a.hi * factor bound,a.lo + shift bound,selector,extra⟩

/-- Canonical hint choices for one honest execution. -/
def buffer (x : Raw) : Buffer :=
  if x.val < limit then pack limit (parts limit x.val) 1 0
  else pack (PRIME-limit) (parts (PRIME-limit) (residue x).val) 0 (residue x)

/-- The checked CPU equations and width bounds on each arm. -/
theorem buffer_valid (x : Raw) :
    ((x.val < limit) ∧ ∃ a, buffer x = pack limit a 1 0 ∧ Valid limit (field x) a) ∨
    (¬ x.val < limit) ∧ ∃ a, buffer x = pack (PRIME-limit) a 0 (residue x) ∧
      Valid (PRIME-limit) (residue x) a ∧ residue x + Felt.ofInt limit = field x := by
  by_cases h : x.val < limit
  · exact .inl ⟨h,parts limit x.val,ite_eq_left h,correct (v := field x) h (by decide) (by decide)⟩
  · have r := restored h
    exact .inr ⟨h,_,ite_eq_right h,correct r.1 (by decide) (by decide),r.2⟩

/-- The input ABI admits every legal cursor. -/
def atCursor (rc : Felt) : Input → List Sierra.Value
  | .cast _ x => [[rc],[field x]]
  | .consts => []
  | .caller => [[rc]]

/-- In each image the range-check segment begins exactly at the final AP. -/
def cursor : Input → Nat
  | .cast _ _ => 118
  | .consts => 110
  | .caller => 179

/-- Initial groups of source parameters, including the implicit cursor. -/
def args (i : Input) := atCursor (Felt.ofNat' (cursor i)) i

/-- The source return group with the exact number of consumed range cells. -/
def returned (i : Input) (rc : Felt) (y : Nat) : List Sierra.Value :=
  match i with
  | .consts => [[Felt.ofNat' y]]
  | _ => [[rc+Felt.ofNat' (3*i.tests.length)],[Felt.ofNat' y]]

/-- Results in ABI order at an arbitrary initial pointer. -/
def resultAt (rc : Felt) (i : Input) := returned i rc i.value

/-- Results for the source proof's explicit image. -/
def result (i : Input) := resultAt (Felt.ofNat' (cursor i)) i

/-- The standalone helper stack unifies both open intervals. -/
def frame (x z : Felt) (b : Buffer) : List Felt :=
  [118,x,118,118] ++ b.stack 118 z ++ b.checks

private def nested (cursor pc : Nat) (k : Kind) (x : Raw) :=
  [Felt.ofNat' cursor,field x,109,Felt.ofNat' pc] ++
    (buffer x).stack (Felt.ofNat' cursor) (Felt.ofNat' (convert k x))

/-- The physical segment of the canonical image. -/
def checks (i : Input) : List Felt := i.tests.flatMap fun (_,x) => (buffer x).checks

/-- Exact stack for the caller. Each call's argument, result, frame link,
return PC and cursor contribute to one contiguous machine image. -/
def caller : List Felt :=
  let first := convert .address (raw 0x123)
  let second := first + convert .address (raw (-1))
  let third := second + convert .address (raw limit)
  let fourth := third + convert .hash (raw 0x456)
  let fifth := fourth + convert .hash (raw (-5))
  [179,179,179] ++ nested 179 77 .address (raw 0x123) ++ nested 182 82 .address (raw (-1)) ++
    nested 185 87 .address (raw limit) ++ nested 188 92 .hash (raw 0x456) ++
    nested 191 97 .hash (raw (-5)) ++ [109,99,0xabc,Felt.ofNat' constants] ++
    [Felt.ofNat' second,Felt.ofNat' third,Felt.ofNat' fourth,Felt.ofNat' fifth,
      194,Felt.ofNat' Input.caller.value] ++ checks .caller

/-- Standalone helpers and the checked closed caller. -/
def stack : Input → List Felt
  | .cast k x => frame (field x) (Felt.ofNat' (convert k x)) (buffer x)
  | .consts => [110,110,0xabc,Felt.ofNat' constants]
  | .caller => caller

/-- One finite image with original code, stack and range segment. -/
def image (c : V1.Casm) (i : Input) :=
  (0 :: (c.bytecode.toList.map Felt.ofInt ++ stack i)).toArray

end HairyCairoChecker.Source.AddressFrames
