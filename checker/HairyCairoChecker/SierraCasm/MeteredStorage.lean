import HairyCairoChecker.SierraCasm.MeteredRead

/-! # Exact System read for the paid counter getter

The field pointer can name more than one natural address. Check request
existence separately from the rule on all matching requests. No global
periodicity of memory or uniqueness of raw addresses is assumed. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- List all possible lifts of a System pointer. A displacement is at
most 15 bits, so it cannot cross the modulus twice. When it crosses once,
the smallest displacement for a given pointer is its residue plus one. -/
def lifts (call : SystemCall) (ptr : Felt) : List Nat :=
  let n := call.request + 2 + max call.outputs.sum 2
  if 2^15 < n then []
  else if ptr.val + 1 + n ≤ 2^15 then [ptr.val,ptr.val+PRIME] else [ptr.val]

/-- Both soundness and completeness of the address enumeration, including
the static buffer limit on a reply wider than two cells. -/
theorem mem_lifts {call : SystemCall} {ptr : Felt} {a : Nat} :
    a ∈ lifts call ptr ↔ call.Address ptr a := by
  have large := PRIME_eq
  have small := ptr.isLt
  let n := call.request + 2 + max call.outputs.sum 2
  constructor
  · intro hit
    have cases' : n ≤ 2^15 ∧ (a = ptr.val ∨ a = ptr.val+PRIME ∧ ptr.val+1+n ≤ 2^15) := by
      unfold lifts at hit
      dsimp only at hit
      split at hit
      · contradiction
      · split at hit <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hit <;>
          unfold n <;> grind
    rcases cases' with ⟨bound,rfl|⟨rfl,offset⟩⟩
    · refine ⟨ptr,0,?_,rfl,by unfold n at bound; omega⟩
      apply Fin.ext
      rw [Felt.val_add, show (Felt.ofInt (0 : Nat)).val = 0 by decide, Nat.add_zero, Nat.mod_eq_of_lt small]
    · let b : Felt := ⟨PRIME-1,by omega⟩
      refine ⟨b,ptr.val+1,?_,?_,by unfold n at offset; omega⟩
      · apply Fin.ext
        rw [Felt.ofInt_natCast,Felt.val_add,Felt.val_ofNat',Nat.mod_eq_of_lt
          (show ptr.val + 1 < PRIME by omega)]
        change ptr.val = (PRIME-1+(ptr.val+1)) % PRIME
        rw [show PRIME-1+(ptr.val+1) = ptr.val + PRIME by omega,Nat.add_mod_right,Nat.mod_eq_of_lt small]
      · change ptr.val+PRIME = PRIME-1+(ptr.val+1)
        omega
  · rintro ⟨base,k,eq,rfl,room⟩
    have bound := base.isLt
    have residue : ptr.val = (base.val + k) % PRIME := by
      rw [eq,Felt.ofInt_natCast,Felt.val_add,Felt.val_ofNat',Nat.mod_eq_of_lt (show k < PRIME by omega)]
    unfold lifts
    dsimp only
    split
    · omega
    by_cases fits : base.val + k < PRIME
    · rw [Nat.mod_eq_of_lt fits] at residue
      split <;> exact List.mem_cons.mpr (.inl residue.symm)
    · rw [Nat.mod_eq_sub_mod (by omega : PRIME ≤ base.val+k),
        Nat.mod_eq_of_lt (show base.val+k-PRIME < PRIME by omega)] at residue
      split
      · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by omega)))
      · omega

/-- Storage indexed first by contract address, then by slot. The address is
an external execution-context parameter, not transmitted in StorageRead. -/
abbrev Storage := Felt → Felt → Felt

/-- The unique key used in this getter, at storage domain zero. -/
def slot : Felt := Felt.ofInt key

/-- Gas after the external entry charge. -/
def initial (budget : Nat) := Felt.ofNat' (budget-10000)

/-- Gas after the additional 4,480 withdrawal at the top of the wrapper. -/
def incoming (budget : Nat) := Felt.ofNat' (budget-14480)

/-- The specified successful read costs exactly 5,000. -/
def response (budget : Nat) (v : Felt) : SystemCall.Reply :=
  ⟨Felt.ofNat' (budget-19480),0,[[v]]⟩

/-- The exact input cells of the getter. -/
def Input (heap : Heap) (budget a : Nat) :=
  op.InputAt heap a (incoming budget) [[0],[slot]]

/-- The external contract needed at this one invocation. The typed bound
belongs to the actual stored word. An implication on an empty heap does
not suffice. Every matching input must have the specified output. -/
structure Paid (heap : Heap) (sys : Felt) (budget : Nat) (state : Storage) (owner : Felt) : Prop where
  /-- Entry, withdrawal and read are funded. -/
  funded : 19480 ≤ budget
  /-- The external budget fits the selected gas profile. -/
  limit : budget < 2^64
  /-- The successful narrowing arm must apply. -/
  fits : (state owner slot).val < 2^128
  /-- At least one matching request exists. -/
  present : ∃ a, op.Address sys a ∧ Input heap budget a
  /-- The reply is exact on every possible matching address. -/
  reply : ∀ a, op.Address sys a → Input heap budget a →
    op.OutputAt heap a (response budget (state owner slot))

/-- A caller using the general System contract can discharge the reply
condition with its own handler. Request existence is still required. -/
theorem Paid.of_handler {heap : Heap} {sys owner : Felt} {b : Nat} {s : Storage}
    {handler : Felt → List Sierra.Value → SystemCall.Reply}
    (lo : 19480 ≤ b) (hi : b < 2^64) (fits : (s owner slot).val < 2^128)
    (present : ∃ a, op.Address sys a ∧ Input heap b a)
    (contract : op.Contract heap sys handler)
    (effect : handler (incoming b) [[0],[slot]] = response b (s owner slot)) :
    Paid heap sys b s owner := by
  refine ⟨lo,hi,fits,present,?_⟩
  intro a lift req
  rw [← effect]
  exact contract a _ _ lift req

private instance (H : Heap) (b a : Nat) : Decidable (Input H b a) := by
  change Decidable ([1,1] = [1,1] ∧ H a = some (Felt.ofInt op.selector) ∧ H (a+1) = some (incoming b) ∧
    H (a+2) = some 0 ∧ H (a+3) = some slot ∧ True)
  infer_instance

private instance (H : Heap) (a b : Nat) (v : Felt) : Decidable (op.OutputAt H a (response b v)) := by
  change Decidable (H (a+4) = some (Felt.ofNat' (b-19480)) ∧ H (a+5) = some 0 ∧
    [1] = [1] ∧ (H (a+6) = some v ∧ True) ∧ True)
  infer_instance

private theorem finite {H : Heap} {sys : Felt} {b : Nat} {s : Storage} {owner : Felt} :
    Paid H sys b s owner ↔
      19480 ≤ b ∧ b < 2^64 ∧ (s owner slot).val < 2^128 ∧
      (∃ a ∈ lifts op sys, Input H b a) ∧
      ∀ a ∈ lifts op sys, Input H b a → op.OutputAt H a (response b (s owner slot)) := by
  simp only [mem_lifts]
  exact ⟨fun h => ⟨h.funded,h.limit,h.fits,h.present,h.reply⟩,
    fun ⟨lo,hi,fit,req,resp⟩ => ⟨lo,hi,fit,req,resp⟩⟩

/-- Decide all the hypotheses on a concrete storage view and System segment. -/
instance paidDecidable (H : Heap) (sys : Felt) (b : Nat) (s : Storage) (owner : Felt) :
    Decidable (Paid H sys b s owner) := decidable_of_iff' _ finite

/-- A concrete successful read at System pointer 1, with no record at the
other lift. Nothing about allocation or CASM placement is built into it. -/
def sample (b : Nat) (v : Felt) : Heap
  | 1 => some (Felt.ofInt op.selector)
  | 2 => some (incoming b)
  | 3 => some 0
  | 4 => some slot
  | 5 => some (Felt.ofNat' (b-19480))
  | 6 => some 0
  | 7 => some v
  | _ => none

/-- The record contract is inhabited for every funded budget and every
admissible initial storage value, even with two possible address lifts. -/
theorem sample_paid {s : Storage} {owner : Felt} {b : Nat}
    (lo : 19480 ≤ b) (hi : b < 2^64) (fits : (s owner slot).val < 2^128) :
    Paid (sample b (s owner slot)) 1 b s owner := by
  refine ⟨lo,hi,fits,⟨1,mem_lifts.mp (by decide),rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
  intro a valid req
  have choices : a ∈ [1,1+PRIME] := mem_lifts.mpr valid
  rcases List.mem_cons.mp choices with rfl|alt
  · exact ⟨rfl,rfl,rfl,⟨⟨rfl,trivial⟩,trivial⟩⟩
  have eq := List.mem_singleton.mp alt
  subst a
  have bad : (none : Option Felt) = some (Felt.ofInt op.selector) := req.2.1
  contradiction

end HairyCairoChecker.V1.MeteredRead
