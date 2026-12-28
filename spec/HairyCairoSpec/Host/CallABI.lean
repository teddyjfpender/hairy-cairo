/-! # The words that an entry wrapper returns

Shared with the separately built Cairo VM Lean adapter. A Starknet
entry wrapper returns a tag and two relocatable pointers. Cell count
alone cannot tell us whether the payload exists or distinguish failure.
-/
namespace HairyCairoSpec.Host.CallABI

/-- A field-only view of one segment. An unassigned cell or a pointer is absent. -/
abbrev View := Nat → Option Nat

/-- Exact return or panic payload. -/
structure Outcome where
  /-- Only the two ABI tags are permitted. -/
  panic : Bool
  /-- All the pointed-to words, in order. -/
  words : List Nat
  deriving DecidableEq

/-- Evidence for consecutive field words, starting at an arbitrary offset. -/
inductive Contents (m : View) : Nat → List Nat → Prop where
  /-- No reads for an empty span. -/
  | nil (i) : Contents m i []
  /-- Never replace a missing cell with zero. -/
  | cons {i n ns} (cell : m i = some n) (later : Contents m (i+1) ns) :
      Contents m i (n :: ns)

/-- Read a span in increasing address order. -/
def read (m : View) (i : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n+1 => do
    let x ← m i
    let xs ← read m (i+1) n
    return x :: xs

/-- Every supplied word is read exactly once and all positions are accounted for. -/
theorem read_iff {m : View} {i n : Nat} {xs : List Nat} :
    read m i n = some xs ↔ xs.length = n ∧ Contents m i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs with
    | nil => exact iff_of_true rfl ⟨rfl,.nil i⟩
    | cons => simp [read]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨v,cell,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs,rest,h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      obtain ⟨len,words⟩ := ih.mp rest
      exact ⟨congrArg Nat.succ len,.cons cell words⟩
    · rintro ⟨len,h⟩
      cases h with
      | nil => contradiction
      | cons cell later =>
        have rest := ih.mpr ⟨Nat.succ.inj len,later⟩
        simp [read,cell,rest]

/-- Canonical ABI discriminant. -/
def tag (panic : Bool) : Nat := if panic then 1 else 0

/-- The consumer chooses a maximum payload length. -/
def decode (m : View) (limit k : Nat) (lo hi : Int × Nat) : Option Outcome :=
  if lo.1 = hi.1 ∧ lo.2 ≤ hi.2 ∧ hi.2 - lo.2 ≤ limit ∧ k ≤ 1 then do
    let data ← read m lo.2 (hi.2-lo.2)
    return ⟨decide (k = 1), data⟩
  else none

/-- Necessary and sufficient conditions. No assumption about the origin of the memory. -/
theorem decode_iff {m : View} {limit k : Nat} {lo hi : Int × Nat} {o : Outcome} :
    decode m limit k lo hi = some o ↔
    lo.1 = hi.1 ∧ lo.2 + o.words.length = hi.2 ∧ o.words.length ≤ limit ∧
    k = tag o.panic ∧ Contents m lo.2 o.words := by
  constructor
  · intro h
    unfold decode at h
    split at h <;> try contradiction
    rename_i good
    obtain ⟨xs,found,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨len,words⟩ := read_iff.mp found
    obtain ⟨same,le,bound,kind⟩ := good
    refine ⟨same,?_,?_,?_,words⟩
    · simp only; omega
    · simp only; omega
    · simp only [tag,decide_eq_true_eq]; split <;> omega
  · rintro ⟨same,len,bound,rfl,words⟩
    have values := (read_iff (n := hi.2 - lo.2)).mpr ⟨by omega,words⟩
    have within : lo.2 ≤ hi.2 := by omega
    have size : hi.2 - lo.2 ≤ limit := by omega
    cases o with
    | mk panic data => cases panic <;> simp [decode,tag,same,within,size,values]

/-- Different witness addresses naming the same exact words give the same answer. -/
theorem relocate {m m' : View} {k limit : Nat} {lo hi : Int × Nat} {o : Outcome}
    (ok : decode m limit k lo hi = some o) (seg : Int) (start : Nat)
    (copied : Contents m' start o.words) :
    decode m' limit k (seg,start) (seg,start+o.words.length) = some o := by
  obtain ⟨_,_,len,kind,_⟩ := decode_iff.mp ok
  exact decode_iff.mpr ⟨rfl,rfl,len,kind,copied⟩

end HairyCairoSpec.Host.CallABI
