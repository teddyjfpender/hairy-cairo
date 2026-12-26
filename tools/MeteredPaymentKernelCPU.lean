import MeteredPaymentKernelBounds
import MeteredPaymentKernelImage

/-! Reduce the very same symbolic CPU checks as MeteredPaymentCPU in
small windows. The last register of one window must be the next window's
first. Code accesses use the checked index and the two original footers. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment MeteredPayment.Progress MeteredPayment.Original
namespace MeteredPaymentKernel

set_option maxRecDepth 8192

private def fast (p : Path) (cls : Class) : Tape := fun a =>
  if base a.segment ≤ a.offset then
    let i := a.offset - base a.segment
    if a.segment = 0 then
      if i = cls.code.size + 1 then some (.fixed (.relocatable ⟨6,0⟩))
      else if i = cls.code.size then some (.fixed (.felt (Felt.ofNat 0x208b7fff7fff7ffe)))
      else cls.code[i]?.map fun w => Cell.fixed (.felt w)
    else (p.payload a.segment)[i]?
  else none

private theorem accelerated (p : Path) (cls : Class) : tape p cls = fast p cls := by
  funext a
  simp only [tape,fast,Path.segment]
  split <;> try rfl
  split
  · rw [Array.getElem?_push,Array.size_map,image,Array.size_push,Array.getElem?_map,Array.getElem?_push]
    split_ifs <;> rfl
  · simp

def indexedTape (p : Path) : Tape := fun a =>
  if base a.segment ≤ a.offset then
    let i := a.offset - base a.segment
    if a.segment = 0 then
      if i = 1283 then some (.fixed (.relocatable ⟨6,0⟩))
      else if i = 1282 then some (.fixed (.felt (Felt.ofNat 0x208b7fff7fff7ffe)))
      else (indexed.atPC i).map fun w => Cell.fixed (.felt w)
    else (p.payload a.segment)[i]?
  else none

theorem sameTape (p : Path) : tape p contract = indexedTape p := by
  rw [accelerated]
  funext a
  simp only [fast,indexedTape,size,indexedAt,Array.getElem?_toList]

private theorem cons {p : Path} {t : Tape} {n : Nat} {last r a : Registers} {tail : List Registers} :
  (validate p t n last r (a::tail)).isSome =
    ((Progress.step p t n r a).isSome && (validate p t n last a tail).isSome) := by
  rw [validate]
  cases Progress.step p t n r a <;> cases validate p t n last a tail <;> rfl

private theorem both {p : Path} {t : Tape} {n : Nat} {last r next : Registers} {l₁ l₂ : List Registers}
    (h : (validate p t n next r l₁).isSome) (g : (validate p t n last next l₂).isSome) :
    (validate p t n last r (l₁ ++ l₂)).isSome := by
  induction l₁ generalizing r with
  | nil =>
    rw [validate, MeteredPrice.ensure] at h
    by_cases e : r = next
    · subst r; exact g
    · rw [dif_neg e] at h
      contradiction
  | cons a as ih =>
    rw [List.cons_append,cons]
    rw [cons] at h
    exact Bool.and_eq_true_iff.mpr ((Bool.and_eq_true_iff.mp h).imp_right ih)

def index (p : Path) (i : Nat) :=
  (initial p.entry :: p.rows)[i]?.getD (initial p.entry)

def segment (p : Path) (i n : Nat) :=
  (validate p (indexedTape p) 1283 (index p (i+n)) (index p i) ((p.rows.drop i).take n)).isSome

theorem concatenate {p : Path} {i n m : Nat}
    (a : segment p i n) (b : segment p (i+n) m) : segment p i (n+m) := by
  unfold segment
  rw [List.take_add,List.drop_drop,← Nat.add_assoc]
  exact both a b

private theorem endRegister (p : Path) : index p (0+p.steps) = MeteredTrace.exitReg p.height := by cases p <;> rfl

theorem checkedPath (p : Path) (a : segment p 0 p.steps) : cpu p contract := by
  rw [cpu,sameTape,image,Array.size_push,size]
  unfold segment at a
  rw [endRegister,List.drop_zero,List.take_of_length_le (by rw [Progress.length])] at a
  exact a

#print axioms sameTape
#print axioms concatenate
#print axioms checkedPath
end MeteredPaymentKernel
