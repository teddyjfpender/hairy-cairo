import MeteredCounterMethod
import MeteredCounterPointer
import MeteredCounterAddress

/-! Four wrappers share the checked u128 decomposition. The fourth
is the internal read in increase_counter. Its range-check starts at an
interior pointer and its saved PC belongs to the same code segment. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.U128
set_option maxRecDepth 8192

/-- Locations of the four additional limb checks, after the getter. -/
inductive Site where
  | constructorArg
  | increaseArg
  | decreaseArg
  | stored

def Site.pc : Site → Nat
  | .constructorArg => 362
  | .increaseArg => 130
  | .decreaseArg => 246
  | .stored => 577

def Site.errorDelta : Site → Nat
  | .constructorArg => 137
  | .increaseArg | .decreaseArg => 51
  | .stored => 160

def Site.ap : Site → Nat | .stored => 27 | _ => 12
def Site.value : Site → Nat | .stored => 25 | _ => 10
def Site.fp : Site → Nat | .stored => 21 | _ => 7
def Site.rptr : Site → Nat | .stored => 15 | _ => 0
def Site.rcStart : Site → Nat | .stored => 2 | _ => 0
def Site.rcOffset : Site → Nat | .stored => 0 | _ => 1
def Site.back : Site → Nat | .stored => 20 | _ => 6
def Site.target : Site → Address | .stored => ⟨0,177⟩ | _ => ⟨5,0⟩

private abbrev base := 340282366920938463463374607431768211456
private abbrev top := 10633823966279327296825105735305134080

/-- The bad branch requires a nonzero high limb under the canonical
field bound. This is impossible for a valid u128 value. -/
private theorem canonical {v : Nat} {hi lo : Felt} (small : v < base)
    (low : lo.val < base) (cap : hi.val < top ∨ (hi.val = top ∧ lo.val = 0))
    (eq : Felt.ofNat v = hi * Felt.ofNat base + lo) : hi = Felt.ofNat 0 := by
  have prime : feltModulus = top * base + 1 := rfl
  have bound : hi.val * base + lo.val < feltModulus := by
    conv => rhs; rw [prime]
    rcases cap with lt|⟨a,b⟩
    · have h := Nat.mul_le_mul_right base lt
      rw [Nat.succ_mul] at h
      omega
    · rw [a,b]; omega
  have pos : base < feltModulus := by decide
  have h := congrArg Fin.val eq
  have productSmall : hi.val * base < feltModulus := by omega
  simp only [Felt.ofNat,Fin.val_add,Fin.val_mul,Nat.mod_eq_of_lt pos,
    Nat.mod_eq_of_lt (small.trans pos),Nat.mod_eq_of_lt productSmall,
    Nat.mod_eq_of_lt bound] at h
  apply Fin.ext
  change hi.val = 0
  by_contra ne
  have lower := Nat.mul_le_mul_right base (show 1 ≤ hi.val by omega)
  rw [Nat.one_mul] at lower
  omega

private theorem largest {f : Felt}
    (eq : f + Felt.ofNat (feltModulus-top) = Felt.ofNat 0) : f.val = top := by
  have h : Felt.ofNat (feltModulus-top) + Felt.ofNat top = 0 := by decide
  have same : f = Felt.ofNat top := by
    calc
      _ = f + (Felt.ofNat (feltModulus-top) + Felt.ofNat top) := by rw [h,add_zero]
      _ = _ := by rw [← add_assoc,eq]; exact zero_add _
  rw [same]
  rfl

variable {m : Store} {last n : Nat} {site : Site}

structure Site.Env (site : Site) (m : Store) : Prop where
  program : Program m (image contract)
  rc : Read m site.rptr (ptr 2 site.rcStart)
  back : Read m site.back (.relocatable site.target)
  checked : Ranges m

local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem finalBound (ctx : site.Env m) (run : Walk m last n (reg (site.pc+15) (site.ap+5) site.fp))
    {hi d : Felt} (high : Read m (site.ap+3) (.felt hi)) (extra : Read m (site.ap+2) (.felt d)) :
    d.val < base ∧ hi ≠ Felt.ofNat 0 := by
  have p := ctx.program
  obtain ⟨_,_,dst,cell,r16,_⟩ := relative p run (site.ap+2) site.rptr 2 site.rcStart
    (site.rcOffset+2) false ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  refine ⟨bounded ctx.checked cell (stack dst extra),?_⟩
  intro zero
  obtain ⟨_,_,test,tail,_⟩ := jumpIf p r16 (site.ap+3) site.back site.errorDelta false
    (win site) (sameOp site) (immediate p (site.pc+17) site.errorDelta (inside site) (sameOp site))
    (sameOp site) (sameOp site) (sameOp site)
  rw [stack test high,zero,if_pos (show Value.felt (Felt.ofNat 0) = word 0 from rfl)] at tail
  obtain ⟨_,_,_,a,b,sum,_,_⟩ := plainAdd p tail site.back site.back 1 (win site) (sameOp site)
    (immediate p (site.pc+19) 1 (inside site) (sameOp site)) (sameOp site) (sameOp site)
  rw [stack a ctx.back,stack b ctx.back] at sum
  have impossible := congrArg Address.offset (Value.relocatable.inj (plusOne sum))
  change site.target.offset = site.target.offset + 1 at impossible
  omega

private theorem splitBound (ctx : site.Env m) (run : Walk m last n (reg (site.pc+5) (site.ap+4) site.fp))
    {hi lo : Felt} (high : Read m (site.ap+3) (.felt hi)) (low : Read m (site.ap+4) (.felt lo))
    (boundH : hi.val < base) (boundL : lo.val < base) :
    (hi.val < top ∨ (hi.val = top ∧ lo.val = 0)) ∧ hi ≠ Felt.ofNat 0 := by
  have p := ctx.program
  obtain ⟨_,_,_,rd,rl,sum,r7,_⟩ := addCell p run (site.ap+1) (site.ap+3) ⟨0,site.pc+6⟩
    (win site) (sameOp site) (immediate p (site.pc+6) (feltModulus-top) (inside site) (sameOp site))
    (sameOp site) (site.pc+7) (sameOp site)
  rw [stack rl high] at sum
  obtain ⟨_,_,flag,tail,_⟩ := jumpIf p r7 (site.ap+1) site.back 6 false (win site) (sameOp site)
    (immediate p (site.pc+8) 6 (inside site) (sameOp site)) (sameOp site) (sameOp site) (sameOp site)
  rw [stack flag rd] at tail
  split at tail
  · rename_i equal
    have isTop := largest (f := hi) (Value.felt.inj (Eq.trans (Eq.symm sum) equal))
    obtain ⟨_,_,_,a,b,add,r11,_⟩ := plainAdd p tail (site.ap+2) (site.ap+4) (base-1)
      (win site) (sameOp site) (immediate p (site.pc+10) (base-1) (inside site) (sameOp site))
      (sameOp site) (sameOp site)
    rw [stack b low] at add
    change _ = Value.felt (lo + Felt.ofNat (base-1)) at add
    rw [add] at a
    obtain ⟨_,r15,_⟩ := jumpRel p r11 site.back site.back 4 (win site) (sameOp site)
      (immediate p (site.pc+12) 4 (inside site) (sameOp site)) (sameOp site) (sameOp site)
    obtain ⟨checked,nonzero⟩ := finalBound ctx r15 high a
    have bound := AddressTest.low_bound boundL (Nat.sub_le _ _) checked
    exact ⟨.inr ⟨isTop,by omega⟩,nonzero⟩
  · obtain ⟨_,_,_,a,b,add,r15,_⟩ := plainAdd p tail (site.ap+2) (site.ap+3) (base-top)
      (win site) (sameOp site) (immediate p (site.pc+14) (base-top) (inside site) (sameOp site))
      (sameOp site) (sameOp site)
    rw [stack b high] at add
    change _ = Value.felt (hi + Felt.ofNat (base-top)) at add
    rw [add] at a
    obtain ⟨checked,nonzero⟩ := finalBound ctx r15 high a
    have bound := AddressTest.low_bound boundH (Nat.sub_le _ _) checked
    exact ⟨.inl (by omega),nonzero⟩

/-- A valid u128 can never go through the invalid-limb arm. The method,
source address and saved return address are explicit. -/
theorem validBranch (ctx : site.Env m) (run : Walk m last n (reg site.pc site.ap site.fp))
    {v : Nat} (small : v < 2^128) (value : Read m site.value (word v)) : False := by
  have p := ctx.program
  obtain ⟨a,_,rd,cell,r1,_⟩ := relative p run (site.ap+3) site.rptr 2 site.rcStart site.rcOffset
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  obtain ⟨hi,same,highBound⟩ := ctx.checked _ a cell
  rw [same] at rd
  obtain ⟨b,_,rd',cell',r2,_⟩ := relative p r1 (site.ap+4) site.rptr 2 site.rcStart (site.rcOffset+1)
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  obtain ⟨lo,equal,lowBound⟩ := ctx.checked _ b cell'
  rw [equal] at rd'
  obtain ⟨_,_,high,mul,r4,_⟩ := product p r2 site.ap (site.ap+3) base (win site) (sameOp site)
    (immediate p (site.pc+3) base (inside site) (sameOp site)) (sameOp site) (sameOp site)
  rw [Value.felt.inj (stack high rd)] at mul
  obtain ⟨_,_,_,vv,dst,sum,r5,_⟩ := addCell p r4 site.value site.ap ⟨1,site.ap+4⟩
    (win site) (sameOp site) rd' (sameOp site) (site.pc+5) (sameOp site)
  rw [stack vv value,stack dst mul] at sum
  obtain ⟨cap,nonzero⟩ := splitBound ctx r5 rd rd' highBound lowBound
  exact nonzero (canonical small lowBound cap (Value.felt.inj sum))

#print axioms validBranch
end MeteredCounter.U128
