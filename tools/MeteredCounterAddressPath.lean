import MeteredCounterAddress
import MeteredCounterPointer

/-! Discharge the ContractAddress hint at both original locations.
A false address failure cannot reach either panic continuation. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.AddressTest
set_option maxRecDepth 8192

inductive Site where
  | argument
  | storage

def Site.pc : Site → Nat | .argument => 392 | .storage => 797
def Site.ap : Site → Nat | .argument => 16 | .storage => 26
def Site.fp : Site → Nat | .argument => 7 | .storage => 21
def Site.slot : Site → Nat | .argument => 15 | .storage => 25
def Site.rptr : Site → Nat | .argument => 0 | .storage => 15
def Site.rcStart : Site → Nat | .argument => 0 | .storage => 2
def Site.rcOffset : Site → Nat | .argument => 2 | .storage => 0
def Site.back : Site → Nat | .argument => 6 | .storage => 20

structure Site.Env (site : Site) (m : Store) : Prop where
  program : Program m (image contract)
  rc : Read m site.rptr (ptr 2 site.rcStart)
  checked : Ranges m

variable {m : Store} {last n a : Nat} {site : Site}

local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem reject (ctx : site.Env m)
    (run : Walk m last n (reg (site.pc+2) (site.ap+1) site.fp))
    (valid : a < 2^251) (read : Read m site.slot (word a)) : False := by
  have p := ctx.program
  obtain ⟨_,_,_,dst,rem,diff,r4,_⟩ := addCell p run site.slot (site.ap+5) ⟨0,site.pc+3⟩
    (win site) (sameOp site) (immediate p (site.pc+3) (2^251) (inside site) (sameOp site))
    (sameOp site) (site.pc+4) (sameOp site)
  obtain ⟨hi,_,high,mul,r6,_⟩ := product p r4 (site.ap+2) site.ap excess (win site) (sameOp site)
    (immediate p (site.pc+5) excess (inside site) (sameOp site)) (sameOp site) (sameOp site)
  obtain ⟨_,_,y,_,d,x,low,add,r7,_⟩ := assign p r6 (site.ap+5) (site.ap+2) (.cell ⟨1,site.ap+1⟩) true
    (win site) (sameOp site) (sameOp site) (site.pc+7) (sameOp site)
  change Read m (site.ap+1) y at low
  obtain ⟨_,_,h,cell,r8,_⟩ := relative p r7 site.ap site.rptr 2 site.rcStart site.rcOffset
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  have bound := bounded ctx.checked cell (stack h high)
  obtain ⟨z,_,l,cell',r9,_⟩ := relative p r8 (site.ap+1) site.rptr 2 site.rcStart (site.rcOffset+1)
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  obtain ⟨lo,same,lowBound⟩ := ctx.checked _ z cell'
  rw [same] at l
  obtain ⟨_,_,_,shift,b,sum,r11,_⟩ := plainAdd p r9 (site.ap+3) (site.ap+1)
    (2^128-excess-1) (win site) (sameOp site)
    (immediate p (site.pc+10) (2^128-excess-1) (inside site) (sameOp site))
    (sameOp site) (sameOp site)
  rw [stack b l] at sum
  change _ = Value.felt (lo + Felt.ofNat (2^128-excess-1)) at sum
  rw [sum] at shift
  obtain ⟨_,_,extra,cell'',_,_⟩ := relative p r11 (site.ap+3) site.rptr 2 site.rcStart
    (site.rcOffset+2) false ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  have cap := bounded ctx.checked cell'' (stack extra shift)
  rw [stack x mul,stack low l] at add
  change _ = Value.felt (hi * Felt.ofNat excess + lo) at add
  rw [stack dst read,stack rem d,add] at diff
  exact negative valid bound lowBound cap (Value.felt.inj diff)

/-- The honest arm need not fix a unique limb assignment. Its only
later observable is the original word and its range-check consumption. -/
theorem proceed (ctx : site.Env m) (run : Walk m last n (reg site.pc site.ap site.fp))
    (valid : a < 2^251) (read : Read m site.slot (word a)) :
    ∃ k, Walk m last k (reg (site.pc+22) (site.ap+5) site.fp) ∧ n = k+7 := by
  have p := ctx.program
  obtain ⟨_,_,_,tail,t0⟩ := jumpIf p run (site.ap+4) site.back 14 true (win site) (sameOp site)
    (immediate p (site.pc+1) 14 (inside site) (sameOp site)) (sameOp site) (sameOp site) (sameOp site)
  split at tail
  · exact False.elim (reject ctx tail valid read)
  obtain ⟨_,_,_,_,r16,t14⟩ := product p tail (site.ap+2) site.ap unit (win site) (sameOp site)
    (immediate p (site.pc+15) unit (inside site) (sameOp site)) (sameOp site) (sameOp site)
  obtain ⟨_,_,_,_,_,_,_,_,r17,t16⟩ := assign p r16 site.slot (site.ap+2) (.cell ⟨1,site.ap+1⟩) true
    (win site) (sameOp site) (sameOp site) (site.pc+17) (sameOp site)
  obtain ⟨_,_,_,_,r18,t17⟩ := relative p r17 site.ap site.rptr 2 site.rcStart site.rcOffset
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  obtain ⟨_,_,_,_,r19,t18⟩ := relative p r18 (site.ap+1) site.rptr 2 site.rcStart (site.rcOffset+1)
    true ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  obtain ⟨_,_,_,_,_,_,r21,t19⟩ := plainAdd p r19 (site.ap+3) (site.ap+1)
    (2^128-unit) (win site) (sameOp site)
    (immediate p (site.pc+20) (2^128-unit) (inside site) (sameOp site)) (sameOp site) (sameOp site)
  obtain ⟨_,k,_,_,next,t21⟩ := relative p r21 (site.ap+3) site.rptr 2 site.rcStart
    (site.rcOffset+2) false ctx.rc (win site) (sameOp site) (sameOp site) (sameOp site) (sameOp site)
  exact ⟨k,next,by omega⟩

#print axioms proceed
end MeteredCounter.AddressTest
