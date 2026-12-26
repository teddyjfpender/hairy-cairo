import MeteredPaymentClassImage
import MeteredPaymentFrame

/-! The side conditions of MeteredPaymentFrame on the original image.
The code region contains only fixed felts and the cost pointer. Check all
other segments separately to avoid expanding that large array repeatedly. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment MeteredPayment.Progress MeteredPayment.Original
namespace MeteredPaymentKernel

set_option maxRecDepth 8192
private theorem bounded (c : Class) (p : Path) : ((p.segment c 0).all safe) := by
  rw [Array.all_eq_true]
  intro i hi
  generalize hv : (p.segment c 0)[i] = v
  have h := Array.getElem_mem hi
  rw [hv] at h
  simp only [Path.segment,if_true,Array.mem_push,Array.mem_map] at h
  rcases h with ⟨w,_,rfl⟩ | rfl
  · rfl
  · rfl

theorem size : contract.code.size = 1282 := by decide +kernel

def payload (p : Path) := ids.tail.all fun s =>
  s != 0 && base s + (p.payload s).length < 2^64 && (p.payload s).all safe

theorem payloads (p : Path) : payload p := by cases p <;> decide +kernel

theorem fits_all (p : Path) : fits p contract := by
  have generic (c : Class) (limit : c.code.size = 1282) : fits p c := by
    apply List.all_eq_true.mpr
    intro s member
    change s ∈ (0:Int) :: ids.tail at member
    rcases List.mem_cons.mp member with rfl | rest
    · refine Bool.and_eq_true_iff.mpr ⟨?_,bounded c p⟩
      simp only [Path.segment,if_true,Array.size_push,Array.size_map,image,limit]
      decide
    · have ok := List.all_eq_true.mp (payloads p) s rest
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
      simp only [Path.segment,if_neg ok.1.1]
      rw [List.all_toArray]
      simp only [List.size_toArray,
        Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨ok.1.2,ok.2⟩
  exact generic contract size

theorem seen_all (p : Path) : sightings contract p = p.places := by cases p <;> decide +kernel

#print axioms size
#print axioms payloads
#print axioms fits_all
#print axioms seen_all
end MeteredPaymentKernel
