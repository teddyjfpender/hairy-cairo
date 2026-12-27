import MeteredPaymentKernelBounds
import MeteredPaymentKernelTick
import MeteredPaymentKernelImage

/-! Compose small, exactly fuelled frontiers of the symbolic search over
the indexed original image. No child or traversal result is trusted. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment MeteredPayment.Original
namespace MeteredPaymentKernel

set_option maxRecDepth 12000

def codeAt (i : Nat) : Option Felt :=
  if i = 1282 then some (Felt.ofNat 0x208b7fff7fff7ffe) else indexed.atPC i

theorem fromImage (i : Nat) : codeAt i = (image contract)[i]? := by
  simp only [codeAt,indexedAt,Array.getElem?_toList,image,Array.getElem?_push,size]

def step (t : Flow.Goal) (s : State) :=
  if s.pc < 1282 then
    match (decodeInstruction ((codeAt s.pc).getD 0).val).toOption with
    | some i => tick t s i ((codeAt (s.pc+1)).getD 0).val
    | none => none
  else none

def traverse (t : Flow.Goal) : Nat → State → Option (List State)
  | 0, s => some [s]
  | n+1, s => do
    match ← step t s with
    | [] => some []
    | [a] => traverse t n a
    | [a,b] => some ((← traverse t n a) ++ (← traverse t n b))
    | _ => none

def AllValid (t : Flow.Goal) (n : Nat) (xs : List State) :=
  ∀ c ∈ xs, State.Valid c contract t n

variable {t : Flow.Goal} {s : State} {n : Nat} {kids : List State}
theorem step_ok (ok : step t s = some kids) (below : AllValid t n kids) :
    s.Valid contract t (n+1) := by
  unfold step at ok
  rw [fromImage,fromImage] at ok
  split at ok <;> try contradiction
  rename_i limit
  split at ok <;> try contradiction
  rename_i i read
  have bytes : (image contract).size = 1283 := by rw [image,Array.size_push,size]
  exact tick_ok (i:=i) ⟨by change _ < (image contract).size; omega,read⟩
    (by change _ < (image contract).size; omega) ok below

theorem resolve {k : Nat} (ok : traverse t k s = some kids) (below : AllValid t n kids) :
    s.Valid contract t (n+k) := by
  induction k generalizing s kids with
  | zero =>
    cases ok
    exact below _ List.mem_cons_self
  | succ d ih =>
    rw [traverse] at ok
    cases link : step t s with
    | none =>
      rw [link] at ok
      contradiction
    | some children =>
      apply step_ok link
      rw [link] at ok
      match children with
      | [] => simp [AllValid]
      | [a] =>
        have h : traverse t d a = some kids := ok
        exact fun c hc => List.mem_singleton.mp hc ▸ ih h below
      | [a,b] =>
        change (do pure ((← traverse t d a) ++ (← traverse t d b))) = some kids at ok
        cases left : traverse t d a <;> cases right : traverse t d b <;>
          simp only [left,right,Option.some.injEq,bind,pure,Option.bind] at ok <;>
          try contradiction
        subst kids
        intro c hc
        rcases List.mem_cons.mp hc with rfl | last
        · exact ih left (fun _ mem => below _ (List.mem_append_left _ mem))
        · have r := List.mem_singleton.mp last
          subst c
          exact ih right (fun _ mem => below _ (List.mem_append_right _ mem))
      | _::_::_::_ => contradiction

#print axioms fromImage
#print axioms step_ok
#print axioms resolve
end MeteredPaymentKernel
