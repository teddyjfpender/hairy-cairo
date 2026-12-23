import HairyCairoChecker.Source.Construct
import HairyCairoChecker.Source.AddressFrames

/-! # Symbolic executions for both open address conversions

The two input domains are the entire field. The success and failure
proofs use the actual signed code words, distinct terminal instructions
and the same allocated stack height. An earlier RET on the other arm
can never interrupt the failure path.
-/

namespace HairyCairoChecker.Source.CompiledAddresses

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Addresses HairyCairoSpec.Math.Address V1 AddressFrames

private def mem (x z : Felt) (a : Buffer) : Memory := fun i =>
  if i ≤ 105 then some (Felt.ofInt ((0 :: words)[i]?.getD 0))
  else some ((frame x z a)[i-106]?.getD 0)

private theorem same {c : V1.Casm} (code : c.bytecode.toList = words) (k : Kind) (x : Raw) :
    Automatic.memoryAt (image c (.cast k x)) =
      mem (field x) (Felt.ofNat' (convert k x)) (buffer x) := by
  funext i
  have length : words.length = 105 := rfl
  simp only [Automatic.memoryAt,image,code,List.getElem?_toArray,stack,mem]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.getElem?_cons_succ]
    by_cases h : i < words.length
    · rw [List.getElem?_append_left (by simpa),List.getElem?_map,ite_eq_left (by omega),
        List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by rw [List.length_map];omega),List.length_map,length,
        ite_eq_right (by omega)]
      rfl

private def state (k : Kind) (pc ap : Nat) : Registers := ⟨1+entry k+pc,ap,110⟩

private abbrev live (k : Kind) (good : Bool) := (body k good).live 118

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem success (k : Kind) (x : Felt) (a : Parts)
    (eq : a.hi*factor limit+a.lo = x) :
    RunS (mem x x (pack limit a 1 0)) (live k true) 10 (state k 0 110) (final k true) := by
  cases k <;> (
    derive_assertions (helper .address ++ helper .hash)
    · trivial
    · rfl
    · exact congrArg some eq
    all_goals first | rfl | trivial)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem rejected (k : Kind) (x v : Felt) (a : Parts)
    (eq : a.hi*factor (PRIME-limit)+a.lo = v) (restore : v + Felt.ofInt limit = x) :
    RunS (mem x (Felt.ofNat' k.fallback) (pack (PRIME-limit) a 0 v))
      (live k false) 11 (state k 0 110) (final k false) := by
  cases k <;> (
    derive_assertions (helper .address ++ helper .hash)
    · trivial
    · exact congrArg some restore
    · rfl
    · exact congrArg some eq
    all_goals first | rfl | trivial)

set_option maxRecDepth 8192 in
private theorem ret (k : Kind) (good : Bool) (x z : Felt) (a : Buffer) :
    Step (mem x z a) (final k good) (Automatic.exit (final k good)) := by
  cases good <;> cases k <;> derive_ret (helper .address ++ helper .hash)

private def accepted (x : Raw) : Bool := decide (x.val < limit)

private theorem path (k : Kind) (x : Raw) :
    RunS (mem (field x) (Felt.ofNat' (convert k x)) (buffer x))
      (live k (accepted x)) (steps (.cast k x)) (state k 0 110) (final k (accepted x)) := by
  rcases buffer_valid x with ⟨h,a,w,ok⟩ | ⟨h,a,w,ok,restore⟩
  · have unchanged : Felt.ofNat' x.val = field x :=
      Fin.ext (Nat.mod_eq_of_lt (show x.val < PRIME from x.isLt))
    simp only [w,convert,embed,h,↓reduceIte,Option.getD_some,unchanged,accepted,decide_true,steps]
    exact success k _ _ ok.2.2.2
  · simp only [w,convert,embed,h,↓reduceIte,Option.getD_none,accepted,decide_false,steps]
    exact rejected k _ _ _ ok.2.2.2 restore

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {m : Meta} {r : Report} {f : SFunc}

private theorem valid (x : Raw) :
    (buffer x).pair.hi.val < 2^128 ∧ (buffer x).pair.lo.val < 2^128 ∧
    (buffer x).check.val < 2^128 := by
  rcases buffer_valid x with ⟨_,a,w,ok⟩ | ⟨_,a,w,ok,_⟩ <;>
    rw [w] <;> exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

private theorem available (code : c.bytecode.toList = words) (k : Kind) (x : Raw) (good : Bool) :
    ∀ a ∈ (body k good).accesses, a.Valid (image c (.cast k x)) (final k good).ap := by
  intro a ha
  have size : (image c (.cast k x)).size = 121 := by unfold image; rw [code];rfl
  simp only [body,List.mem_singleton] at ha
  subst a
  refine ⟨Nat.le_refl 118,by rw [size];exact Nat.le_refl 121,(by decide : 121 < 2^64),by rw [same code k x];rfl,?_⟩
  intro i hi z read
  change i < 3 at hi
  have h := valid x
  rw [same code k x] at read
  have index : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases index with rfl | rfl | rfl
  · change some (buffer x).pair.hi = some z at read
    exact Option.some.inj read ▸ h.1
  · change some (buffer x).pair.lo = some z at read
    exact Option.some.inj read ▸ h.2.1
  · change some (buffer x).check = some z at read
    exact Option.some.inj read ▸ h.2.2

set_option maxRecDepth 4096 in
private theorem trace (code : c.bytecode.toList = words) (k : Kind) (x : Raw) :
    let i := Input.cast k x
    RangeTrace.Trace (body k (accepted x)) (args i) (result i) (image c i)
      (steps i) (final k (accepted x)) := by
  have size : (image c (.cast k x)).size = 121 := by unfold image; rw [code];rfl
  refine ⟨?_,by cases k <;> cases accepted x <;> decide,?_,?_,available code k x _,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < words.length at hi
    change _ = some (Felt.ofInt (words[i]'hi))
    rw [same code k x,mem,ite_eq_left (show 1+i ≤ 105 by have : words.length = 105 := rfl;omega),
      Nat.add_comm 1,List.getElem?_cons_succ,List.getElem?_eq_getElem hi]
    rfl
  · rw [same code k x]
    exact path k x
  · rw [size]
    exact ⟨rfl,rfl,(by decide : 118 < 2^64),(by decide : 118 ≤ 121),by cases k <;> cases accepted x <;> decide⟩
  · rw [same code k x]
    rfl
  · rw [same code k x]
    rfl
  · intro i hi
    have zero : i = 0 := by change i < 1 at hi;omega
    subst i
    rw [same code k x]
    cases k <;> cases accepted x <;> rfl
  · rw [same code k x]
    rfl
  · rw [same code k x]
    rfl
  · rw [same code k x]
    exact ret _ _ _ _ _

/-- Both arms of a checked conversion must meet the physical range schedule. -/
def Ready (a : Annot) (k : Kind) : Prop :=
  (body k true).ready a ∧ (body k false).ready a

instance (a : Annot) (k : Kind) : Decidable (Ready a k) := by
  unfold Ready
  infer_instance

set_option maxRecDepth 4096 in
/-- A complete trace from the original entry to the final RET, for
every field input. The ABI and total execution are tied to this artifact. -/
theorem execution (ok : Automatic.check p c t m = .ok r) (k : Kind)
    (member : (f,some (entry k)) ∈ p.funcs.zip t.entries)
    (code : c.bytecode.toList = words) (ready : Ready (annotOf p c t m r.envs) k)
    (input : Automatic.inputDomains p f = some [TypedFlow.scalar .rc,TypedFlow.scalar .field])
    (output : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,1])
    (x : Raw) :
    Automatic.Execution p c t m f (args (.cast k x)) (image c (.cast k x)) (steps (.cast k x))
      (result (.cast k x)) r (entry k) (final k (decide (x.val < limit))) := by
  have admitted : Automatic.Admissible p f (args (.cast k x)) :=
    ⟨_,input,.cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩
  have checked : (body k (accepted x)).ready (annotOf p c t m r.envs) := by
    cases accepted x
    · exact ready.2
    · exact ready.1
  exact (trace code k x).execution ok member code (by decide : 1 + 105 < 2^64)
    checked admitted output

end HairyCairoChecker.Source.CompiledAddresses
