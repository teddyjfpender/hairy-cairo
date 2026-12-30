import HairyCairoChecker.Starknet.OsDispatchCompletion
import HairyCairoChecker.Starknet.OsDispatchShape

/-! # Typed ports of an executed Cairo 1 entry

Compute expected ports from a class entry's Sierra signature. Test them
against the compiled selector's name list independently of the recorded
ports. The shared ordering gives equality, including absence of omitted
ports. Class certification, placement, costs and host behavior remain
separate. This bridge does not certify a legacy class.
-/

namespace HairyCairoChecker.V1.OsDispatchAbi

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.Casm (Memory Registers)
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoChecker.V1.Target (Artifact)
open HairyCairoChecker.V1.Starknet HairyCairoChecker.V1.OsDispatch
open HairyCairoChecker.V1.OsObserved (Schedule kinds sparse batches extendsImage)

variable {m : Memory} {tr : Nat → Registers} {n s j : Nat} {idx : Nat → Nat}
  {t : Schedule} {c : Cuts} {o : Offsets} {d : Felt}

/-- Bind each typed argument and result to the actual selected position.
Absence is checked against every selected label. -/
theorem same_port {i : Nat} {actual typed : Option Ports}
    (ord : Ordered m d s idx) (small : i < 10)
    (seen : ExactPort s idx o actual i) (ok : OsDispatch.slot m d s o typed i = true) :
    actual = typed := by
  cases h : typed with
  | none =>
    apply seen.1.mpr
    intro k lt eq
    have label := (ord k lt).2.1
    rw [eq] at label
    exact slot_required ok lt label h
  | some port =>
    apply (seen.2 port).mpr
    obtain ⟨k,lt,label,g,b⟩ := slot_present ok h
    obtain ⟨bound,read,_⟩ := ord k lt
    have eq : idx k = i :=
      OsNames.unique ⟨idx k,bound⟩ ⟨i,small⟩ (Option.some.inj (read.symm.trans label))
    exact ⟨k,lt,eq,by rw [← g,← b],fun l yl el => ord.unique yl lt (el.trans eq.symm)⟩

/-- Both register states, the range and all seven segment ports agree. -/
theorem same_call {actual typed : OsCall} (shape : ExactSlots m d s o actual)
    (ok : slots m d s o typed = true)
    (entry : actual.start = typed.start) (back : actual.stop = typed.stop) :
    actual = typed := by
  obtain ⟨_,idx,ordered,rc,other⟩ := shape
  simp only [slots,Bool.and_eq_true] at ok
  have range := same_port ordered (by decide) rc ok.1
  have ports : actual.segment = typed.segment := funext fun K =>
    same_port ordered (by cases K <;> decide) (other K)
      (List.all_eq_true.mp ok.2 K (by cases K <;> decide))
  cases actual
  cases typed
  simp only [OsCall.mk.injEq]
  exact ⟨entry,back,range,ports⟩

variable {p : Sierra} {b : Class Artifact} {cap : Nat} {i : HairyCairoSpec.Starknet.Frame cap}
  {l : Seat}

/-- Require both an entry and its Sierra function. Bound the selected list
even when checking a malformed candidate alone. -/
def signature (m : Memory) (p : Sierra) (b : Class Artifact)
    (i : HairyCairoSpec.Starknet.Frame cap) (l : Seat) (start stop : Registers)
    (names : Felt) (size : Nat) : Bool :=
  match b.find i with
  | none => false
  | some e =>
    match home p b.code e with
    | none => false
    | some fn =>
      let expected := callOf p fn (l.layout.start e) stop
      decide (start = expected.start ∧ size ≤ 10) &&
      slots m names size (modernOffsets size) expected

/-- Take the actual labels and their count from the returning OS frame. -/
def matchesEntry (m : Memory) (p : Sierra) (b : Class Artifact)
    (i : HairyCairoSpec.Starknet.Frame cap) (l : Seat) (v : OsObserved.Frame) : Bool :=
  let fp := v.call.stop.fp
  decide (v.call.stop.pc = 6920) &&
    signature m p b i l v.call.start v.call.stop (atCell m (fp+15)) (atCell m (fp+14)).val

/-- Derive the class theorem's entry hypothesis from a list and signature. -/
theorem identified (cpu : Casm.Trace m n tr) (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (init : setup m tr n c t.range = true) (dispatch : validCalls m tr c t = true)
    (lt : j < t.visits.size) (ok : matchesEntry m p b i l t.visits[j] = true) :
    Is p b i l t.call j t.visits[j].call.stop := by
  intro e fn found homeOf
  simp only [matchesEntry,signature,found,homeOf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨pc,⟨start,_⟩,ports⟩ := ok
  have shape := all_shapes cpu (executed cpu init) partition dispatch lt
  simp only [Shape,ite_eq_left pc] at shape
  simp only [Schedule.call,Array.getElem?_eq_getElem lt]
  exact same_call shape ports start rfl

variable {image : Array (Option Felt)} {F : AirFns} {fill : Felt}

/-- A class result with entry comparison, dispatch, segments and CPU bound
to one observed frame and one completion. -/
theorem checkedCall {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact} {cap : Nat}
    {i : HairyCairoSpec.Starknet.Frame cap} {l : Seat} {j : Nat}
    (cert : Certified p a b) (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (ok : OsDispatchCompletion.check F image fill tr n c t = true) (mods : batches (sparse image) t = true)
    (lt : j < t.visits.size) (abi : matchesEntry (OsTrace.complete image fill) p b i l t.visits[j] = true)
    (enters : HairyCairoChecker.V1.Starknet.turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l)
    (loaded : ∀ c ∈ (platform F p cap).cells b i l, OsTrace.complete image fill c.1 = some c.2)
    (halted : t.visits[j].call.stop.pc = (platform F p cap).halt l)
    (prices : Tabled p b.code.md ⟨OsTrace.complete image fill, l.layout.base + b.code.casm.bytecode.toList.length⟩)
    {events : Trace Request Reply} {o : Outcome} {k : Nat}
    (shows : (platform F p cap).read b i l (OsTrace.complete image fill) t.visits[j].count
      t.visits[j].call.stop = (events, o, k))
    (conforms : (starknet cap).Conforms i [] events) :
    o.Settled ∧ Accepted F p a i events o := by
  have trace : Casm.Trace (OsTrace.complete image fill) n tr := fun k lt =>
    Casm.Step.mono extendsImage (OsTrace.trace cpu k lt)
  have checks := ok
  simp only [OsDispatchCompletion.check,Bool.and_eq_true] at checks
  have here := identified trace partition checks.1.1.1 checks.1.1.2 lt abi
  exact OsDispatchCompletion.checkedCall cert cpu partition ok mods lt here enters fits loaded
    halted prices shows conforms

end HairyCairoChecker.V1.OsDispatchAbi
