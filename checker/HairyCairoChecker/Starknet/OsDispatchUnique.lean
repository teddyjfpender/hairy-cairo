import HairyCairoChecker.Starknet.OsDispatchShape
import HairyCairoChecker.Starknet.OsDispatchChain

/-! # Unique reconstruction of the accepted call sequence

The first and last rows of each excursion are forced by the trace.
Reconstruct the full tracked port list and the pointer vectors from those
rows and memory. Thus two accepted schedules agree on every call, even
if they choose different initialization cuts. The Boolean comparisons
interpret raw addresses as field elements. We keep that distinction
explicit when comparing the vectors and count addresses.
-/

namespace HairyCairoChecker.V1.OsWindows

open HairyCairoSpec.Casm

variable {tr : Nat → Registers} {limit n cursor : Nat} {v w : Window} {vs ws : List Window}

private theorem head (a : check tr limit n cursor (v :: vs) = true)
    (b : check tr limit n cursor ws = true) :
    ∃ w tail, ws = w :: tail ∧ w.first ≤ v.first := by
  have h := valid a List.mem_cons_self
  have pos : v.first < v.last := Nat.lt_add_of_pos_right h.positive
  have out := h.outside v.first ⟨Nat.le_refl _,pos⟩
  obtain ⟨x,mem,lo,_⟩ :=
    (coverage b (Nat.le_of_lt h.later) (Nat.lt_trans pos h.fits)).mp out
  cases ws with
  | nil => contradiction
  | cons w tail =>
    refine ⟨w,tail,rfl,?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact lo
    · have before := (List.pairwise_cons.mp (ordered b)).1 x rest
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_of_lt before) lo)

private theorem ends (a : Valid tr limit n cursor v) (b : Valid tr limit n cursor w)
    (same : v.first = w.first) : v.last ≤ w.last := by
  apply Nat.le_of_not_lt
  intro lt
  have outside := a.outside w.last ⟨same ▸ Nat.le_add_right _ _,lt⟩
  rw [b.back] at outside
  exact Nat.not_lt_of_ge outside b.inside

private theorem sameWindow (a : Valid tr limit n cursor v) (b : Valid tr limit n cursor w)
    (same : v.first = w.first) : v = w := by
  have stop := Nat.le_antisymm (ends a b same) (ends b a same.symm)
  have count : v.count = w.count := by unfold Window.last at stop; omega
  have entry : v.entry = w.entry := by rw [← a.entry,← b.entry,same]
  have back : v.back = w.back := by rw [← a.back,← b.back,stop]
  cases v
  cases w
  exact Window.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨same,count,entry,back⟩

/-- A successful partition has unique row indices, lengths and endpoint
registers. This includes a trace with no contract instructions. -/
theorem unique (a : check tr limit n cursor vs = true) (b : check tr limit n cursor ws = true) :
    vs = ws := by
  induction vs generalizing ws cursor with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w tail =>
      obtain ⟨_,_,eq,_⟩ := head b a
      contradiction
  | cons v vs ih =>
    obtain ⟨w,tail,rfl,lo⟩ := head a b
    obtain ⟨x,xs,eq,hi⟩ := head b a
    cases eq
    have same := sameWindow (valid a List.mem_cons_self) (valid b List.mem_cons_self)
      (Nat.le_antisymm hi lo)
    subst w
    simp only [check,Bool.and_eq_true] at a b
    exact congrArg (v :: ·) (ih a.2 b.2)

end HairyCairoChecker.V1.OsWindows

namespace HairyCairoChecker.V1.OsDispatch

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Trust
open HairyCairoChecker.V1.OsObserved

/-- Locate the unique port of a row by searching at most ten names. -/
def recoverPort (m : Memory) (d : Felt) (s : Nat) (o : Offsets) (i : Nat) : Option Ports :=
  let position := (List.range (min s 10)).find? fun j =>
    decide (m (d + Felt.ofNat' j).val = some (OsNames.nameAt i))
  position.map fun j => ⟨⟨.fp,o.given j⟩,⟨.ap,o.back j⟩⟩

private def recoverCall (m : Memory) (w : OsWindows.Window) (d : Felt) (s : Nat)
    (o : Offsets) : OsCall :=
  ⟨w.entry,w.back,recoverPort m d s o 1,fun K => recoverPort m d s o (OsValidate.index K)⟩

/-- Reconstruct a candidate frame given only memory and the window. It
still needs dispatch verification, including positive reads at each site. -/
def recoverFrame (m : Memory) (w : OsWindows.Window) : Frame :=
  if w.back.pc = 6920 then
    let f := w.back.fp
    let s := (atCell m (f+14)).val
    let z := w.back.ap - (s+5)
    let call := recoverCall m w (atCell m (f+15)) s (modernOffsets s)
    ⟨call,w.first,w.count,(atCell m (f+9)).val,(atCell m (z+s+297)).val,
      (atCell m (f+8)+2).val⟩
  else
    let f := w.back.fp-9
    let cls := atCell m (f+9)
    let s := (atCell m (cls.val+7)).val
    let z := w.back.ap - (s+2)
    let call := recoverCall m w (atCell m (cls.val+8)) s
      (legacyOffsets s w.entry.fp (atCell m (f+12)))
    ⟨call,w.first,w.count,(atCell m f).val,(atCell m (z+s+296)).val,(atCell m (f+10)).val⟩

/-- Preserve the unmodified call, slots, step count and row. Normalize
only the addresses which the checker compares in the Cairo field. -/
def normalized (v : Frame) : Frame :=
  { v with p := (Felt.ofNat' v.p).val, q := (Felt.ofNat' v.q).val,
           rc := (Felt.ofNat' v.rc).val }

variable {m : Memory} {tr : Nat → Registers} {n i s : Nat} {d : Felt} {o : Offsets}
  {idx : Nat → Nat} {port : Option Ports} {v : Frame} {t u : Schedule} {c c' : Cuts}

private theorem portOf (size : s ≤ 10) (ord : Ordered m d s idx)
    (row : i < 10) (test : ExactPort s idx o port i) : recoverPort m d s o i = port := by
  simp only [recoverPort,Nat.min_eq_left size]
  cases h : (List.range s).find? (fun j =>
      decide (m (d + Felt.ofNat' j).val = some (OsNames.nameAt i))) with
  | none =>
    apply Eq.symm
    apply test.1.mpr
    intro j lt eq
    have absent := List.find?_eq_none.mp h j (List.mem_range.mpr lt)
    exact absent (decide_eq_true (by rw [(ord j lt).2.1,eq]))
  | some j =>
    have lt := List.mem_range.mp (List.mem_of_find?_eq_some h)
    obtain ⟨small,actual,_⟩ := ord j lt
    have matched := List.find?_some h
    have eq := OsNames.unique ⟨idx j,small⟩ ⟨i,row⟩ (Option.some.inj (actual.symm.trans (of_decide_eq_true matched)))
    exact ((test.2 _).mpr ⟨j,lt,eq,rfl,fun k hk he => ord.unique hk lt (he.trans eq.symm)⟩).symm

private theorem callOf (test : ExactSlots m d s o v.call) :
    recoverCall m v.window d s o = v.call := by
  obtain ⟨size,idx,ord,rng,others⟩ := test
  have same : (fun K => recoverPort m d s o (OsValidate.index K)) = v.call.segment :=
    funext fun K => portOf size ord (by cases K <;> decide) (others K)
  rw [recoverCall,portOf size ord (by decide) rng,same]
  rfl

private theorem cell {a : Nat} {x : Felt} (h : m a = some x) : atCell m a = x := by
  rw [atCell,h]
  rfl

/-- Agreement with reconstruction uses the executed selector. In
particular a duplicate label cannot make the first match ambiguous. -/
theorem recovered (shapeOK : Shape m v) (checkedOK : checked m tr c v = true) :
    recoverFrame m v.window = normalized v := by
  unfold recoverFrame
  split
  · rename_i branch
    change v.call.stop.pc = 6920 at branch
    simp only [checked,ite_eq_left branch,modern,Bool.and_eq_true,decide_eq_true_eq] at checkedOK
    obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,addr,previous,_,_,_,_,_,recorded⟩,_⟩,_⟩ := checkedOK
    simp only [Shape,ite_eq_left branch] at shapeOK
    simp only [Frame.window]
    rw [cell previous,cell recorded,addr]
    exact congrArg (fun call => { normalized v with call := call }) (callOf shapeOK)
  · rename_i branch
    change v.call.stop.pc ≠ 6920 at branch
    simp only [checked,ite_eq_right branch,legacy,Bool.and_eq_true,decide_eq_true_eq] at checkedOK
    obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,addr,previous,_,_,_,_,_,_,_,recorded⟩,_⟩,_⟩ := checkedOK
    simp only [Shape,ite_eq_right branch] at shapeOK
    simp only [Frame.window]
    rw [cell previous,cell recorded,cell addr]
    exact congrArg (fun call => { normalized v with call := call }) (callOf shapeOK)

/-- Reconstruct all accepted visits in their original order. -/
theorem reconstruction (cpu : Trace m n tr) (setupOK : setup m tr n c t.range = true)
    (windows : OsWindows.check tr 16377 n 0 t.windows = true)
    (calls : validCalls m tr c t = true) :
    t.visits.toList.map normalized = t.windows.map (recoverFrame m) := by
  rw [Schedule.windows,List.map_map]
  apply List.map_congr_left
  intro v mem
  have valid := OsWindows.valid windows (w := v.window) (List.mem_map.mpr ⟨v,mem,rfl⟩)
  have test := List.all_eq_true.mp calls v mem
  exact (recovered (shape cpu (executed cpu setupOK) valid test) test).symm

/-- Any two accepted parses of the same trace and memory give the same
calls with the same offsets and the same field-valued vector addresses.
No equality of the candidate cut indices is required. -/
theorem unique_visits (cpu : Trace m n tr) (setupA : setup m tr n c t.range = true)
    (windowsA : OsWindows.check tr 16377 n 0 t.windows = true)
    (callsA : validCalls m tr c t = true) (setupB : setup m tr n c' u.range = true)
    (windowsB : OsWindows.check tr 16377 n 0 u.windows = true)
    (callsB : validCalls m tr c' u = true) :
    t.visits.toList.map normalized = u.visits.toList.map normalized := by
  rw [reconstruction cpu setupA windowsA callsA, reconstruction cpu setupB windowsB callsB,
    OsWindows.unique windowsA windowsB]

/-- Identical normalized sequences have the same call count. -/
theorem unique_count (same : t.visits.toList.map normalized = u.visits.toList.map normalized) :
    t.visits.size = u.visits.size := by
  simpa only [List.length_map,Array.length_toList] using congrArg List.length same

private theorem atIndex (same : t.visits.toList.map normalized = u.visits.toList.map normalized)
    (left : i < t.visits.size) (right : i < u.visits.size) :
    normalized t.visits[i] = normalized u.visits[i] := by
  have eq := congrArg (fun xs : List Frame => xs[i]?) same
  simpa only [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem left,
    Array.getElem?_eq_getElem right,Option.map_some,Option.some.injEq] using eq

/-- Under the cursor ordering check even the natural-number count
addresses agree. The two vector addresses are still compared as felts. -/
theorem unique_at (same : t.visits.toList.map normalized = u.visits.toList.map normalized)
    (a : OsDispatchChain.order t = true) (b : OsDispatchChain.order u = true)
    (left : i < t.visits.size) (right : i < u.visits.size) :
    t.visits[i].call = u.visits[i].call ∧ t.visits[i].first = u.visits[i].first ∧
    t.visits[i].count = u.visits[i].count ∧ t.visits[i].rc = u.visits[i].rc ∧
    Felt.ofNat' t.visits[i].p = Felt.ofNat' u.visits[i].p ∧
    Felt.ofNat' t.visits[i].q = Felt.ofNat' u.visits[i].q := by
  have eq := atIndex same left right
  have x := (OsDispatchChain.reservation a left).2.1
  have y := (OsDispatchChain.reservation b right).2.1
  have call := congrArg Frame.call eq
  have start := congrArg Frame.first eq
  have count := congrArg Frame.count eq
  exact ⟨call,start,count,
    x.symm.trans ((congrArg Frame.rc eq).trans y),
    Fin.ext (congrArg Frame.p eq),Fin.ext (congrArg Frame.q eq)⟩

/-- When the vector addresses are themselves canonical, the raw frames
agree too. No fresh bound on the count address is needed. -/
theorem unique_frame (same : t.visits.toList.map normalized = u.visits.toList.map normalized)
    (a : OsDispatchChain.order t = true) (b : OsDispatchChain.order u = true)
    (left : i < t.visits.size) (right : i < u.visits.size)
    (p : t.visits[i].p < PRIME) (q : t.visits[i].q < PRIME)
    (p' : u.visits[i].p < PRIME) (q' : u.visits[i].q < PRIME) :
    t.visits[i] = u.visits[i] := by
  have eq := atIndex same left right
  unfold normalized at eq
  rw [(OsDispatchChain.reservation a left).2.1,(OsDispatchChain.reservation b right).2.1] at eq
  simp only [Felt.val_ofNat',Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q,
    Nat.mod_eq_of_lt p',Nat.mod_eq_of_lt q'] at eq
  exact eq

end HairyCairoChecker.V1.OsDispatch
