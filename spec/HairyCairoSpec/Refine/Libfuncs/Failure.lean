import HairyCairoSpec.Refine.Libfuncs.Modulus
import HairyCairoSpec.Refine.Flow
import HairyCairoSpec.Sierra.Libfuncs.Failure

/-! # Verification of a failed circuit multiplication

Every offset, six range-check cells, the extra multiplication, the four
nullifier limbs and the short-circuit tests are part of the proof. The
location suggested by AllocSegment is arbitrary. The contents at that
location have to describe the nullifier product for this failure.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace CircuitFailure

variable {mem : Memory} {s : Registers}

/-- The failure token is an eight-cell input. -/
theorem readToken {a b c d e f g h : CellRef} {rs : List RefExpr} {vs : List Value}
    (v : evalRefs mem s ([.deref a,.deref b,.deref c,.deref d,
      .deref e,.deref f,.deref g,.deref h] :: rs) = some vs) :
    ∃ x y z w p q r t xs, a.read mem s = some x ∧ b.read mem s = some y ∧
      c.read mem s = some z ∧ d.read mem s = some w ∧ e.read mem s = some p ∧
      f.read mem s = some q ∧ g.read mem s = some r ∧ h.read mem s = some t ∧
      evalRefs mem s rs = some xs ∧ vs = [x,y,z,w,p,q,r,t] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp v
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x,hx,_,⟨y,hy,_,⟨z,hz,_,⟨w,hw,_,⟨p,hp,_,⟨q,hq,_,⟨r,hr,_,⟨t,ht,_,rfl,rfl⟩,
    rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hv
  exact ⟨x,y,z,w,p,q,r,t,xs,hx,hy,hz,hw,hp,hq,hr,ht,hxs,rfl⟩

/-- Jump to the common end on the first nonzero limb. -/
def requireNonzero (zero one : CellRef) : Flow :=
  let bad := Flow.checks 12 [⟨one,.deref zero,false⟩]
  let stop := Flow.checks 12 []
  Flow.fork (tmp 8) 12 false
    (Flow.fork (tmp 9) 12 false
      (Flow.fork (tmp 10) 12 false
        (Flow.fork (tmp 11) 12 false bad stop) stop) stop) stop

theorem on_zero {flag : CellRef} {yes no : Flow}
    (h : (Flow.fork flag 12 false yes no).Holds mem s)
    (hx : flag.read mem s = some 0) : yes.Holds mem s := by
  rcases h with ⟨_,ok⟩ | ⟨x,he,ne,-⟩
  · exact ok
  exact False.elim (ne (Option.some.inj (he.symm.trans hx)))

theorem positive {zero one : CellRef} {xs : Value}
    (hz : zero.read mem s = some 0) (ho : one.read mem s = some 1)
    (h : (requireNonzero zero one).Holds mem s) (vals : (fourRefs 8).eval mem s = some xs) :
    0 < Circuit.word xs := by
  simp only [fourRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at vals
  obtain ⟨x,hx,_,⟨y,hy,_,⟨z,hzz,_,⟨w,hw,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := vals
  apply Nat.pos_of_ne_zero
  intro eq
  simp only [Circuit.word] at eq
  have ex : x = 0 := Fin.ext (show x.val = 0 by omega)
  have ey : y = 0 := Fin.ext (show y.val = 0 by omega)
  have ez : z = 0 := Fin.ext (show z.val = 0 by omega)
  have ew : w = 0 := Fin.ext (show w.val = 0 by omega)
  subst x y z w
  obtain ⟨⟨_,first,second⟩,-⟩ := on_zero (on_zero (on_zero (on_zero h hx) hy) hzz) hw
  change zero.read mem s = _ at second
  have bad : (1 : Felt) = 0 := Option.some.inj (ho.symm.trans (first.trans (second.symm.trans hz)))
  exact (by decide : (1 : Felt) ≠ 0) bad

/-- The initial triple read, zero output and the six newly written
range-check cells. The temporary at index five is the hint pointer. -/
def first (rc table count index base zero : CellRef) : Checks :=
  [times (tmp 0) index (.imm 3),
   plus (tmp 1) table (.deref (tmp 0)),
   atPtr zero (tmp 1) 2,
   atPtr (tmp 2) (tmp 1) 1 true,
   atPtr (tmp 3) (tmp 1) 0 true,
   diff (tmp 4) rc (.deref base),
   atPtr zero rc 0, atPtr zero rc 1, atPtr zero rc 2, atPtr zero rc 3,
   atPtr (tmp 3) (tmp 5) 0 true,
   atPtr (tmp 2) (tmp 5) 1,
   atPtr (tmp 4) (tmp 5) 2,
   atPtr index rc 4,
   diff (tmp 6) count (.deref index),
   atPtr (tmp 6) rc 5]

theorem first_records {rc table count index base zero : CellRef} {r p n i v : Felt}
    (total : ∀ a, (mem a).isSome) (hr : rc.read mem s = some r)
    (hp : table.read mem s = some p) (hn : count.read mem s = some n)
    (hi : index.read mem s = some i) (hv : base.read mem s = some v)
    (hz : zero.read mem s = some 0)
    (h : (first rc table count index base zero).Holds mem s) :
    ∃ a b ptr, (tmp 3).read mem s = some a ∧ (tmp 5).read mem s = some ptr ∧
      Heap.Cells mem (p + i*Felt.ofInt 3).val [a,b,0] ∧
      Heap.Cells mem r.val [0,0,0,0,i,n-i] ∧ Heap.Cells mem ptr.val [a,b,r-v] := by
  obtain ⟨stride,add,goal,mid,left,sub,z₀,z₁,z₂,z₃,x,y,z,idx,diff,last,-⟩ := h
  obtain ⟨a,ha⟩ := read_tmp s 3 total
  obtain ⟨b,hb⟩ := read_tmp s 2 total
  obtain ⟨ptr,hptr⟩ := read_tmp s 5 total
  have gate := read_plus add hp (read_times stride hi rfl)
  exact ⟨a,b,ptr,ha,hptr,
    ⟨read_atPtr left gate ha, read_atPtr mid gate hb, read_atPtr goal gate hz, trivial⟩,
    ⟨read_atPtr z₀ hr hz, read_atPtr z₁ hr hz, read_atPtr z₂ hr hz, read_atPtr z₃ hr hz,
      read_atPtr idx hr hi, read_atPtr last hr (read_diff diff hn hi), trivial⟩,
    read_atPtr x hptr ha, read_atPtr y hptr hb, read_atPtr z hptr (read_diff sub hr hv), trivial⟩

end CircuitFailure

open CircuitFailure

/-- Verify a failed inverse. The extra MulMod record uses the original
modulus, the same values segment and the constrained three-word payload. -/
def circuitFailureImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref rc], rm, [.deref table,.deref count,.deref index,.deref base,
        .deref a,.deref b,.deref c,.deref d], [.deref zero], [.deref one]] => do
    let (mul,k) ← rm.asBuffer
    if k + 7 ≤ 2^15 then
      let checks := first rc table count index base zero ++
        (writeCells mul k false [a,b,c,d,base,tmp 5,one] ++
          (plus (tmp 7) base (.deref (tmp 3)) :: readFour (tmp 7) 8))
      let block := Flow.seq (Flow.checks 0 checks) (requireNonzero zero one)
      block.build [advance rc 0 6, advance mul k 7,
        fourRefs 8 ++ [.deref a,.deref b,.deref c,.deref d]] none 0
    else none
  | _ => none

set_option maxHeartbeats 800000 in
theorem circuitFailureImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : circuitFailureImpl ins = some c) : c.ImplementsH Circuit.failure ins := by
  unfold circuitFailureImpl at h
  split at h
  case h_2 => cases h
  rename_i rc rm table count index base a b c d zero one
  obtain ⟨⟨mul,k⟩, hm, code⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at code
  split at code
  case isFalse => cases code
  rename_i bound
  apply Flow.sound code
  intro mem s vs e run
  obtain ⟨r,_,hr,h₁,rfl⟩ := inputCell (c := rc) rfl e.inputs
  obtain ⟨pm,_,hpm,h₂,rfl⟩ := inputBuffer hm h₁
  obtain ⟨p,n,i,v,x,y,z,w,_,hp,hn,hi,hv,hx,hy,hz,hw,h₃,rfl⟩ := readToken h₂
  obtain ⟨o,_,ho,h₄,rfl⟩ := inputCell (c := zero) rfl h₃
  obtain ⟨u,_,hu,done,rfl⟩ := inputCell (c := one) rfl h₄
  cases done
  have typed := e.typed
  change some [o] = some [0] ∧ some [u] = some [1] at typed
  cases typed.1
  cases typed.2
  obtain ⟨pre,rest⟩ := Checks.holds_append run.1
  obtain ⟨mulRow,offset,reads⟩ := Checks.holds_append rest
  obtain ⟨a',b',ptr,ha,hptr,gate,rs,extra⟩ :=
    first_records e.total hr hp hn hi hv ho pre
  obtain ⟨xs,len,out,cells⟩ := readFour_sound (read_plus offset hv ha) e.total reads
  let f : Circuit.Failure := ⟨r,pm + Felt.ofInt k,p,n,i,v,[x,y,z,w]⟩
  have records : f.records mem a' b' ptr xs := by
    refine ⟨gate,rs,extra,⟨pm,k,bound,rfl,cells_of_writes hpm ?_ mulRow⟩,cells,len,
      positive ho hu run.2 out⟩
    simp [f,hx,hy,hz,hw,hv,hptr,hu]
  have nr := eval_advance 0 6 hr
  rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero] at nr
  refine ⟨f.outputs (xs ++ f.m), evalRefs_cons.mpr ⟨_,_,nr,
    evalRefs_cons.mpr ⟨_,_,eval_advance k 7 hpm,evalRefs_cons.mpr ⟨_,_,?_,rfl,rfl⟩,rfl⟩,rfl⟩,
    rfl,f,a',b',ptr,xs,rfl,rfl,records,rfl⟩
  unfold RefExpr.eval at out ⊢
  simp [List.mapM_append, out, CellExpr.eval, hx, hy, hz, hw, f]

end HairyCairoSpec.Refine
