import HairyCairoSpec.Refine.Libfuncs.Curve

/-! # EC accumulator updates and finalization

Both paths use the same secant equations. Updating the state refuses
equal x coordinates by an impossible assertion. Finalization subtracts
the point saved at initialization and handles equality separately.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

variable {ins : List RefExpr} {mem : Memory} {s : Registers} {c : Compiled} {T : Int}

/-- Compute the slope by a reversed product assertion. The two final
outputs are allocated after the slope and its four auxiliaries. -/
def secantChecks (x y u num den : CellRef) (d : Nat) : Checks :=
  [times num (tmp d) (.deref den),
   times (tmp (d+1)) (tmp d) (.deref (tmp d)),
   plus (tmp (d+2)) x (.deref u),
   diff (tmp (d+5)) (tmp (d+1)) (.deref (tmp (d+2))),
   diff (tmp (d+3)) x (.deref (tmp (d+5))),
   times (tmp (d+4)) (tmp d) (.deref (tmp (d+3))),
   diff (tmp (d+6)) (tmp (d+4)) (.deref y)]

theorem secantChecks_sound {cx cy cu num den : CellRef} {d : Nat} {x y u v : Felt}
    (total : ∀ a, (mem a).isSome) (first : Curve.On x y) (second : Curve.On u v)
    (hx : cx.read mem s = some x) (hy : cy.read mem s = some y)
    (hu : cu.read mem s = some u) (hn : num.read mem s = some (y-v))
    (hd : den.read mem s = some (x-u)) (nz : x-u ≠ 0)
    (h : (secantChecks cx cy cu num den d).Holds mem s) :
    ∃ a b, (tmp (d+5)).read mem s = some a ∧ (tmp (d+6)).read mem s = some b ∧
      Curve.secant x y u v = some (a,b) ∧ Curve.On a b := by
  obtain ⟨m, hm⟩ := read_tmp s d total
  obtain ⟨divide, square, sum, xEq, gap, scale, yEq, -⟩ := h
  have slope := Option.some.inj ((read_times divide hm hd).symm.trans hn)
  have xOut := read_diff xEq (read_times square hm hm) (read_plus sum hx hu)
  have yOut := read_diff yEq (read_times scale hm (read_diff gap hx xOut)) hy
  exact ⟨_, _, xOut, yOut, CurveProof.secant_of_slope slope nz,
    CurveProof.secant_on first second slope nz⟩

/-- Check the denominator before continuing, with the impossible guard
on the zero path. Both arms leave the allocation pointer unchanged. -/
def ecDistinctX : Flow :=
  let dead := plus ⟨.fp, -1⟩ ⟨.fp, -1⟩ (.imm 1) false
  Flow.fork (tmp 0) 1 false (Flow.checks 1 [dead]) (Flow.checks 1 [])

theorem ecDistinctX_sound {z : Felt} (h : ecDistinctX.Holds mem s)
    (hz : (tmp 0).read mem s = some z) : z ≠ 0 := by
  rcases h with ⟨-, fail, -⟩ | ⟨w, hw, nz, -⟩
  · obtain ⟨q, hq, _⟩ := id fail
    have eq := Option.some.inj ((read_plus fail hq rfl).symm.trans hq)
    have bad : Felt.ofInt 1 = 0 := CairoPrime.add_cancel (z := q)
      (by rw [Fin.zero_add]; exact (by grind : Felt.ofInt 1 + q = q + Felt.ofInt 1).trans eq)
    exact False.elim ((by decide : Felt.ofInt 1 ≠ 0) bad)
  · cases hw.symm.trans hz
    exact nz

/-- Add an affine point to a state with the initial pointer carried through. -/
def ecAddImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref u, .deref v, .deref p], [.deref x, .deref y]] =>
    let start := Flow.checks 0 [diff (tmp 0) x (.deref u)]
    let rest := Flow.checks 1 (diff (tmp 1) y (.deref v) ::
      secantChecks x y u (tmp 1) (tmp 0) 2)
    (Flow.seq start (Flow.seq ecDistinctX rest)).build
      [[.deref (tmp 7), .deref (tmp 8), .deref p]] none 0
  | _ => none

theorem ecAddImpl_sound (h : ecAddImpl ins = some c) : c.Implements Curve.add ins := by
  unfold ecAddImpl at h
  split at h
  case h_2 => cases h
  rename_i cu cv cp cx cy
  apply Flow.sound (sem := fun _ => Curve.add) h
  intro mem s vs e run
  obtain ⟨u,v,p,_,hu,hv,hp,tail,rfl⟩ := inputTriple e.inputs
  obtain ⟨x,y,_,hx,hy,done,rfl⟩ :=
    inputPair (r := [.deref cx, .deref cy]) (a := cx) (b := cy) rfl tail
  cases done
  obtain ⟨_, _, _, _, _, he, second, first⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := he
  obtain ⟨⟨den,-⟩, distinct, num, checks⟩ := run
  have hd := read_diff den hx hu
  have hn := read_diff num hy hv
  have nz := ecDistinctX_sound distinct hd
  obtain ⟨a,b,ha,hb,eq,on⟩ :=
    secantChecks_sound e.total first second hx hy hu hn hd nz checks
  exact ⟨[[a,b,p]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, ha, hb, hp],
    rfl, u,v,p,x,y,a,b,rfl,rfl,fun same => nz (by rw [same, Fin.sub_self]), eq, on⟩

/-- Subtract the stored point, or return the identity when the points coincide. -/
def ecFinalizeImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x, .deref y, .deref p]] =>
    let a : Choice :=
      { start := [atPtr (tmp 0) p 0 true, atPtr (tmp 1) p 1 true, diff (tmp 2) x (.deref (tmp 0))]
        flag := tmp 2
        inc := false
        ok := ⟨plus (tmp 3) y (.deref (tmp 1)) :: secantChecks x y (tmp 0) (tmp 3) (tmp 2) 4,
          [[.deref (tmp 9), .deref (tmp 10)]]⟩
        fail := ⟨[⟨y, .deref (tmp 1), false⟩], []⟩ }
    a.build T
  | _ => none

theorem ecFinalizeImpl_sound (h : ecFinalizeImpl T ins = some c) :
    c.ImplementsH Curve.finalize ins := by
  unfold ecFinalizeImpl at h
  split at h
  case h_2 => cases h
  apply Choice.sound h
  intro mem s vs e checks flag hf
  obtain ⟨x,y,p,_,hx,hy,hp,done,rfl⟩ := inputTriple e.inputs
  cases done
  obtain ⟨_, _, _, u, v, he, first, saved, second⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨xCheck,yCheck,den,-⟩ := checks
  obtain ⟨u',hu⟩ := read_tmp s 0 e.total
  obtain ⟨v',hv⟩ := read_tmp s 1 e.total
  cases (read_atPtr xCheck hp hu).symm.trans saved.1
  cases (read_atPtr yCheck hp hv).symm.trans saved.2.1
  have hd := read_diff den hx hu
  cases hf.symm.trans hd
  constructor
  · intro nz ok
    have hn := read_plus ok.1 hy hv
    rw [show y + v = y - (0-v) by grind] at hn
    obtain ⟨a,b,ha,hb,eq,on⟩ :=
      secantChecks_sound e.total first (CurveProof.neg_on second) hx hy hu hn hd nz ok.2
    exact ⟨[[a,b]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, ha, hb],
      x,y,p,u,v,rfl,saved,Or.inl ⟨rfl,a,b,rfl,fun same => nz (by rw [same, Fin.sub_self]),eq,on⟩⟩
  · intro zero bad
    obtain ⟨z, hz, heq⟩ := bad.1
    have eq : x = u := by rw [← CairoPrime.sub_add x u, zero, Fin.zero_add]
    have eq' : y = v :=
      Option.some.inj ((hy.symm.trans hz).trans (heq.symm.trans hv))
    exact ⟨[], rfl, x,y,p,u,v,rfl,saved,Or.inr ⟨rfl,rfl,eq,eq'⟩⟩

end HairyCairoSpec.Refine
