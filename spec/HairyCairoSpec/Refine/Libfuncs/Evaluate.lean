import HairyCairoSpec.Refine.Libfuncs.Modulus
import HairyCairoSpec.Sierra.Libfuncs.Evaluate

/-! # Evaluation of modular circuits

The EvalCircuit hint runs immediately before the seventh MulMod cell
is loaded. The relation exposes that actual count, including when the
hint failed to finish the circuit. The external contract only enters
the separate arithmetic theorem Circuit.evaluated.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Addition records are omitted for circuits with zero addition gates. -/
def circuitAdds (l : Circuit.Layout) (add : CellRef) (k : Nat) (xs : List CellRef) : Checks :=
  if 0 < l.adds.length then writeCells add k false xs else []

/-- Emit the evaluator at the actual AddMod and MulMod buffers. A
dynamic advance of MulMod requires a plain dereference. -/
def circuitEvalImpl (l : Circuit.Layout) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, [.deref mul], [.deref ao,.deref na,.deref mo,.deref nm], [.deref last],
      [.deref a,.deref b,.deref c,.deref d], [.deref zero], [.deref one]] => do
    let (add,k) ← ra.asBuffer
    if k + 7 ≤ 2^15 then
      let vs := tmp 0
      let actual := tmp 1
      let used := tmp 2
      let left := tmp 3
      let checks := diff vs last (.imm l.inputEnd) ::
        (writeCells vs 0 false [one,zero,zero,zero] ++
        (circuitAdds l add k [a,b,c,d,vs,ao,na] ++
        (writeCells mul 0 false [a,b,c,d,vs,mo] ++
        [atPtr actual mul 6 true, times used actual (.imm 7), diff left nm (.deref actual)])))
      let next := advance add k (7*l.adds.length)
      let tail : RefExpr := [.binOp .add mul (.deref used)]
      let out : RefExpr := [.deref vs,.deref a,.deref b,.deref c,.deref d]
      Test.build ⟨checks, left, [next, tail, out],
        [next, tail, out ++ [.deref actual],
          [.deref mo,.deref nm,.deref actual] ++ out]⟩ T
    else none
  | _ => none

theorem circuitEvalImpl_sound {ins : List RefExpr} {l : Circuit.Layout} {T : Int} {c : Compiled}
    (h : circuitEvalImpl l T ins = some c) : c.ImplementsH (Circuit.evaluate l) ins := by
  unfold circuitEvalImpl at h
  split at h
  case h_2 => cases h
  rename_i ra mul ao na mo nm last a b c d zero one
  obtain ⟨⟨add,k⟩, hr, code⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at code
  split at code
  case isFalse => cases code
  rename_i bound
  apply Test.sound code
  intro mem s vs e checks flag hf
  obtain ⟨pa,_,hpa,h₁,rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨pm,_,hpm,h₂,rfl⟩ := inputCell (c := mul) rfl h₁
  obtain ⟨p,n,q,m,_,hp,hn,hq,hm,h₃,rfl⟩ := inputFour h₂
  obtain ⟨limit,_,hl,h₄,rfl⟩ := inputCell (c := last) rfl h₃
  obtain ⟨x,y,z,w,_,hx,hy,hz,hw,h₅,rfl⟩ := inputFour h₄
  obtain ⟨o,_,ho,h₆,rfl⟩ := inputCell (c := zero) rfl h₅
  obtain ⟨i,_,hi,done,rfl⟩ := inputCell (c := one) rfl h₆
  cases done
  have typed := e.typed
  change some [o] = some [0] ∧ some [i] = some [1] at typed
  cases typed.1
  cases typed.2
  let entry : Circuit.Query := ⟨pa + Felt.ofInt k, pm, p, n, q, m, limit, [x,y,z,w]⟩
  obtain ⟨idCells, rest⟩ := Checks.holds_append checks.2
  obtain ⟨addRecord, tail⟩ := Checks.holds_append rest
  obtain ⟨mulRecord, count, stride, missing, -⟩ := Checks.holds_append tail
  have ptr := read_diff checks.1 hl rfl
  rw [Felt.ofInt_natCast] at ptr
  change (tmp 0).read mem s = some (entry.base l) at ptr
  obtain ⟨actual, actualRead⟩ := read_tmp s 1 e.total
  have used := read_times stride actualRead rfl
  have gap := Option.some.inj (hf.symm.trans (read_diff missing hm actualRead))
  subst flag
  have records : entry.records l mem actual := by
    refine ⟨cells_of_writes (k := 0) ptr (by simp [hi,ho]) idCells, ?_, ?_⟩
    · intro positive
      rw [circuitAdds, ite_eq_left positive] at addRecord
      refine ⟨pa,k,bound,rfl,cells_of_writes hpa ?_ addRecord⟩
      simp [entry, hx, hy, hz, hw, ptr, hp, hn]
    · refine ⟨pm,0,by change 0 + 7 ≤ 2^15; decide,by change pm = pm + Felt.ofInt 0; rw [show Felt.ofInt 0 = 0 by decide, Fin.add_zero], ?_⟩
      obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, -⟩ := mulRecord
      exact ⟨read_atPtr a₀ hpm hx, read_atPtr a₁ hpm hy, read_atPtr a₂ hpm hz,
        read_atPtr a₃ hpm hw, read_atPtr a₄ hpm ptr, read_atPtr a₅ hpm hq,
        read_atPtr count hpm actualRead, trivial⟩
  have next := eval_advance k (7*l.adds.length) hpa
  constructor
  · intro eq
    have same : actual = m := by grind
    subst actual
    refine ⟨entry.outputs l, evalRefs_cons.mpr ⟨_, _, next, ?_, rfl⟩, entry, rfl, rfl,
      Or.inl ⟨rfl,records,rfl⟩⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hpm, used, ptr, hx, hy, hz, hw, entry]
  · intro ne
    refine ⟨entry.failure l actual, evalRefs_cons.mpr ⟨_, _, next, ?_, rfl⟩, entry, rfl, rfl,
      Or.inr ⟨rfl,actual,fun he => ne (by change actual = m at he; rw [he, Fin.sub_self]),
        records,rfl⟩⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hpm, used, ptr,
      hx, hy, hz, hw, hq, hm, actualRead, Circuit.Query.token, entry]

end HairyCairoSpec.Refine
