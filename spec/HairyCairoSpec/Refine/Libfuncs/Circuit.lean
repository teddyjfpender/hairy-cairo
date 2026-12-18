import HairyCairoSpec.Refine.Libfuncs.Limbs
import HairyCairoSpec.Refine.Libfuncs.Static
import HairyCairoSpec.Sierra.Libfuncs.Circuit

/-! # Arithmetic circuit buffer and descriptor refinements -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra ReturnCall

variable {ins : List RefExpr} {mem : Memory} {s : Registers} {c : Compiled} {T : Int}
  {l : Circuit.Layout}

/-- The accumulator and next RangeCheck96 pointer are static offsets
of the same input reference. This takes no VM instructions. -/
def circuitInitImpl (l : Circuit.Layout) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (p,k) ← r.asBuffer
    linear [] [advance p k l.cells, advance p k 4 ++ advance p k l.inputEnd]
  | _ => none

theorem circuitInitImpl_sound (h : circuitInitImpl l ins = some c) :
    c.Implements (Circuit.init l) ins := by
  unfold circuitInitImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨p,k⟩, hr, code⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => Circuit.init l) code
  intro mem s vs e _
  obtain ⟨base, _, hp, done, rfl⟩ := inputBuffer hr e.inputs
  cases done
  let start := base + Felt.ofInt k
  refine ⟨[[start + Felt.ofNat' l.cells], [start + Felt.ofNat' 4, start + Felt.ofNat' l.inputEnd]],
    evalRefs_cons.mpr ⟨_, _, eval_advance _ _ hp, evalRefs_cons.mpr ⟨_, _, ?_, rfl, rfl⟩, rfl⟩,
    rfl, start, rfl, rfl⟩
  have ha := eval_advance k 4 hp
  have hb := eval_advance k l.inputEnd hp
  unfold RefExpr.eval at ha hb ⊢
  simp [List.mapM_append, ha, hb, start]

/-- Commit the four supplied limbs to the buffer. -/
def circuitInputImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[start, .deref limit], r] => do
    let (p,k) ← RefExpr.asBuffer [start]
    let cells ← r.derefCells
    if cells.length = 4 ∧ k + 4 ≤ 2^15 then
      let qs := writeCells p k false cells ++
        [plus (tmp 0) p (.imm (k+4 : Nat)), diff (tmp 1) limit (.deref (tmp 0))]
      Test.build ⟨qs, tmp 1, [[.deref limit]], [[.deref (tmp 0), .deref limit]]⟩ T
    else none
  | _ => none

theorem circuitInputImpl_sound (h : circuitInputImpl T ins = some c) :
    c.ImplementsH Circuit.input ins := by
  unfold circuitInputImpl at h
  split at h
  case h_2 => cases h
  rename_i es cl r
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p,k⟩, hr, cells, hc, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i ok
  apply Test.sound h
  intro mem s vs e checks flag hf
  obtain ⟨pair,_,hpair,tail,rfl⟩ := evalRefs_cons.mp e.inputs
  obtain ⟨xs,_,hv,done,rfl⟩ := evalRefs_cons.mp tail
  cases done
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hpair
  obtain ⟨start, hs, _, ⟨limit, hl, _, rfl, rfl⟩, rfl⟩ := hpair
  change es.eval mem s = some start at hs
  have startRef : RefExpr.eval mem s [es] = some [start] := by simp [RefExpr.eval, hs]
  obtain ⟨base, hp, eq⟩ := RefExpr.eval_asBuffer hr startRef
  cases eq
  obtain ⟨writes, add, sub, -⟩ := Checks.holds_append checks
  have hlen := (derefCells_eval hc hv).trans ok.1
  have recorded : Circuit.Region mem (base + Felt.ofInt k) xs :=
    ⟨base, k, by rw [hlen]; exact ok.2, rfl, cells_of_writes hp (derefCells_read hc hv) writes⟩
  have next := read_plus add hp rfl
  rw [Felt.ofInt_add_nat, ← Felt.add_assoc'] at next
  have d := Option.some.inj (hf.symm.trans (read_diff sub hl next))
  subst flag
  constructor
  · intro eq
    exact ⟨[[limit]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, hl],
      _, limit, xs, rfl, hlen, recorded, Or.inl ⟨rfl, by grind, rfl⟩⟩
  · intro ne
    exact ⟨[[base + Felt.ofInt k + Felt.ofNat' 4, limit]],
      by simp [evalRefs, RefExpr.eval, CellExpr.eval, hl, next],
      _, limit, xs, rfl, hlen, recorded, Or.inr ⟨rfl, fun he => ne (by rw [he, Fin.sub_self]), rfl⟩⟩

/-- A circuit descriptor starts with the address just after the RET.
The second address follows the addition triples. -/
def circuitDescImpl (delta : Nat) (l : Circuit.Layout) (ins : List RefExpr) : Option Compiled := do
  guard ins.isEmpty
  let tail ← linear [pricePointer delta, ⟨tmp 1, .imm l.adds.length, true⟩,
    plus (tmp 2) (tmp 0) (.imm (3*l.adds.length : Nat)), ⟨tmp 3, .imm l.muls.length, true⟩]
    [[.deref (tmp 0), .deref (tmp 1), .deref (tmp 2), .deref (tmp 3)]]
  ReturnCall.build delta none tail

theorem circuitDescImpl_sound {delta : Nat} (h : circuitDescImpl delta l ins = some c) :
    c.WithRet delta (Circuit.descriptor l).atRun ins (.constant 0 l.words) := by
  unfold circuitDescImpl at h
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, tail, wrap⟩ := Option.bind_eq_some_iff.mp rest
  apply ReturnCall.contextual wrap
  intro s _ _ mem v t m vs _ data hs run exit
  apply linear_at tail hs run exit
  intro e checks
  obtain ⟨_, rfl, typed⟩ := e.typed
  subst typed
  obtain ⟨ptr, na, mo, nm, -⟩ := checks
  have p := read_pricePointer (saved_inputs e.inputs).2.1 ptr
  have a := read_imm na
  have b := read_plus mo p rfl
  have d := read_imm nm
  simp only [Felt.ofInt_natCast] at a b d
  obtain ⟨bounded, payload⟩ := data
  let addr := s.pc + delta + 1
  refine ⟨[l.header (Felt.ofNat' addr)], ?_, rfl, rfl, _, rfl, ?_⟩
  · simp [Circuit.Layout.header, evalRefs, RefExpr.eval, CellExpr.eval, p, a, b, d, addr]
  · rw [Felt.val_ofNat', Nat.mod_eq_of_lt (show addr < PRIME by unfold addr; rw [PRIME_eq]; omega)]
    exact loaded_cells payload

/-- Four loads relative to a value pointer. The shared failure verifier
also reads the nullifier with this block. -/
def readFour (ptr : CellRef) (d : Nat) : Checks :=
  [atPtr (tmp d) ptr 0 true, atPtr (tmp (d+1)) ptr 1 true,
    atPtr (tmp (d+2)) ptr 2 true, atPtr (tmp (d+3)) ptr 3 true]

/-- The read limbs in original order. -/
def fourRefs (d : Nat) : RefExpr :=
  [.deref (tmp d), .deref (tmp (d+1)), .deref (tmp (d+2)), .deref (tmp (d+3))]

theorem readFour_sound {ptr : CellRef} {d : Nat} {p : Felt} (hp : ptr.read mem s = some p)
    (total : ∀ a, (mem a).isSome) (checks : (readFour ptr d).Holds mem s) :
    ∃ xs : Value, xs.length = 4 ∧ (fourRefs d).eval mem s = some xs ∧
      Heap.Cells mem p.val xs := by
  obtain ⟨a,ha⟩ := read_tmp s d total
  obtain ⟨b,hb⟩ := read_tmp s (d+1) total
  obtain ⟨c,hc⟩ := read_tmp s (d+2) total
  obtain ⟨e,he⟩ := read_tmp s (d+3) total
  obtain ⟨q₀, q₁, q₂, q₃, -⟩ := checks
  exact ⟨[a,b,c,e], rfl, by simp [fourRefs, RefExpr.eval, CellExpr.eval, ha, hb, hc, he],
    read_atPtr q₀ hp ha, read_atPtr q₁ hp hb, read_atPtr q₂ hp hc, read_atPtr q₃ hp he, trivial⟩

/-- Compute the gate address from its declaration and return the
corresponding four-cell value with its exact comparison token. -/
def circuitOutputImpl (offset : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [(.deref p) :: m] =>
    if m.length = 4 ∧ (RefExpr.derefCells m).isSome then
      linear (plus (tmp 0) p (.imm offset) :: readFour (tmp 0) 1)
        [fourRefs 1, fourRefs 1 ++ m]
    else none
  | _ => none

theorem circuitOutputImpl_sound {offset : Nat} (h : circuitOutputImpl offset ins = some c) :
    c.ImplementsH (Circuit.output offset) ins := by
  unfold circuitOutputImpl at h
  split at h
  case h_2 => cases h
  rename_i cp cm
  split at h
  case isFalse => cases h
  rename_i valid
  apply linear_sound h
  intro mem s vs e checks
  obtain ⟨v,_,hv,done,rfl⟩ := evalRefs_cons.mp e.inputs
  cases done
  simp only [RefExpr.eval, List.mapM_cons, CellExpr.eval, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
  obtain ⟨p,hp,m,hm,rfl⟩ := hv
  have ptr := read_plus checks.1 hp rfl
  rw [Felt.ofInt_natCast] at ptr
  obtain ⟨xs, len, out, cells⟩ := readFour_sound ptr e.total checks.2
  refine ⟨[xs, xs ++ m], evalRefs_cons.mpr ⟨_, _, out,
    evalRefs_cons.mpr ⟨_, _, ?_, rfl, rfl⟩, rfl⟩, rfl, p, m, xs, rfl,
    (mapM_length hm).trans valid.1, len, rfl, cells⟩
  unfold RefExpr.eval at out ⊢
  simp [List.mapM_append, out, hm]

end HairyCairoSpec.Refine
