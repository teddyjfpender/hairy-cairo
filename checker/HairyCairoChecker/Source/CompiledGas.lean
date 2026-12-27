import HairyCairoChecker.Source.Construct
import HairyCairoChecker.Source.Frame
import HairyCairoSpec.Source.GasBalance
import HairyCairoSpec.Source.Contract

/-! # Symbolic machine execution of both gas reads

One argument represents all 64-bit counters. The memory witness contains
the original five machine words, the input, both saved pointers and all
three result cells. The no-wrap proof uses the wider u128 observation
domain. The last transition executes the actual RET.
-/

namespace HairyCairoChecker.Source.CompiledGas

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Source HairyCairoSpec.Source.GasBalance V1

/-- The implicit gas parameter is the only input cell. -/
def gas (g : Input) := Felt.ofNat' g.val

/-- Input groups in Sierra parameter order. -/
def args (g : Input) : List Sierra.Value := [[gas g]]

/-- The preserved linear token and the two ordinary u128 observations. -/
def answer (g : Input) : List Sierra.Value := [[gas g],[gas g,Felt.ofNat' (g.val + reserve)]]

private def sourceRead (g : Input) (vs : List Sierra.Value) :=
  ∃ t a u, Reads g.val t a u ∧ vs = [[Felt.ofNat' t],[Felt.ofNat' a,Felt.ofNat' u]]

/-- The independent source law fixes both reads and the threaded token. -/
def model : Semantics ByteArray Input (List Sierra.Value) where
  admissible bytes := bytes = text
  possible _ g vs := sourceRead g vs
  honest _ g o := match o with
    | some vs => sourceRead g vs
    | none => False
  honest_possible h := h

theorem possible_iff {bytes : ByteArray} (g : Input) (vs : List Sierra.Value) :
    model.possible bytes g vs ↔ vs = answer g := by
  constructor
  · rintro ⟨t,a,u,reads,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (read_iff g ..).mp reads
    rfl
  · rintro rfl
    exact ⟨_,_,_,evaluates g,rfl⟩

theorem defined {bytes : ByteArray} (legal : bytes = text) : Defined model bytes :=
  ⟨⟨0⟩,legal,fun g => ⟨answer g,(possible_iff (bytes := bytes) _ _).mpr rfl⟩,fun _ h => h⟩

theorem gas_val (g : Input) : (gas g).val = g.val := by
  exact (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans g.isLt (by decide)))

theorem valid (g : Input) : TypedFlow.Cell.gas.ok (gas g) := by
  change (gas g).val < 2^64
  rw [gas_val]
  exact g.isLt

theorem distinct (x y : Input) (h : (args x).flatten = (args y).flatten) : x = y := by
  have same : gas x = gas y := List.cons.inj h |>.1
  exact Fin.ext ((gas_val x).symm.trans ((congrArg Fin.val same).trans (gas_val y)))

/-- Normalization is exact even when the sum exceeds 64 bits. -/
theorem unspent (g : Input) :
    gas g + Felt.ofNat' reserve = Felt.ofNat' (g.val + reserve) ∧
    (Felt.ofNat' (g.val + reserve)).val = g.val + reserve := by
  have noWrap := (TypedFlow.gas_read (valid g) (show reserve + 2^64 ≤ 2^128 by decide)).1
  rw [gas_val] at noWrap
  have small : g.val + reserve < PRIME := Nat.lt_trans (bounded g).2.2 (by decide)
  have exactValue := (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt small)
  exact ⟨Fin.ext (noWrap.trans exactValue.symm),exactValue⟩

private def push : Instr := ⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.fp,-3⟩),true⟩

private def add : Instr := ⟨.assertEq ⟨.ap,0⟩ (.binOp .add ⟨.fp,-3⟩ (.imm reserve)),true⟩

/-- Canonical signed machine words, including the immediate and RET. -/
def words := wordsOf [push,push,add,retInstr]

private def first : Registers := ⟨1,9,9⟩

/-- Registers immediately before the top-level return. -/
def final : Registers := ⟨5,12,9⟩

private def cell (ws : List Int) (g : Input) (i : Nat) : Felt :=
  if i ≤ 5 then Felt.ofInt ((0::ws)[i]?.getD 0)
  else ([gas g,12,12,gas g,gas g,Felt.ofNat' (g.val + reserve)])[i-6]?.getD 0

/-- Read the actual bytecode from the parsed image. -/
def image (c : V1.Casm) (g : Input) : Array Felt :=
  Array.ofFn fun i : Fin final.ap => cell c.bytecode.toList g i.val

private def mem (g : Input) : Memory := fun i => some (if i < final.ap then cell words g i else 0)

private abbrev live (s : Registers) : Prop := 1 ≤ s.pc ∧ s.pc < 5 ∧ s.ap ≤ final.ap

private theorem trace (g : Input) : RunS (mem g) live 3 first final := by
  derive_casm [push,push,add,retInstr] using exact congrArg some (unspent g).1

private theorem ret (g : Input) : Step (mem g) final (V1.Automatic.exit final) := by
  derive_ret [push,push,add,retInstr]

/-- Only the fifth word is a return at program base one. No range
check assumptions are available to the three storage instructions. -/
def ready (A : Annot) : Bool :=
  A.n == 6 && A.pcOf A.n == 5 &&
    ((List.range 6).all fun pc => V1.Automatic.atReturn A pc == (pc == 5)) &&
    (List.range A.n).all fun i =>
      (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)

private theorem path {A : Annot} (ok : ready A) (g : Input) :
    V1.Automatic.Path A (mem g) first.fp 3 first final := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨-, len⟩, rets⟩, ranges⟩ := ok
  have retPc : ∀ pc, pc ≤ 5 → (A.RetPc 1 pc ↔ pc = 5) := fun pc hp =>
    (retPc_iff rets (by omega)).trans beq_iff_eq
  refine path_of (trace g) (fun u ⟨lo, hi, top⟩ => ⟨lo, by omega, top, fun h => ?_⟩)
    ((retPc _ (by decide)).mpr rfl) rfl (by decide) fun _ _ _ _ _ => all_unranged ranges
  exact Nat.ne_of_lt hi ((retPc _ (Nat.le_of_lt hi)).mp h.1)

private theorem body {A : Annot} (ok : ready A) (g : Input) :
    Frame A (mem g) words 3 first final (args g).flatten (answer g).flatten := by
  refine ⟨path ok g, loaded_code fun i hi => ?_, rfl, rfl, loaded_ret rfl, rfl, rfl, ret g⟩
  have hi : i ≤ 5 := hi
  have low : i < final.ap := Nat.lt_of_le_of_lt hi (by decide)
  simp only [mem, cell, hi, low, ite_true]

/-- Exact entry, code, call frame, and return shape. -/
structure Layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) where
  /-- The only original Sierra function. -/
  main : SFunc
  /-- No additional entry may escape the proof. -/
  funcs : p.funcs = [main]
  /-- Both instruction coordinates are zero. -/
  entry : main.entry = 0 ∧ t.entries = [some 0]
  /-- Check signed words before field reduction. -/
  code : c.bytecode.toList = words ∧ c.hints = []
  /-- Exact returns and no hidden range-check assumption. -/
  annotations : ready (annotOf p c t md r.envs)
  /-- The whole available-gas domain is admitted. -/
  domain : V1.Automatic.inputDomains p main = some [TypedFlow.scalar .gas]
  /-- Preserve both value groups in the ABI. -/
  shape : (V1.Automatic.outputDomains p main).map (·.map (·.cells.length)) = some [1,2]

/-- Recover the sealed layout for this parsed artifact. -/
def layout (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) :
    Except String (Layout p c t md r) := do
  match fns : p.funcs with
  | [f] =>
    if loc : f.entry = 0 ∧ t.entries = [some 0] then
      if bytes : c.bytecode.toList = words ∧ c.hints = [] then
        if annot : ready (annotOf p c t md r.envs) then
          if domain : V1.Automatic.inputDomains p f = some [TypedFlow.scalar .gas] then
            if outs : (V1.Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,2] then
              return ⟨f,fns,loc,bytes,annot,domain,outs⟩
            else throw "gas result grouping"
          else throw "gas input type"
        else throw "return location or range check"
      else throw "gas machine words or hints"
    else throw "gas entry"
  | _ => throw "expected exactly one gas entry"

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {r : Report}

/-- Every typed input corresponds to one legal source counter and vice versa. -/
theorem Layout.admissible (l : Layout p c t md r) (xs : List Sierra.Value) :
    V1.Automatic.Admissible p l.main xs ↔ ∃ g : Input, xs = args g := by
  constructor
  · rintro ⟨ts,domain,typed⟩
    rw [l.domain,Option.some.injEq] at domain
    subst ts
    obtain ⟨x,_,rfl,ok,rest⟩ := TypedFlow.takeCell typed
    cases rest
    let g : Input := ⟨x.val,ok⟩
    have eq : gas g = x := Fin.ext (gas_val g)
    exact ⟨g,by rw [args,eq]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,l.domain,.cons (.cons (valid g) .nil) .nil⟩

/-- The actual compiler artifact, quantified over all gas inputs.
Construct the machine witness first and use typed stack correspondence
to obtain its deterministic Sierra evaluation. -/
theorem Layout.execution (l : Layout p c t md r) (ok : V1.Automatic.check p c t md = .ok r)
    (g : Input) :
    V1.Automatic.Execution p c t md l.main (args g) (image c g) 3 (answer g) r 0 final := by
  have entry : (l.main,some 0) ∈ p.funcs.zip t.entries := by rw [l.funcs,l.entry.2]; simp
  have len : c.bytecode.size = 5 := by rw [← Array.length_toList, l.code.1]; rfl
  have start : V1.Automatic.start c 0 (args g) = first := by
    unfold V1.Automatic.start
    rw [len]
    rfl
  have same : V1.Automatic.memoryAt (image c g) = mem g := by
    unfold image mem
    rw [l.code.1, memoryAt_ofFn _ (cell words g)]
  have frame := body l.annotations g
  rw [← same, ← start, ← l.code.1] at frame
  have bound : 1 + c.bytecode.size < 2^64 := by rw [len]; decide
  exact frame.execution entry bound ok
    (frame.evaluated entry bound ok ((l.admissible _).mpr ⟨g,rfl⟩) l.shape)

/-- A concrete four-step VM run including RET, and an independent
integer-law interpretation of its complete return stack. -/
theorem Layout.total (l : Layout p c t md r) (ok : V1.Automatic.check p c t md = .ok r)
    (g : Input) :
    let m := V1.Automatic.memoryAt (image c g)
    let s := V1.Automatic.start c 0 (args g)
    Casm.Run m 4 s (V1.Automatic.exit final) ∧
      ∃ token a u, ((stackRef 3).eval m final).map (·.map Fin.val) = some [token,a,u] ∧
        Reads g.val token a u := by
  intro m s
  have e := l.execution ok g
  refine ⟨V1.Automatic.finish e.stepsToReturn e.last,_,_,_,?_,evaluates g⟩
  unfold m
  rw [show (stackRef 3).eval _ _ = _ from e.result]
  simp only [answer,List.flatten_cons,List.flatten_nil,List.append_nil,List.nil_append,List.cons_append,
    Option.map_some,List.map_cons,List.map_nil,gas_val,(unspent g).2]
  rfl

end HairyCairoChecker.Source.CompiledGas
