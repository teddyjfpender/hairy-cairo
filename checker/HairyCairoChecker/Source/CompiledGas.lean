import HairyCairoChecker.SierraCasm.AutomaticRun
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

-- Full machine witnesses with fetch, decoding, addressing, operands,
-- the assertion and all three register updates.
local macro "vmStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion rfl rfl rfl)

private theorem trace (g : Input) : RunS (mem g) live 3 first final := by
  let x := gas g
  let z := Felt.ofNat' (g.val + reserve)
  refine .step (t := ⟨2,10,9⟩) (by decide) ?_ ?_
  · exact vmStep push at 9, 8, 6 with ⟨x,12,x,some x⟩ proving rfl
  refine .step (t := ⟨3,11,9⟩) (by decide) ?_ ?_
  · exact vmStep push at 10, 8, 6 with ⟨x,12,x,some x⟩ proving rfl
  refine .step (by decide) ?_ (.done _)
  exact vmStep add at 11, 6, 4 with ⟨z,x,300,some (x + Felt.ofNat' reserve)⟩
    proving (congrArg some (unspent g).1)

private theorem ret (g : Input) : Step (mem g) final (V1.Automatic.exit final) := by
  exact vmStep retInstr at 7, 8, 8 with ⟨12,12,12,some 12⟩ proving trivial

/-- Only the fifth word is a return at program base one. No range
check assumptions are available to the three storage instructions. -/
def ready (A : Annot) : Bool :=
  A.n == 6 && A.pcOf A.n == 5 &&
    ((List.range 6).all fun pc => V1.Automatic.atReturn A pc == (pc == 5)) &&
    (List.range A.n).all fun i =>
      (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)

private theorem prefix_bound {m : Memory} {P : Registers → Prop} {k : Nat} {s t : Registers}
    (h : RunS m live k s t) (stop : ¬ P t) (endAp : t.ap = final.ap) :
    ∀ i u, RunS m P i s u → u.ap ≤ final.ap := by
  induction h with
  | done =>
    intro i u r
    cases r with
    | done => exact Nat.le_of_eq endAp
    | step inside => exact (stop inside).elim
  | step inside hs _ ih =>
    intro i u r
    cases r with
    | done => exact inside.2.2
    | step _ next rest =>
      cases V1.Automatic.uniqueStep hs next
      exact ih stop endAp _ _ rest

private theorem path {A : Annot} (ok : ready A) (g : Input) :
    V1.Automatic.Path A (mem g) first.fp 3 first final := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨-, len⟩, rets⟩, ranges⟩ := ok
  have retPc : ∀ pc, pc ≤ 5 → (A.RetPc 1 pc ↔ pc = 5) := by
    intro pc hp
    have hit := List.all_eq_true.mp rets pc (List.mem_range.mpr (Nat.lt_succ_of_le hp))
    rw [← V1.Automatic.atReturn_iff]
    simp [beq_iff_eq.mp hit]
  have last : A.RetPc 1 final.pc := (retPc _ (by decide)).mpr rfl
  refine ⟨RunS.mono ?_ (trace g), last, rfl, ?_⟩
  · intro u hu
    exact ⟨.inl ⟨hu.1, by have := hu.2.1; omega⟩, fun h =>
      Nat.ne_of_lt hu.2.1 ((retPc _ (Nat.le_of_lt hu.2.1)).mp h.1)⟩
  intro i u hr
  have stop : ¬ A.Live (mem g) false 1 first.fp final := fun h => h.2 ⟨last,rfl⟩
  refine ⟨Nat.lt_of_le_of_lt (prefix_bound (trace g) stop rfl _ _ hr) (by decide),?_⟩
  intro j c _ hj hc ref off hb
  have noRC := List.all_eq_true.mp ranges j (List.mem_range.mpr hj)
  simp only [hc, Option.all_some, decide_eq_true_eq] at noRC
  rw [noRC.1] at hb
  contradiction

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
    funext i
    simp only [V1.Automatic.memoryAt, image, l.code.1, Array.getElem?_ofFn, mem]
    by_cases h : i < final.ap <;> simp only [h, ↓reduceDIte, ↓reduceIte] <;> rfl
  have loaded : Loaded (mem g) 1 c.bytecode.toList := by
    rw [l.code.1]
    intro i hi
    have count : words.length = 5 := rfl
    simp only [mem,cell,ite_eq_left (show 1 + i < final.ap by unfold final; simp; omega),
      ite_eq_left (show 1 + i ≤ 5 by omega)]
    rw [Nat.add_comm 1,List.getElem?_cons_succ,List.getElem?_eq_getElem hi]
    rfl
  have f := path l.annotations g
  have machine : V1.Automatic.Run p c t md r l.main (args g) (mem g) 1 first final :=
    ⟨⟨0,entry,rfl⟩,loaded,by rw [len]; decide,fun _ => rfl,rfl,rfl,f.ret,f.frame,false,3,f.steps,
      fun i u hr => (f.safe i u hr).1,fun i u j comp hr => (f.safe i u hr).2 j comp⟩
  have result : (stackRef 3).eval (mem g) final = some (answer g).flatten := rfl
  have admitted := (l.admissible _).mpr ⟨g,rfl⟩
  have value := (V1.Automatic.evaluate_iff_stack (vs := answer g) ok admitted machine l.shape).mpr result
  have atRet : Loaded (mem g) final.pc retInstr.words := by
    intro i hi
    have hi' : i < 1 := hi
    have : i = 0 := by omega
    subst i
    rfl
  refine ⟨ok,value,entry,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same,start]
    exact machine
  · rw [same,start]
    exact f.steps
  · rw [same]
    exact result
  · rw [same]
    exact atRet
  · rw [same]; rfl
  · rw [same]; rfl
  · rw [same]
    exact ret g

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
