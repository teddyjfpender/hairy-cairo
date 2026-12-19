import HairyCairoChecker.Source.ConversionFrames

/-! # A symbolic VM execution of the complete open narrow helper

All three local proofs run on the same memory. Each join consumes
seven steps and five stack cells on either outcome. The range check
and final result for each lane use the same operand and witness.
-/

namespace HairyCairoChecker.Source.CompiledConversions

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Conversions V1 ConversionFrames

private def frame (x : Felt) (a b c : Lane) : List Felt :=
  [147,x,137,137] ++ child x a b c ++ List.replicate 10 0 ++ [a.check,b.check,c.check]

private def mem (x : Felt) (a b c : Lane) : Memory := fun i =>
  if i ≤ 109 then some (Felt.ofInt ((0 :: words)[i]?.getD 0))
  else some ((frame x a b c)[i-110]?.getD 0)

private theorem same {c : V1.Casm} (code : c.bytecode.toList = words) (x : Word) :
    Automatic.memoryAt (image c (.helper x)) =
      mem (field x) (lane (2^8) x) (lane (2^32) x) (lane (2^64) x) := by
  funext i
  have length : words.length = 109 := rfl
  have stackAt : stack (.helper x) =
      frame (field x) (lane (2^8) x) (lane (2^32) x) (lane (2^64) x) := rfl
  simp only [Automatic.memoryAt,image,code,List.getElem?_toArray,stackAt,mem]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.getElem?_cons_succ]
    by_cases h : i < words.length
    · rw [List.getElem?_append_left (by simpa),List.getElem?_map,ite_eq_left (by omega),
        List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map,length,ite_eq_right (by omega)]
      rfl

private inductive Stage where
  | byte
  | small
  | wide

private def Stage.dst : Stage → Nat
  | .byte => 2^8
  | .small => 2^32
  | .wide => 2^64

private def Stage.state (j : Stage) (k n : Nat) : Registers :=
  match j with
  | .byte => ⟨1+k,114+n,114⟩
  | .small => ⟨24+k,119+n,114⟩
  | .wide => ⟨47+k,124+n,114⟩

private def Stage.memory (j : Stage) (x : Felt) (v other last : Lane) : Memory :=
  match j with
  | .byte => mem x v other last
  | .small => mem x other v last
  | .wide => mem x other last v

private def Stage.here : Stage → Felt
  | .byte => 147
  | .small => 148
  | .wide => 149

private def Stage.source : Stage → CellRef
  | .byte => ⟨.fp,-4⟩
  | _ => ⟨.ap,-5⟩

private def Stage.cursor : Stage → Nat
  | .byte => 110
  | .small => 116
  | .wide => 121

private def test : Instr := ⟨.jnz (.imm 7) ⟨.ap,0⟩,true⟩
private def checkCell (j : Stage) : Instr :=
  ⟨.assertEq ⟨.ap,-1⟩ (.doubleDeref j.source 0),false⟩
private def advance (j : Stage) := push (.binOp .add j.source (.imm 1))
private def jump (n : Int) : Instr := ⟨.jump (.imm n) true,false⟩
private def shift (j : Stage) := Felt.ofInt (2^128 - (j.dst : Int))
private def bias (j : Stage) := push (.binOp .add ⟨.fp,-3⟩ (.imm (2^128 - (j.dst : Int))))
private def difference (j : Stage) : Instr :=
  ⟨.assertEq ⟨.fp,-3⟩ (.binOp .add ⟨.ap,0⟩ (.imm j.dst)),true⟩

private abbrev live := body.live final.ap

-- Supply the instruction, operand addresses and three read values.
-- The kernel unfolds the selected frame at each of the three actual sites.
local macro "vmAt " j:ident " here " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : tactic =>
  `(tactic| (
    refine Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $assertion ?_ ?_ ?_
    all_goals cases ($j) <;> first | rfl | trivial))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem success (j : Stage) (x : Felt) (a b : Lane) :
    RunS (j.memory x ⟨1,x + shift j,0,x⟩ a b) live 7 (j.state 0 0) (j.state 23 5) := by
  refine .step (t := j.state 7 1) (by cases j <;> decide) ?_ ?_
  · vmAt j here test at (j.state 0 0).ap, 113, (j.state 1 0).pc with
      ⟨1,137,7,none⟩ proving trivial
  refine .step (t := j.state 9 2) (by cases j <;> decide) ?_ ?_
  · vmAt j here bias j at (j.state 0 1).ap, 111, (j.state 8 0).pc with
      ⟨x+shift j,x,shift j,some (x+shift j)⟩ proving rfl
  refine .step (t := j.state 10 2) (by cases j <;> decide) ?_ ?_
  · vmAt j here checkCell j at (j.state 0 1).ap, j.cursor, j.here.val with
      ⟨x+shift j,j.here,x+shift j,some (x+shift j)⟩ proving rfl
  refine .step (t := j.state 12 3) (by cases j <;> decide) ?_ ?_
  · vmAt j here advance j at (j.state 0 2).ap, j.cursor, (j.state 11 0).pc with
      ⟨j.here+1,j.here,1,some (j.here+1)⟩ proving rfl
  refine .step (t := j.state 14 4) (by cases j <;> decide) ?_ ?_
  · vmAt j here push (.imm 0) at (j.state 0 3).ap, 113, (j.state 13 0).pc with
      ⟨0,137,0,some 0⟩ proving rfl
  refine .step (t := j.state 15 5) (by cases j <;> decide) ?_ ?_
  · vmAt j here push (.deref ⟨.fp,-3⟩) at (j.state 0 4).ap, 113, 111 with
      ⟨x,137,x,some x⟩ proving rfl
  refine .step (by cases j <;> decide) ?_ (.done _)
  vmAt j here jump 8 at 113, 113, (j.state 16 0).pc with ⟨137,137,8,some 8⟩ proving trivial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem rejected (j : Stage) (x z : Felt) (a b : Lane) (eq : z + Felt.ofInt j.dst = x) :
    RunS (j.memory x ⟨0,z,1,0⟩ a b) live 7 (j.state 0 0) (j.state 23 5) := by
  refine .step (t := j.state 2 1) (by cases j <;> decide) ?_ ?_
  · vmAt j here test at (j.state 0 0).ap, 113, (j.state 1 0).pc with
      ⟨0,137,7,none⟩ proving trivial
  refine .step (t := j.state 4 2) (by cases j <;> decide) ?_ ?_
  · vmAt j here difference j at 111, (j.state 0 1).ap, (j.state 3 0).pc with
      ⟨x,z,Felt.ofInt j.dst,some (z + Felt.ofInt j.dst)⟩ proving (congrArg some eq)
  refine .step (t := j.state 5 2) (by cases j <;> decide) ?_ ?_
  · vmAt j here checkCell j at (j.state 0 1).ap, j.cursor, j.here.val with
      ⟨z,j.here,z,some z⟩ proving rfl
  refine .step (t := j.state 17 2) (by cases j <;> decide) ?_ ?_
  · vmAt j here jump 12 at 113, 113, (j.state 6 0).pc with ⟨137,137,12,some 12⟩ proving trivial
  refine .step (t := j.state 19 3) (by cases j <;> decide) ?_ ?_
  · vmAt j here advance j at (j.state 0 2).ap, j.cursor, (j.state 18 0).pc with
      ⟨j.here+1,j.here,1,some (j.here+1)⟩ proving rfl
  refine .step (t := j.state 21 4) (by cases j <;> decide) ?_ ?_
  · vmAt j here push (.imm 1) at (j.state 0 3).ap, 113, (j.state 20 0).pc with
      ⟨1,137,1,some 1⟩ proving rfl
  refine .step (by cases j <;> decide) ?_ (.done _)
  vmAt j here push (.imm 0) at (j.state 0 4).ap, 113, (j.state 22 0).pc with
    ⟨0,137,0,some 0⟩ proving rfl

private theorem stage (j : Stage) (x : Word) (a b : Lane) :
    RunS (j.memory (field x) (lane j.dst x) a b) live 7 (j.state 0 0) (j.state 23 5) := by
  have legal : Math.Narrowing.Legal (2^128) j.dst := by cases j <;> decide
  rcases arithmetic legal x with accepted | ⟨z,failed,eq⟩
  · rw [accepted]
    exact success j _ _ _
  · rw [failed]
    exact rejected j _ _ _ _ eq

local macro "vmStep " ins:term " at " dst:term ", " op0:term ", " op1:term
    " with " values:term " proving " assertion:term : term =>
  `(Step.mk (w := Felt.ofInt (encode (Instr.repr $ins).1)) (i := (Instr.repr $ins).1)
      (o := $values) (dstA := $dst) (op0A := $op0) (op1A := $op1)
      rfl rfl trivial (by rfl) (by rfl) rfl rfl (by rfl) rfl rfl $assertion rfl rfl rfl)

set_option maxRecDepth 4096 in
private theorem stored (x : Felt) (a b c : Lane) :
    RunS (mem x a b c) live 8 ⟨70,129,114⟩ final := by
  refine .step (t := ⟨71,130,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-3⟩) at 129,113,126
      with ⟨150,137,150,some 150⟩ proving rfl
  refine .step (t := ⟨72,131,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-13⟩) at 130,113,117
      with ⟨a.tag,137,a.tag,some a.tag⟩ proving rfl
  refine .step (t := ⟨73,132,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-13⟩) at 131,113,118
      with ⟨a.payload,137,a.payload,some a.payload⟩ proving rfl
  refine .step (t := ⟨74,133,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-10⟩) at 132,113,122
      with ⟨b.tag,137,b.tag,some b.tag⟩ proving rfl
  refine .step (t := ⟨75,134,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-10⟩) at 133,113,123
      with ⟨b.payload,137,b.payload,some b.payload⟩ proving rfl
  refine .step (t := ⟨76,135,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-7⟩) at 134,113,127
      with ⟨c.tag,137,c.tag,some c.tag⟩ proving rfl
  refine .step (t := ⟨77,136,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.ap,-7⟩) at 135,113,128
      with ⟨c.payload,137,c.payload,some c.payload⟩ proving rfl
  refine .step (t := ⟨78,137,114⟩) (by decide) ?_ ?_
  · exact vmStep push (.deref ⟨.fp,-3⟩) at 136,113,111
      with ⟨x,137,x,some x⟩ proving rfl
  exact .done _

private theorem ret (x : Felt) (a b c : Lane) :
    Step (mem x a b c) final (Automatic.exit final) :=
  vmStep retInstr at 112,113,113 with ⟨137,137,137,some 137⟩ proving trivial

set_option maxRecDepth 4096 in
private theorem trace (x : Word) :
    let a := lane (2^8) x
    let b := lane (2^32) x
    let c := lane (2^64) x
    RunS (mem (field x) a b c) live 29 (body.start (args (.helper x))) final := by
  intro a b c
  have len : body.words.length = 109 := rfl
  unfold RangeTrace.Body.start
  rw [len]
  have p : RunS (mem (field x) a b c) live 7 ⟨1,114,114⟩ ⟨24,119,114⟩ := stage .byte x b c
  have q : RunS (mem (field x) a b c) live 7 ⟨24,119,114⟩ ⟨47,124,114⟩ := stage .small x a c
  have r : RunS (mem (field x) a b c) live 7 ⟨47,124,114⟩ ⟨70,129,114⟩ := stage .wide x a b
  exact ((p.append q).append r).append (stored (field x) a b c)

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {m : Meta} {r : Report} {f : SFunc}

set_option maxRecDepth 4096 in
private theorem available (code : c.bytecode.toList = words) (x : Word) :
    ∀ a ∈ body.accesses, a.Valid (image c (.helper x)) final.ap := by
  intro a ha
  have size : (image c (.helper x)).size = 150 := by unfold image; rw [code]; rfl
  simp only [body,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact RangeTrace.Access.one (z := (lane (2^8) x).check) rfl
      (by rw [size];decide) (by rw [same code x];rfl) (by rw [same code x];rfl)
      (bounded (by decide) x).2
  · exact RangeTrace.Access.one (z := (lane (2^32) x).check) rfl
      (by rw [size];decide) (by rw [same code x];rfl) (by rw [same code x];rfl)
      (bounded (by decide) x).2
  · exact RangeTrace.Access.one (z := (lane (2^64) x).check) rfl
      (by rw [size];decide) (by rw [same code x];rfl) (by rw [same code x];rfl)
      (bounded (by decide) x).2

set_option maxRecDepth 4096 in
/-- Full symbolic narrow trace, with the three actual range words. -/
theorem constructed (code : c.bytecode.toList = words) (x : Word) :
    RangeTrace.Trace body (args (.helper x)) (result (.helper x)) (image c (.helper x)) 29 final := by
  refine ⟨?_,by decide,?_,?_,available code x,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < words.length at hi
    change _ = some (Felt.ofInt (words[i]'hi))
    rw [same code x,mem,ite_eq_left (show 1+i ≤ 109 by have : words.length = 109 := rfl;omega),
      Nat.add_comm 1,List.getElem?_cons_succ,List.getElem?_eq_getElem hi]
    rfl
  · rw [same code x]
    exact trace x
  · unfold image
    rw [code]
    have size : (0 :: (words.map Felt.ofInt ++ stack (.helper x))).toArray.size = 150 := rfl
    have len : body.words.length = 109 := rfl
    rw [size,RangeTrace.Body.start,len]
    exact ⟨rfl,rfl,by decide,by decide,by decide⟩
  · rw [same code x]
    rfl
  · rw [same code x,helper_result]
    rfl
  · intro i hi
    have zero : i = 0 := by change i < 1 at hi;omega
    subst i
    rw [same code x]
    rfl
  · rw [same code x]
    rfl
  · rw [same code x]
    rfl
  · rw [same code x]
    exact ret _ _ _ _

/-- The ranges at 147, 148 and 149 are the exact mathematical words,
in statement order, including unsuccessful casts. -/
theorem cells (code : c.bytecode.toList = words) (x : Word) :
    ((List.range 3).mapM fun i => ((image c (.helper x))[147+i]?).map Fin.val) =
      some (Input.helper x).checks := by
  let a := lane (2^8) x
  let b := lane (2^32) x
  let d := lane (2^64) x
  have atCells : ((List.range 3).mapM fun i =>
      ((image c (.helper x))[147+i]?).map Fin.val) = some [a.check.val,b.check.val,d.check.val] := by
    unfold image
    rw [code]
    rfl
  exact atCells.trans (by
    unfold a b d
    rw [(bounded (by decide) x (dst := 2^8)).1,(bounded (by decide) x (dst := 2^32)).1,
      (bounded (by decide) x (dst := 2^64)).1]
    rfl)

set_option maxRecDepth 4096 in
/-- Execution under the evaluator selected for this exact artifact. -/
theorem execution (accepted : Automatic.check p c t m = .ok r)
    (entry : (f,some 0) ∈ p.funcs.zip t.entries)
    (code : c.bytecode.toList = words)
    (ready : body.ready (annotOf p c t m r.envs))
    (input : Automatic.inputDomains p f = some [TypedFlow.scalar .rc,TypedFlow.scalar (.word 128)])
    (output : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some [1,7])
    (x : Word) :
    Automatic.Execution p c t m f (args (.helper x)) (image c (.helper x)) 29
      (result (.helper x)) r 0 final := by
  have small : (field x).val < 2^128 := by rw [field_val]; exact x.isLt
  have admitted : Automatic.Admissible p f (args (.helper x)) :=
    ⟨_,input,.cons (.cons trivial .nil) (.cons (.cons small .nil) .nil)⟩
  exact (constructed code x).execution accepted entry code (by decide) ready admitted
    (by rw [output,helper_result];rfl)

end HairyCairoChecker.Source.CompiledConversions
