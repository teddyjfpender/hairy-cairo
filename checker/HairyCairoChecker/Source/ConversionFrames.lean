import HairyCairoSpec.Source.Conversions
import HairyCairoChecker.Math.Downcast
import HairyCairoChecker.Source.RangeTrace

/-!
# The images of `conversions`

One memory holds the program, the frame of the nested call if there is one, the stack and the range-check cells.
Both outcomes of a cast allocate the same number of cells. The three hint values are witnesses, which the proofs
check against the range-check cells.
-/

namespace HairyCairoChecker.Source.ConversionFrames

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.Source.Conversions HairyCairoSpec.Math.Narrowing V1

/-- No modular alias of an input word. -/
def field (x : Word) := Felt.ofNat' x.val

theorem field_val (x : Word) : (field x).val = x.val :=
  MathUnsigned.read_nat x.isLt (by decide)

/-- Each primitive choice and its materialized enum. -/
structure Lane where
  /-- Tested selector. -/
  flag : Felt
  /-- Integer checked by the builtin. -/
  check : Felt
  /-- Constructor index. -/
  tag : Felt
  /-- Preserved value or zero padding. -/
  payload : Felt

/-- Derive each witness from the source interval test. -/
def lane (dst : Nat) (x : Word) : Lane :=
  let z := Felt.ofNat' (word dst x.val)
  if x.val < dst then ⟨1,z,0,field x⟩ else ⟨0,z,1,0⟩

/-- Every operand fits before the field arithmetic is performed. -/
theorem bounded {dst : Nat} (legal : Legal (2^128) dst) (x : Word) :
    (lane dst x).check.val = word dst x.val ∧ (lane dst x).check.val < 2^128 := by
  have small := fits legal x.isLt
  have eq : (lane dst x).check = Felt.ofNat' (word dst x.val) := by unfold lane; split <;> rfl
  rw [eq,MathUnsigned.read_nat small (by decide)]
  exact ⟨rfl,small⟩

/-- A successful branch adds the bias. A failed one subtracts the limit.
Both equations are validated before encoding into field elements. -/
theorem arithmetic {dst : Nat} (legal : Legal (2^128) dst) (x : Word) :
    lane dst x = ⟨1,field x + Felt.ofInt (2^128 - (dst : Int)),0,field x⟩ ∨
    ∃ z, lane dst x = ⟨0,z,1,0⟩ ∧ z + Felt.ofInt dst = field x := by
  have size := legal.2.1
  have prime : 2^128 < PRIME := by decide
  have eq := (bounded legal x).1
  by_cases h : x.val < dst
  · left
    have code : (Felt.ofInt (2^128 - (dst : Int))).val = 2^128 - dst := by
      rw [show (2^128 - (dst : Int)) = ((2^128 - dst : Nat) : Int) by omega,
        Felt.ofInt_natCast,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
    simp only [lane,h,↓reduceIte,word] at eq ⊢
    exact congrArg (fun z => Lane.mk 1 z 0 (field x))
      (Fin.ext (by rw [Felt.val_add_of_lt (by rw [code,field_val];omega),field_val,code];exact eq))
  · refine .inr ⟨(lane dst x).check,by simp [lane,h],?_⟩
    have limit : (Felt.ofInt dst).val = dst := by
      rw [Felt.ofInt_natCast,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
    simp only [word,h,↓reduceIte] at eq
    exact Fin.ext (by rw [Felt.val_add_of_lt (by omega),field_val];omega)

/-- Nominal enum layout including the padding of the absent arm. -/
theorem materialized (dst : Nat) (x : Word) :
    (encode (attempt dst x.val)).map Felt.ofNat' =
      [(lane dst x).tag,(lane dst x).payload] := by
  by_cases h : x.val < dst <;> simp only [attempt,lane,h,↓reduceIte] <;> rfl

/-- Range-check pointers and all source argument groups. -/
def args : Input → List Sierra.Value
  | .helper x => [[147],[field x]]
  | .caller => [[147]]

/-- Every observation including the advanced range pointer. -/
def result (i : Input) : List Sierra.Value := [[150],i.values.map Felt.ofNat']

theorem helper_result (x : Word) :
    result (.helper x) = [[150],[(lane (2^8) x).tag,(lane (2^8) x).payload,
      (lane (2^32) x).tag,(lane (2^32) x).payload,
      (lane (2^64) x).tag,(lane (2^64) x).payload,field x]] := by
  simp only [result,Input.values,Tuple.cells,narrow,List.map_append,materialized]
  rfl

/-- A single top-of-stack assertion. -/
def push (x : ResOperand) : Instr := ⟨.assertEq ⟨.ap,0⟩ x,true⟩

private def forward (c : CellRef) := push (.binOp .add c (.imm 1))

/-- An exact downcast implementation and the two joins. -/
def cast (l : MathDowncast.Layout) (dst : Nat) : List Instr :=
  let cursor := if l = .initial then CellRef.mk .fp (-4) else CellRef.mk .ap (-5)
  (MathDowncast.compiled l dst).code ++ [forward cursor,push (.imm 0),push (.deref ⟨.fp,-3⟩),
    ⟨.jump (.imm 8) true,false⟩,forward cursor,push (.imm 1),push (.imm 0)]

/-- Return the pointer, all three options and the unrestricted widened integer. -/
def finish : List Instr :=
  ([-3,-13,-13,-10,-10,-7,-7] : List Int).map (fun off => push (.deref ⟨.ap,off⟩)) ++
    [push (.deref ⟨.fp,-3⟩),retInstr]

private def unwrap (off defaultValue : Int) : List Instr :=
  [⟨.jnz (.imm 5) ⟨.ap,off⟩,false⟩,push (.deref ⟨.ap,off+1⟩),
    ⟨.jump (.imm 4) true,false⟩,push (.imm defaultValue)]

private def add (a b : Int) := push (.binOp .add ⟨.ap,a⟩ (.deref ⟨.ap,b⟩))

/-- The caller uses the same direct relative call, defaults and summation order. -/
def caller : List Instr :=
  [push (.deref ⟨.fp,-3⟩),push (.imm sample.val),⟨.call (.imm (-81)) true,false⟩] ++
    unwrap (-7) 1 ++ unwrap (-6) 2 ++ unwrap (-5) 3 ++
    [add (-3) (-2),add (-1) (-2),push (.deref ⟨.ap,-13⟩),add (-2) (-7),retInstr]

/-- Shared instruction sequence for the open helper and its caller. -/
def conversionCode : List Instr := cast .initial (2^8) ++ cast .joined (2^32) ++
  cast .joined (2^64) ++ finish ++ caller

/-- Signed words for the two real entries, checked before modular embedding. -/
def words : List Int := wordsOf conversionCode

/-- The only hint text allowed at any PC. -/
def hints : List (Nat × List String) :=
  [(0,(Math.Downcast.hints (2^8)).entries.map Prod.snd),
   (23,(Math.Downcast.hints (2^32)).entries.map Prod.snd),
   (46,(Math.Downcast.hints (2^64)).entries.map Prod.snd)]

/-- The three checked uses, including the AP-joined operand in the second two. -/
def body : RangeTrace.Body :=
  ⟨words,0,78,[⟨⟨1,114,114⟩,⟨.fp,-4⟩,0,1,147⟩,
    ⟨⟨24,119,114⟩,⟨.ap,-3⟩,0,1,148⟩,⟨⟨47,124,114⟩,⟨.ap,-3⟩,0,1,149⟩],[]⟩

/-- Exact frame immediately before the helper return. -/
def final : Registers := ⟨78,137,114⟩

/-- The same child allocation is used in the caller frame. -/
def child (x : Felt) (a b c : Lane) : List Felt :=
  [a.flag,a.check,148,a.tag,a.payload,
   b.flag,b.check,149,b.tag,b.payload,
   c.flag,c.check,150,c.tag,c.payload,
   150,a.tag,a.payload,b.tag,b.payload,c.tag,c.payload,x]

private def ranges (a b c : Lane) := [a.check,b.check,c.check]

/-- A standalone helper and the full caller both use range cells [147,150). -/
def stack (i : Input) : List Felt :=
  let x := field i.operand
  let a := lane (2^8) i.operand
  let b := lane (2^32) i.operand
  let c := lane (2^64) i.operand
  let finishAt := ranges a b c
  match i with
  | .helper _ => [147,x,137,137] ++ child x a b c ++ List.replicate 10 0 ++ finishAt
  | .caller =>
    let t := narrow sample
    let y := Felt.ofNat' (t.byte.getD 1)
    let z := Felt.ofNat' (t.small.getD 2)
    let w := Felt.ofNat' (t.wide.getD 3)
    [147,147,147,147,x,113,84] ++ child x a b c ++ [y,z,w,y+z,y+z+w,150,y+z+w+x] ++ finishAt

/-- The code of the actual artifact is placed before the frame. -/
def image (c : V1.Casm) (i : Input) : Array Felt :=
  (0 :: (c.bytecode.toList.map Felt.ofInt ++ stack i)).toArray

/-- Steps exclude only the final top-level RET. -/
def steps : Input → Nat
  | .helper _ => 29
  | .caller => 45

/-- Entry PCs relative to the code base. -/
def offset : Input → Nat
  | .helper _ => 0
  | .caller => 78

end HairyCairoChecker.Source.ConversionFrames
