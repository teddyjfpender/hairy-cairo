import HairyCairoChecker.Math.Integer

/-! # Scalar constant declarations

Each entry specifies a raw integer interval independently of the implementation.
The mathematical answer is a residue modulo the Cairo prime. The selected
lowering is deferred, so its complete local VM execution takes zero steps.
-/

namespace HairyCairoChecker.Math.Literal

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Refine.MathUnsigned

/-- The rule version is separate from binary arithmetic at an immediate. -/
def version := "hc-math/literal/v1"

/-- Name and signed half-open interval. A missing interval denotes all integers. -/
structure Kind where
  /-- Actual generic ID. -/
  name : String
  /-- Bounds apply before reduction. -/
  bounds : Option (Int × Int)
  deriving DecidableEq

/-- Only the scalar kinds covered by the exact deferred implementation. -/
def inventory : List Kind :=
  let widths := [8,16,32,64,128]
  [⟨"felt252_const", none⟩, ⟨"bytes31_const", some (0,2^248)⟩,
   ⟨"contract_address_const", some (0,2^251)⟩, ⟨"class_hash_const", some (0,2^251)⟩,
   ⟨"storage_base_address_const", some (0,2^251 - 256)⟩] ++
  widths.map (fun b => ⟨s!"u{b}_const", some (0,2^b)⟩) ++
  widths.map (fun b => ⟨s!"i{b}_const", some (-(2^(b-1)),2^(b-1))⟩)

/-- Sign and width are those of the source declaration. -/
def valid (k : Kind) (n : Int) : Bool :=
  match k.bounds with
  | none => true
  | some (lo, hi) => lo ≤ n && n < hi

/-- Standalone mathematical answer. -/
def answer (n : Int) : Answer := ⟨0, [[MathField.constant n]]⟩

/-- Recover the complete declaration and demand the exact implementation.
Extra generic arguments, operands and unknown names are refused. -/
def predict (p : V1.Sierra) (ctx : V1.ImplCtx) (d : V1.Decl) (xs : List Value) :
    Option Answer := do
  guard xs.isEmpty
  let k ← inventory.find? fun row => row.name == d.generic
  let [n] ← d.args.mapM V1.valueArg | none
  guard (valid k n)
  if p.implFor d ctx = some (.const n) then return answer n else none

/-- A successful prediction fixes the raw literal even for equal residues. -/
theorem binding {p : V1.Sierra} {ctx : V1.ImplCtx} {d : V1.Decl} {xs : List Value}
    {a : Answer} (h : predict p ctx d xs = some a) :
    xs = [] ∧ ∃ k ∈ inventory, ∃ n, k.name = d.generic ∧
      d.args.mapM V1.valueArg = some [n] ∧ valid k n ∧
      p.implFor d ctx = some (.const n) ∧ a = answer n := by
  cases xs with
  | cons => contradiction
  | nil =>
    unfold predict at h
    cases found : inventory.find? (fun row => row.name == d.generic) with
    | none => simp [found] at h
    | some k =>
      cases raw : d.args.mapM V1.valueArg with
      | none => simp [found, raw, guard] at h
      | some ns =>
        match ns with
        | [] | _ :: _ :: _ => simp [found, raw, guard] at h
        | [n] =>
          by_cases legal : valid k n
          · by_cases chosen : p.implFor d ctx = some (.const n)
            · simp [found, raw, guard, legal, chosen] at h
              have tag := List.find?_some found
              exact ⟨rfl, k, List.mem_of_find?_eq_some found, n, eq_of_beq tag,
                rfl, legal, chosen, h.symm⟩
            · simp [found, raw, guard, chosen] at h
          · simp [found, raw, guard, legal] at h; contradiction

/-- Both directions of the Sierra relation, for every signed declaration value. -/
theorem exact_result (n : Int) : Exact (felt252Const n) [] (answer n) := by
  refine ⟨rfl, Nat.zero_lt_one, ⟨rfl,rfl,?_⟩, felt252Const_det _⟩
  simp [answer, MathField.constant_eq]

/-- Every returning execution of the selected lowering has this result. -/
theorem conditional {n : Int} {c : Compiled} {mem : Memory} {s t : Registers} {j : Nat}
    (built : (Impl.const n).build 1000 [] = some c)
    (setting : c.Setting (felt252Const n) [] mem s [])
    (run : RunIn mem (InRange s.pc c.size) j s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (felt252Const n) mem s t j [] (answer n).branch (answer n).outputs := by
  obtain ⟨b, ys, out⟩ := felt252ConstImpl_sound (c := n) (ins := []) (cc := c) built mem s t j [] setting run exit
  have rel : (felt252Const n).rel b [] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := out
    exact h
  obtain ⟨rfl, rfl⟩ := ((exact_result n).iff b ys).mp rel
  exact out

/-- A complete local execution with exactly the empty operand frame and a total memory. -/
theorem realized (n : Int) :
    ∃ c mem, (Impl.const n).build 1000 [] = some c ∧
      c.Setting (felt252Const n) [] mem LocalWitness.plain [] ∧
      RunIn mem (InRange 0 c.size) 0 LocalWitness.plain LocalWitness.plain ∧
      ¬ InRange 0 c.size LocalWitness.plain.pc ∧
      c.Outcome (felt252Const n) mem LocalWitness.plain LocalWitness.plain 0 []
        (answer n).branch (answer n).outputs := by
  let c : Compiled := ⟨[], [⟨.fallthrough, 0, 0, [[.imm n]]⟩], 0, none⟩
  let mem : Memory := fun _ => some 0
  have setting : c.Setting (felt252Const n) [] mem LocalWitness.plain [] := by
    refine ⟨?_, by decide, by decide, ?_, rfl, rfl, ?_, fun _ => rfl⟩
    · intro i hi; cases hi
    · intro br h
      simp [c] at h
      subst br
      change ¬ InRange 0 0 0
      decide
    · simp [RcHyp, c]
  have exit : ¬ InRange 0 c.size LocalWitness.plain.pc := by change ¬ InRange 0 0 0; decide
  exact ⟨c, mem, rfl, setting, .done _, exit, conditional rfl setting (.done _) exit⟩


private theorem checked_rows :
    inventory.all (fun k => decide (V1.constantFamily k.name = some k.bounds) &&
      decide (inventory.find? (fun row => row.name == k.name) = some k)) = true := by
  decide +kernel

/-- Every valid raw operand selects the implementation, under any layout.
This checks each registry name and both interval endpoints by reduction. -/
theorem total (p : V1.Sierra) (ctx : V1.ImplCtx) (k : Kind) (member : k ∈ inventory)
    (args : List Lean.Json) (n : Int) (raw : args.mapM V1.valueArg = some [n])
    (ok : valid k n) : predict p ctx ⟨k.name,args⟩ [] = some (answer n) := by
  obtain ⟨family, row⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_rows _ member)
  have allowed : (k.bounds.all fun (lo, hi) => lo ≤ n && n < hi) = true := by
    unfold valid at ok
    cases h : k.bounds <;> rw [h] at ok <;> exact ok
  have chosen := p.select_constant ctx k.name args n k.bounds (of_decide_eq_true family) raw allowed
  simp [predict, of_decide_eq_true row, raw, chosen, ok, guard]

/-- Every kind has at least one legal, decodable operand. -/
theorem inhabited {k : Kind} (member : k ∈ inventory) :
    ∃ args : List Lean.Json, args.mapM V1.valueArg = some [0] ∧ valid k 0 := by
  refine ⟨[Lean.Json.mkObj [("Value", .arr #[Lean.toJson (0 : Int), .arr #[]])]], by decide +kernel, ?_⟩
  have all : inventory.all (fun row => valid row 0) = true := by decide
  exact List.all_eq_true.mp all k member

end HairyCairoChecker.Math.Literal
