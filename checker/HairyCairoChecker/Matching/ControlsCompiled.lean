import HairyCairoChecker.Matching.Accepted

/-! # A compiled program, from its blocks to Sierra

The Lowered blocks and the Sierra program that the native compiler produces for

```
#[inline(never)]
fn pick(a: felt252, b: felt252) -> felt252 { if a == 0 { a + b } else { a - b } }
fn main(a: felt252, b: felt252) -> felt252 { pick(a, b) + pick(b, a) }
```

without gas metering, copied from the artifacts. `tools/check_matching.py` compiles the same source
again and compares the result with the definitions below. The kernel evaluates both checks, so
`preserved` has no premise. Changing one operation of the Sierra program makes it false.
-/

namespace HairyCairoChecker.Matching.ControlsCompiled

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Simulation
open HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Source (Defined Preserves)

private def felt : Json := json% {"Type": {"id": 0, "debug_name": "felt252"}}

private def types : List (Nat × Decl) := [(0, ⟨"felt252", []⟩), (1, ⟨"NonZero", [felt]⟩)]

/-- The Sierra program. -/
def compiled : V1.Sierra where
  types := types
  libfuncs := [(0, ⟨"dup", [felt]⟩), (1, ⟨"felt252_is_zero", []⟩), (2, ⟨"branch_align", []⟩),
    (3, ⟨"felt252_add", []⟩), (4, ⟨"store_temp", [felt]⟩),
    (5, ⟨"drop", [json% {"Type": {"id": 1, "debug_name": "NonZero<felt252>"}}]⟩),
    (6, ⟨"felt252_sub", []⟩),
    (7, ⟨"function_call", [json% {"UserFunc": {"id": 0, "debug_name": "program::program::pick"}}]⟩)]
  stmts := #[
    .invoke 0 [0] [⟨none, [0, 2]⟩], .invoke 1 [2] [⟨none, []⟩, ⟨some 6, [3]⟩],
    .invoke 2 [] [⟨none, []⟩], .invoke 3 [0, 1] [⟨none, [4]⟩], .invoke 4 [4] [⟨none, [4]⟩], .ret [4],
    .invoke 2 [] [⟨none, []⟩], .invoke 5 [3] [⟨none, []⟩], .invoke 6 [0, 1] [⟨none, [5]⟩],
    .invoke 4 [5] [⟨none, [5]⟩], .ret [5],
    .invoke 0 [0] [⟨none, [0, 2]⟩], .invoke 4 [2] [⟨none, [2]⟩], .invoke 0 [1] [⟨none, [1, 3]⟩],
    .invoke 4 [3] [⟨none, [3]⟩], .invoke 7 [2, 3] [⟨none, [4]⟩], .invoke 4 [1] [⟨none, [1]⟩],
    .invoke 4 [0] [⟨none, [0]⟩], .invoke 7 [1, 0] [⟨none, [5]⟩], .invoke 3 [4, 5] [⟨none, [6]⟩],
    .invoke 4 [6] [⟨none, [6]⟩], .ret [6]]
  funcs := [⟨0, 0, [(0, 0), (1, 0)], [0]⟩, ⟨1, 11, [(0, 0), (1, 0)], [0]⟩]
  sizes := typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map typeArgOf⟩)
  declared := [(0, [true, true, true, false]), (1, [true, true, true, false])]

/-- The blocks. Rows 0 to 8 are `pick`, the others `main`. -/
def blocks : Blocks where
  decls := declarationsOf compiled
  code :=
    { rows := #[
        .op 0 0 [0] [(1, [0, 5])], .op 1 1 [5] [(2, []), (5, [2])], .op 3 3 [0, 1] [(3, [3])],
        .op 4 4 [3] [(4, [3])], .ret [3], .op 5 7 [2] [(6, [])], .op 6 8 [0, 1] [(7, [4])],
        .op 4 9 [4] [(8, [4])], .ret [4],
        .op 0 11 [0] [(10, [0, 5])], .op 4 12 [5] [(11, [5])], .op 0 13 [1] [(12, [1, 6])],
        .op 4 14 [6] [(13, [6])], .call 0 [0, 1] [5, 6] [2], .op 4 16 [1] [(15, [1])],
        .op 4 17 [0] [(16, [0])], .call 0 [0, 1] [1, 0] [3], .op 3 19 [2, 3] [(18, [4])],
        .op 4 20 [4] [(19, [4])], .ret [4]]
      funcs := #[(0, [0, 1]), (9, [0, 1])] }

private def go (src tgt : Nat) (live : List (Nat × Nat)) (next : Nat) : Node Place :=
  ⟨0, 0, [⟨.jump next, true, true⟩], ⟨src, tgt, live⟩⟩

/-- The witness from the producer. Nodes 2 and 6 are alignments. -/
def witness : Witness Place where
  format := "hc-cert/relocate/v1"
  entries := [0, 11]
  nodes := #[
    go 0 0 [(0, 0), (1, 1)] 1,
    ⟨0, 0, [⟨.jump 2, true, true⟩, ⟨.jump 6, true, true⟩], ⟨1, 1, [(1, 1), (0, 0), (5, 2)]⟩⟩,
    ⟨1, 0, [⟨.jump 3, false, true⟩], ⟨2, 2, [(1, 1), (0, 0)]⟩⟩,
    go 2 3 [(1, 1), (0, 0)] 4, go 3 4 [(3, 4)] 5, ⟨0, 0, [⟨.ret, true, true⟩], ⟨4, 5, [(3, 4)]⟩⟩,
    ⟨1, 0, [⟨.jump 7, false, true⟩], ⟨5, 6, [(1, 1), (0, 0), (2, 3)]⟩⟩,
    go 5 7 [(1, 1), (0, 0), (2, 3)] 8, go 6 8 [(1, 1), (0, 0)] 9, go 7 9 [(4, 5)] 10,
    ⟨0, 0, [⟨.ret, true, true⟩], ⟨8, 10, [(4, 5)]⟩⟩,
    go 9 11 [(0, 0), (1, 1)] 12, go 10 12 [(1, 1), (0, 0), (5, 2)] 13,
    go 11 13 [(1, 1), (0, 0), (5, 2)] 14, go 12 14 [(0, 0), (5, 2), (1, 1), (6, 3)] 15,
    ⟨0, 0, [⟨.call 0 16, true, true⟩], ⟨13, 15, [(0, 0), (5, 2), (1, 1), (6, 3)]⟩⟩,
    go 14 16 [(0, 0), (1, 1), (2, 4)] 17, go 15 17 [(0, 0), (2, 4), (1, 1)] 18,
    ⟨0, 0, [⟨.call 0 19, true, true⟩], ⟨16, 18, [(2, 4), (1, 1), (0, 0)]⟩⟩,
    go 17 19 [(2, 4), (3, 5)] 20, go 18 20 [(4, 6)] 21,
    ⟨0, 0, [⟨.ret, true, true⟩], ⟨19, 21, [(4, 6)]⟩⟩]

theorem accepted : Relocate.checker.refusals blocks.code (listing compiled) witness = [] := by
  decide +kernel

/-! ## Levels -/

/-- `pick` or `main`, and two field elements. -/
abbrev Input := Fin 2 × Felt × Felt

/-- Every input calls its function. -/
def call (i : Input) : Nat × List Refine.Value := (i.1.val, [[i.2.1], [i.2.2]])

/-- Subtractions show their operands. -/
def shown (d : Decl) : Events (List Refine.Value) := fun _ ins _ _ =>
  if d.generic = "felt252_sub" then [ins] else []

/-- Sierra, with every context allowed and the returned cells as the outcome. -/
abbrev sierraLevel : Machine V1.Sierra Input (List Refine.Value) (List Refine.Value) :=
  target (fun _ => True) {} call (fun _ _ => True) (fun _ _ => True) (fun _ _ => id) shown Eq

/-- Blocks. `exported` is arbitrary: no word is split here. -/
abbrev blockLevel (exported : Nat → Bool) :
    Machine Blocks Input (List Refine.Value) (List Refine.Value) :=
  blockMachine ⟨{}, exported⟩ call (fun _ _ => True) (fun _ _ => True) (fun _ _ => id) shown Eq

private theorem felts {p : V1.Sierra} {f : SFunc} (a b : Felt)
    (h : Automatic.inputDomains p f = some [scalar .field, scalar .field]) :
    Automatic.Admissible p f [[a], [b]] :=
  ⟨_, h, .cons (.cons trivial .nil) (.cons (.cons trivial .nil) .nil)⟩

private theorem answer {p : V1.Sierra} {f : SFunc} {args vs : List Refine.Value}
    (h : (Automatic.evaluate p {} f args).toOption = some vs) :
    Automatic.evaluate p {} f args = .ok vs := by
  cases e : Automatic.evaluate p {} f args with
  | error => rw [e] at h; cases h
  | ok => rw [e] at h; cases h; rfl

/-- One evaluation of each function covers every input. -/
private theorem covers_of {p : V1.Sierra} (h : ∀ k : Fin 2, ∃ f, p.funcs[k.val]? = some f ∧
    (∃ vs, Automatic.evaluate p {} f [[0], [1]] = .ok vs) ∧
    Automatic.inputDomains p f = some [scalar .field, scalar .field]) : Covers p {} call := by
  intro i
  obtain ⟨f, hf, ⟨_, run⟩, shape⟩ := h i.1
  exact ⟨f, hf, resolved_of_evaluate run (felts _ _ shape)⟩

theorem covers : Covers compiled {} call := covers_of fun
  | 0 => ⟨_, rfl, ⟨[[1]], answer (by decide +kernel)⟩, by decide +kernel⟩
  | 1 => ⟨_, rfl, ⟨[[2]], answer (by decide +kernel)⟩, by decide +kernel⟩

private theorem quiet (d : Decl) (h : silent d = true) (i : Nat) : shown d i [] 0 [] = [] := by
  unfold silent at h
  rcases (Bool.or_eq_true _ _).mp h with g | g <;> simp [shown, beq_iff_eq.mp g]

/-- **The compiled program preserves its blocks**, for both functions, all arguments, every prover
context and every subtraction shown. All premises are discharged. -/
theorem preserved : Preserves (blockLevel (exportsAt compiled {})).semantics sierraLevel.semantics
    blocks compiled :=
  covered_blocks accepted rfl covers trivial (fun _ => ⟨⟨fun _ => none, 0⟩, trivial⟩)
    (fun vs => ⟨vs, rfl⟩) (.inl fun _ _ => id) quiet

/-! ## A wrong operation -/

/-- `pick` subtracts where the source adds. Its declarations are unchanged. -/
def miscompiled : V1.Sierra :=
  { compiled with stmts := compiled.stmts.set! 3 (.invoke 6 [0, 1] [⟨none, [4]⟩]) }

private theorem returns {p : V1.Sierra} {f : SFunc} {args vs : List Refine.Value} {b : Input}
    (hf : p.funcs[(call b).1]? = some f) (hb : (call b).2 = args)
    (h : Automatic.evaluate p {} f args = .ok vs) :
    (∃ es, sierraLevel.semantics.possible p b (es, vs)) ∧
    ∀ o, sierraLevel.semantics.possible p b o → o.2 = vs := by
  subst hb
  have start : entry call p b = some (f.entry, f.params.map (·.1), (call b).2) := by
    simp only [entry, hf, Option.map_some]
  constructor
  · have ret := (Automatic.evaluate_sound h ⟨fun _ => none, 0⟩).2.2.2.1
    obtain ⟨n, es, run⟩ := (sierra_returns (emit := (statementEvents shown p).sierra
      (strictMeaning p {})) (decode := Eq) vs).mpr ⟨vs, ret, rfl⟩
    exact ⟨es, ⟨fun _ => none, 0⟩, _, n, trivial, ⟨_, congrArg _ start, rfl⟩, run⟩
  · rintro ⟨es, o⟩ ⟨H, _, n, _, ⟨e, he, rfl⟩, run⟩
    simp only [start, Option.map_some, Option.some.injEq] at he
    subst he
    obtain ⟨_, ret, rfl⟩ := (sierra_returns _).mp ⟨n, _, run⟩
    exact (Automatic.evaluate_sound h H).2.2.2.2 _ ret

/-- Which guarantees leave their frame does not matter for these declarations. -/
private theorem unsplit (e e' : Nat → Bool) :
    blocks.decls.operation ⟨{}, e⟩ = blocks.decls.operation ⟨{}, e'⟩ := by
  funext lib site
  match lib with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

private theorem levels (e e' : Nat → Bool) (i o) (h : (blockLevel e).semantics.possible blocks i o) :
    (blockLevel e').semantics.possible blocks i o := by
  obtain ⟨H, x, n, a, st, run⟩ := h
  refine ⟨H, x, n, a, st, ?_⟩
  have run : (sierra (blocks.code.code (blocks.decls.operation ⟨{}, e⟩)) H
    (blocks.code.emit (blocks.decls.events shown)) Eq).Completes n x o := run
  rw [unsplit e e'] at run
  exact run

/-- **`Preserves` depends on what the operations do.** For the same blocks and declarations, the
program with one wrong operation is not a correct translation, whatever is assumed about exported
guarantees. `pick(0, 1)` is 1 in the blocks and -1 in this program. -/
theorem miscompiled_wrong (exported : Nat → Bool) :
    ¬ Preserves (blockLevel exported).semantics sierraLevel.semantics blocks miscompiled := by
  intro h
  let i : Input := (0, 0, 1)
  obtain ⟨es, run⟩ := (returns (p := miscompiled) (b := i) (vs := [[-1]]) rfl rfl
    (answer (by decide +kernel))).1
  have source := levels _ (exportsAt compiled {}) i _ (h.reflect i _ run)
  have right := sierraLevel.semantics.honest_possible (preserved.realize i _ source)
  have same := (returns (p := compiled) (b := i) (vs := [[1]]) rfl rfl
    (answer (by decide +kernel))).2 _ right
  have same : ([[-1]] : List Refine.Value) = [[1]] := same
  exact absurd same (by decide +kernel)

/-- So the checker refuses it, and no other witness helps. -/
theorem miscompiled_refused :
    ((Relocate.checker.refusals blocks.code (listing miscompiled) witness).map (·.obligation.id)) =
      ["OBL-MOVE-OPERATION"] ∧
    ∀ w, Relocate.checker.refusals blocks.code (listing miscompiled) w ≠ [] := by
  refine ⟨by decide +kernel, fun w ok => miscompiled_wrong (exportsAt miscompiled {}) ?_⟩
  have covers : Covers miscompiled {} call := covers_of fun
    | 0 => ⟨_, rfl, ⟨[[-1]], answer (by decide +kernel)⟩, by decide +kernel⟩
    | 1 => ⟨_, rfl, ⟨[[0]], answer (by decide +kernel)⟩, by decide +kernel⟩
  exact covered_blocks ok rfl covers trivial (fun _ => ⟨⟨fun _ => none, 0⟩, trivial⟩)
    (fun vs => ⟨vs, rfl⟩) (.inl fun _ _ => id) quiet

end HairyCairoChecker.Matching.ControlsCompiled
