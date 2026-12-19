import HairyCairoSpec.Math.Movement
import HairyCairoChecker.Math.Boolean

/-! # Movement of a single field cell

A mathematical reference model for the four unary operations. The raw cell
theorem holds for every residue. The declaration filter additionally requires
a single inferred cell and the registry's permissions for the concrete type.
-/

namespace HairyCairoChecker.Math.Movement

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open MathUnsigned LocalWitness

open HairyCairoSpec.Math.Movement

/-- All covered declarations. -/
def inventory : List Op := [.store, .copy, .erase, .rename]

/-- The concrete generic identifier. -/
def name : Op → String
  | .store => "store_temp"
  | .copy => "dup"
  | .erase => "drop"
  | .rename => "rename"

/-- The required lowering. -/
def impl : Op → Impl
  | .store => .storeTemp
  | .copy => .dup
  | .erase => .drop
  | .rename => .rename

/-- Mathematical action on the sole input. -/
def answer (k : Op) (x : Felt) : Answer :=
  ⟨0, outputs k [x]⟩

theorem exact_result (k : Op) (x : Felt) (R : RunContext) :
    Exact ((impl k).sem R) [[x]] (answer k x) := by
  cases k
  · exact ⟨⟨[x], rfl⟩, Nat.zero_lt_one, ⟨rfl, [x], rfl, rfl⟩, identity_det⟩
  · exact ⟨⟨[x], rfl⟩, Nat.zero_lt_one, ⟨rfl, [x], rfl, rfl⟩, duplicate_det⟩
  · exact ⟨⟨[x], rfl⟩, Nat.zero_lt_one, ⟨rfl, ⟨[x], rfl⟩, rfl⟩, dropValue_det⟩
  · exact ⟨⟨[x], rfl⟩, Nat.zero_lt_one, ⟨rfl, [x], rfl, rfl⟩, identity_det⟩

theorem evaluator (k : Op) (x : Felt) (R : RunContext) (fresh : Felt) :
    Executable.run R fresh (impl k) [[x]] = some ((answer k x).branch, (answer k x).outputs) := by
  cases k <;> rfl

/-- The input is in the frame, disjoint from the new stack cell. -/
def refs : List RefExpr := [[.deref ⟨.fp, 0⟩]]

private def frame (c : Compiled) (cells : List Felt) : Memory := fun i =>
  some (if i < 10 then Felt.ofInt ((wordsOf c.code)[i]?.getD 0) else cells[i-10]?.getD 0)

private theorem construct {rs : List RefExpr} {xs : List Sierra.Value} {c : Compiled}
    (cells : List Felt) (short : (wordsOf c.code).length ≤ 10)
    (outside : ∀ br ∈ c.branches, ¬ InRange plain.pc c.size (br.exit.pc plain.pc c.size))
    (args : evalRefs (frame c cells) plain rs = some xs) (noRC : c.rcBase = none)
    (trace : ∃ t n, RunIn (frame c cells) (InRange plain.pc c.size) n plain t ∧
        ¬ InRange plain.pc c.size t.pc) : ConstructedAt plain c rs xs := by
  obtain ⟨t, n, run, exited⟩ := trace
  refine ⟨_, t, n, run, exited, fun _ pre =>
    ⟨?_, by decide, by decide, outside, args, pre, by simp [RcHyp, noRC], fun _ => rfl⟩⟩
  intro i hi
  simp [frame, plain, Nat.lt_of_lt_of_le hi short, List.getElem?_eq_getElem hi]

private def code := ((Impl.storeTemp.build 1000 refs).get (by decide)).code

private theorem constructed (k : Op) (x : Felt) :
    ∃ c, (impl k).build 1000 refs = some c ∧ ConstructedAt plain c refs [[x]] := by
  cases k
  · refine ⟨_, rfl, construct [x, 0, x] (by decide) (by decide) rfl rfl
      ⟨⟨1, 13, 10⟩, 1, .step (by decide) ?_ (.done _), by decide⟩⟩
    refine Step.mk (w := Felt.ofInt (wordsOf code)[0]) (i := code[0].repr.1)
      (o := ⟨x, 0, x, some x⟩) (dstA := 12) (op0A := 9) (op1A := 10)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  all_goals exact ⟨_, rfl, construct [x] (by decide) (by decide) rfl rfl
    ⟨plain, 0, .done _, by decide⟩⟩

/-- Every exiting run in an admitted setting has the specified branch and outputs. -/
theorem outcome (k : Op) (x : Felt) {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {s t : Registers}
    (built : (impl k).build T rs = some c)
    (setting : c.Setting ((impl k).sem ⟨mem, limit⟩) rs mem s [[x]])
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t steps [[x]]
      (answer k x).branch (answer k x).outputs := by
  obtain ⟨b, ys, result⟩ := Impl.direct_sound (i := impl k) (by cases k <;> rfl)
    (by cases k <;> rfl) built limit mem s t steps _ setting run exit
  have rel : ((impl k).sem ⟨mem, limit⟩).rel b [[x]] ys := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := result
    exact h
  obtain ⟨rfl, rfl⟩ := ((exact_result k x ⟨mem, limit⟩).iff _ _).mp rel
  exact result

/-- Non-vacuity for the actual builder, including the output reference. -/
def Realized (k : Op) (x : Felt) : Prop :=
  let s := plain
  ∃ c mem t j, (impl k).build 1000 refs = some c ∧
    RunIn mem (InRange s.pc c.size) j s t ∧ ¬ InRange s.pc c.size t.pc ∧
    ∀ limit, c.Setting ((impl k).sem ⟨mem, limit⟩) refs mem s [[x]] ∧
      c.Outcome ((impl k).sem ⟨mem, limit⟩) mem s t j [[x]]
        (answer k x).branch (answer k x).outputs

theorem realized (k : Op) (x : Felt) : Realized k x := by
  obtain ⟨c, built, mem, t, j, run, exit, ready⟩ := constructed k x
  refine ⟨c, mem, t, j, built, run, exit, fun limit => ?_⟩
  have setting := ready _ (exact_result k x ⟨mem, limit⟩).typed
  exact ⟨setting, outcome k x built setting run exit⟩

/-- Require the actual unary type, verified properties and typed operation rule.
This excludes aliases of the same builder and copying linear tokens. -/
def declared (p : V1.Sierra) (d : V1.Decl) (k : Op) : Bool := Id.run do
  let [arg] := d.args | return false
  let some n := V1.typeArg arg | return false
  return d.generic == name k && (arg.getObj?.toOption.any fun o => o.size == 1) &&
    n < 2^64 && p.typeSize n == some 1 && (p.types.filter fun t => t.1 == n).length == 1 &&
    V1.Automatic.propertiesMatch p n && (V1.Automatic.ruleFor p d (impl k)).isSome

end HairyCairoChecker.Math.Movement
