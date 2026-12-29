import HairyCairoSpec.Refine.Automatic
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoChecker.SierraCasm.Executable

/-! # What the declaration-scoped rules share

A rule reads a candidate from a declaration and keeps it only if a complete check passes
(`resolved`). It answers only for its own rules version (`versioned`). If its answer is the exact
result of the Sierra relation, then every exiting run of the lowered code gives this answer
(`Exact.outcome`), and the typed rule computes it (`Rule.exact`). These steps are the same for
every family of rules, so they are proved here.
-/

namespace HairyCairoChecker.Math

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value

variable {α β : Type} {o : Option α} {a : α}

/-- A guard passes exactly if its condition holds. -/
theorem guard_iff {q : Prop} [Decidable q] {u : Unit} : (guard q : Option Unit) = some u ↔ q := by
  by_cases h : q <;> simp [guard, h]

/-- A candidate that is kept only if it passes its check is the result exactly if the claim `P`
holds: the check implies `P`, and `P` determines the candidate and passes the check. -/
theorem resolved {R : α → Prop} [DecidablePred R] {P : Prop} (sound : R a → P)
    (complete : P → o = some a ∧ R a) : (o.bind fun b => if R b then some b else none) = some a ↔ P := by
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨_, _, ok, same⟩ => sound (same ▸ ok), fun h => ⟨a, (complete h).1, (complete h).2, rfl⟩⟩

/-- A search by a key that no two entries share finds the entry itself. -/
theorem find_unique [BEq β] [LawfulBEq β] {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → a ∈ l → l.find? (fun x => f x == f a) = some a
  | x :: l, unique, mem => by
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · rw [List.find?_cons_of_neg, find_unique unique mem]
      exact fun same => fresh (beq_iff_eq.mp same ▸ List.mem_map_of_mem mem)

/-- An answer under a condition on the request alone, such as its rules version. -/
theorem versioned {q : Prop} [Decidable q] {f : α → Option β} {b : β} :
    (o.bind fun a => if q then f a else none) = some b ↔ q ∧ ∃ a, o = some a ∧ f a = some b := by
  by_cases h : q <;> simp [h, Option.bind_eq_some_iff]

variable {c : Compiled} {sem : LibfuncSem} {mem : Memory} {s t : Registers} {n b : Nat}
  {xs ys : List Value} {answer : MathUnsigned.Answer}

/-- The branch and outputs of a run are related to its inputs. -/
theorem _root_.HairyCairoSpec.Refine.Compiled.Outcome.rel (h : c.Outcome sem mem s t n xs b ys) :
    sem.rel b xs ys :=
  let ⟨_, _, _, _, _, _, _, related⟩ := h
  related

/-- If the relation has one exact answer, then every run that has an outcome gives that answer. -/
theorem _root_.HairyCairoSpec.Refine.MathUnsigned.Exact.outcome (exact : MathUnsigned.Exact sem xs answer)
    (run : ∃ b ys, c.Outcome sem mem s t n xs b ys) :
    c.Outcome sem mem s t n xs answer.branch answer.outputs := by
  obtain ⟨_, _, out⟩ := run
  obtain ⟨rfl, rfl⟩ := (exact.iff _ _).mp out.rel
  exact out

/-- If the relation admits one answer only, then the typed rule evaluates to it, with the types that
the rule declares for its branch. -/
theorem _root_.HairyCairoSpec.Refine.TypedFlow.Rule.exact {sem : ExecSem} (r : TypedFlow.Rule sem)
    (typed : TypedFlow.Typed r.inputs xs)
    (only : ∀ b' ys', (sem ⟨fun _ => none, 0⟩).rel b' xs ys' ↔ b' = b ∧ ys' = ys) :
    r.eval xs = (b, ys) ∧ ∃ ts, r.outputs[b]? = some ts ∧ TypedFlow.Typed ts ys := by
  obtain ⟨ts, branch, good, valid⟩ := r.valid _ typed
  obtain ⟨rfl, rfl⟩ := (only _ _).mp (valid _).2.2
  exact ⟨rfl, ts, branch, good⟩

/-- A directly lowered builder refines the relation that its semantics gives in every heap. -/
theorem _root_.HairyCairoChecker.Impl.refines {i : Impl} {sem : HeapSem} {T : Int}
    {ins : List RefExpr} (helper : i.helper = none) (account : i.account = none)
    (same : ∀ R, i.sem R = sem R.heap) (built : i.build T ins = some c) : c.ImplementsH sem ins := by
  have proof := Impl.direct_sound helper account built 0
  rwa [funext fun H => same ⟨H, 0⟩] at proof

end HairyCairoChecker.Math
