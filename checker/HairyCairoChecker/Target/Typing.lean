import HairyCairoChecker.SierraCasm.Progress

/-! # The typing gate of the whole-program claims

Two analyses can type a whole program: unique raw results (`Automatic.check`), or one outcome per
call whose panic payload has a free address (`AutomaticOutcome.check`). These are the analyses and
modes of `Semantic.check`. The gate here is stated apart, because its claims need the typed paths.

The result types come from the declarations (`declaredPost`). `AutomaticOutcome` prefers a few named
layouts, which look at the identifier of a result and not at its name. So this gate also asks for
declarations that `AutomaticBook.panics` can read (`named`), whichever layout typed the program.

In a program that can panic every user type needs its name, whose hash must be its identifier, so
Sierra without debug names is refused. A panic result must be named `core::panics::PanicResult::<…>`.
The type argument inside that name is not compared with the declared type. Every statement below is
about the declared type.
-/

namespace HairyCairoChecker.V1.Target.Typing

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- Every user type has a name whose hash is its identifier, no type is declared twice, and every panic
result is the type of `core::panics`. -/
def named (p : V1.Sierra) : Bool := (AutomaticBook.panics p).isSome

/-- The result types of `f` that its declarations give. Nothing for a program that is not `named`. -/
def declaredPost (p : V1.Sierra) (f : SFunc) : Option Post :=
  if named p then AutomaticOutcome.post p f else none

/-- Which analysis typed every function. The mode is the only difference between the two claims. -/
inductive Accepted (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (r : Report) :
    Semantic.Mode → Prop where
  /-- Raw results are unique. -/
  | deterministic (ok : Automatic.check p c t md = .ok r) : Accepted p c t md r .deterministic
  /-- The outcome is unique. The address of a panic payload is free. -/
  | family (ok : AutomaticOutcome.check p c t md true = .ok r) (names : named p = true) :
    Accepted p c t md r .family

/-- Type every function. Acceptance carries the proof. -/
def check (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) :
    Except String {x : Semantic.Mode × Report // Accepted p c t md x.2 x.1} :=
  match unique : Automatic.check p c t md with
  | .ok r => .ok ⟨(.deterministic, r), .deterministic unique⟩
  | .error first =>
    match family : AutomaticOutcome.check p c t md true with
    | .ok r =>
      if names : named p = true then .ok ⟨(.family, r), .family family names⟩
      else .error s!"OBL-TARGET-TYPE: {first} / a type without its own name, or declared twice"
    | .error second => .error s!"OBL-TARGET-TYPE: {first} / {second}"

/-- The outcomes that the declared result types of `f` allow. Independent of CASM and of the gas
amounts. -/
def Allowed (p : V1.Sierra) (f : SFunc) (o : Outcome) : Semantic.Mode → Prop
  | .deterministic =>
    ∃ vs types, o = .success vs ∧ Automatic.outputDomains p f = some types ∧ Typed types vs
  | .family => ∃ goal, declaredPost p f = some goal ∧ goal.Admit o

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {r : Report} {mode : Semantic.Mode}
  {f : SFunc} {args : List Sierra.Value} {o : Outcome}

/-- The grouped cells select one allowed outcome. -/
theorem Allowed.unique {z : Outcome} {x y : Felt} (a : Allowed p f o mode) (b : Allowed p f z mode)
    (same : o.render x = z.render y) : o = z := by
  cases mode with
  | deterministic =>
    obtain ⟨_, _, rfl, _⟩ := a
    obtain ⟨_, _, rfl, _⟩ := b
    exact congrArg _ same
  | family =>
    obtain ⟨g, hg, ao⟩ := a
    obtain ⟨k, hk, bz⟩ := b
    cases Option.some.inj (hg.symm.trans hk)
    exact AutomaticOutcome.unambiguous ao bz same

/-- The kernel accepted, and every function has a legal input. -/
theorem Accepted.complete (h : Accepted p c t md r mode) :
    checkComplete p c t md = .ok r ∧ p.funcs ≠ [] ∧
      ∀ g ∈ p.funcs, ∃ xs, Automatic.Admissible p g xs := by
  cases h with
  | deterministic ok => exact ⟨Automatic.complete ok, Automatic.nonvacuous ok⟩
  | family ok _ => exact ⟨AutomaticOutcome.complete ok, AutomaticOutcome.nonvacuous ok⟩

/-- **Every legal call has one allowed outcome.** In every context each path is typed and ends, and
the returns are exactly the forms of that outcome. -/
theorem Accepted.sound (h : Accepted p c t md r mode) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) :
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧
    ∃ o, Allowed p f o mode ∧ ∀ H,
      AllPaths (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) ∧
      ∀ ys, Returns (strictMeaning p md) H f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) ys ↔ ∃ x, ys = o.render x := by
  cases h with
  | deterministic ok =>
    obtain ⟨sizes, o, allowed, exact, _⟩ := (Semantic.Accepted.deterministic ok).sound hf ha
    exact ⟨sizes, o, allowed, fun H => ⟨(Semantic.Accepted.deterministic ok).tree hf ha H, (exact H).2⟩⟩
  | family ok names =>
    obtain ⟨sizes, _, o, eval, ⟨goal, post, fits⟩, -⟩ :=
      AutomaticOutcome.progress ok hf ha ⟨fun _ => none, 0⟩
    have runs := fun H => (AutomaticOutcome.evaluate_sound eval H).2.2
    exact ⟨sizes, o, ⟨goal, by simp [declaredPost, names, post], fits⟩, fun H => ⟨(runs H).allPaths, (runs H).exact⟩⟩

end HairyCairoChecker.V1.Target.Typing
