import HairyCairoChecker.Improve.Build

/-! # The verdict on an improvement

`improves` builds a graph and checks it with `HairyCairoSpec.Improve.accepts`. `improves_sound` is
the theorem behind an accepted run. It concerns the value-level meaning of the two Sierra programs
in `HairyCairoSpec.Improve.Values`, for every input, budget, builtin price, host and prover. -/

namespace HairyCairoChecker.Improve

open HairyCairoSpec.Improve
open HairyCairoSpec.EndToEnd (Ending)

/-- Paths of a replaced function are followed for at most this many statements. -/
def fuel : Nat := 256

/-- Numbers for a report. No claim depends on them. -/
structure Summary where
  /-- Nodes of the graph. -/
  nodes : Nat
  /-- Replaced functions. -/
  swaps : Nat
  /-- Replaced calls. -/
  sites : Nat
  /-- The function ids of the entry points. The claim is about these and what they call. -/
  entries : List Nat

/-- The claim in words. `improves_sound` is the exact form. -/
def claim : String :=
  "never costs more in value-level Sierra up to where the old program runs out of gas"

/-- The verdict in words. -/
def Summary.text (r : Summary) : String :=
  s!"{claim} ({r.entries.length} entry points, {r.nodes} pairs of statements, {r.sites} replaced \
    calls, {r.swaps} replaced functions)"

/-- Accept `x.new` as an improvement of `x.old`, or say why not. -/
def improves (x : Pair) : Except String Summary := do
  let g ← plan x
  if !g.refusals.isEmpty then
    let gas (r : Refusal) := r.short.headD 0
    let worst := g.refusals.foldl (fun a r => if gas a < gas r then r else a) g.refusals[0]!
    let amount := if 0 < gas worst then s!"{gas worst} gas" else "uses of a builtin"
    throw s!"OBL-IMPROVE: can cost more at {g.refusals.size} places, by up to {amount} \
      at {worst.site}"
  if accepts Rules.library x.decl x.old.listing x.new.listing x.old.tariff x.new.tariff Laws.library g.swaps
      g.nodes fuel g.entries then
    return ⟨g.nodes.size, g.swaps.size, g.nodes.foldl (fun n s => match s.tag with
      | .swap .. => n + 1
      | _ => n) 0, x.roots⟩
  else
    let bad := g.nodes.find? fun n =>
      !Node.ok Rules.library x.decl x.old.listing x.new.listing x.old.tariff x.new.tariff Laws.library g.swaps
        g.nodes n
    let site := match bad with
      | some n => s!" at {x.site n.src n.tgt}"
      | none => ""
    throw s!"OBL-IMPROVE: the checker rejects the graph{site}"

/-- **An accepted program never costs more, up to where the old program runs out of gas.** Beyond
that point the new program may run on and use more. For each meaning `o` of the operations that the
verifier does not interpret, each price `π` of the builtins and each set `D` of inputs: every run
of the new program has a run of the old one with the same requests, replies, ending and data and
no more gas left at any point, up to where the old one lacks gas (`Cheaper`), and each successful
honest run of the old program is one of the new program (`Realizes`). -/
theorem improves_sound {x : Pair} {r : Summary} (h : improves x = .ok r) {o : Others}
    (shaped : o.Shaped x.decl) (π : Nat → Nat) (decode : List Val → Ending) (D : Input Val → Prop)
    (σ : Starved) :
    Cheaper σ (fun i => Lossless σ i.1.host)
        (level (model o x.decl) decode D (x.old.tariff.price π))
        (level (model o x.decl) decode D (x.new.tariff.price π)) x.old.listing x.new.listing ∧
      Realizes σ (fun i => Lossless σ i.1.host)
        (level (model o x.decl) decode D (x.old.tariff.price π))
        (level (model o x.decl) decode D (x.new.tariff.price π)) x.old.listing x.new.listing := by
  unfold improves at h
  cases hp : plan x with
  | error e => simp [hp, Bind.bind, Except.bind] at h
  | ok g =>
    simp only [hp, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · rename_i ok
        exact ⟨(accepted ok shaped π decode).cheaper, (accepted ok shaped π decode).realizes⟩
      · cases h

/-- The verdict for a machine: what is claimed, up to where, for which functions, and why. -/
def Summary.toJson (r : Summary) : Lean.Json := .mkObj [
  ("claim", "never costs more"), ("semantics", "value-level Sierra"),
  ("until", "the old program runs out of gas"), ("entries", Lean.toJson r.entries),
  ("theorem", toString ``improves_sound)]

end HairyCairoChecker.Improve
