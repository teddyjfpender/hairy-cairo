import HairyCairoChecker.Improve.Excerpt
import HairyCairoChecker.Improve.Realized

/-! # Is an original in the class whose CASM can carry a property?

`repeats` runs the checks of `Repeats` on a pair of programs and on the original compiled by itself. If it answers, Lean has
the proof, and `carried` is the theorem for these files. `Grips.propose` finds the table for the check of the paths. Nothing
about it is trusted. -/

namespace HairyCairoChecker.Improve

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Listing Row)
open HairyCairoChecker.V1 (Casm Cert)

/-- What two grips both allow. -/
private def weaken : Grip → Grip → Grip
  | .same, g | g, .same => g
  | .tagged g, .tagged h => .tagged (weaken g h)
  | _, _ => .any

private abbrev Table := Std.HashMap Nat (Nat × List (Nat × Grip)) × Std.HashMap Nat (List Grip)

/-- One pass over the rows. The function of a statement is the number of its first statement here. -/
private def pass (kinds : Nat → Option Kind) (p : Listing) (T : Table) : Table := Id.run do
  let mut (here, rets) := T
  for i in List.range p.rows.size do
    let some (f, G) := here[i]? | continue
    let some r := p.rows[i]? | continue
    let G : Refine.Env Grip := G
    let land (here : Std.HashMap Nat (Nat × List (Nat × Grip))) (f : Nat) (G : Refine.Env Grip) (t : Nat) :=
      match here[t]? with
      | none => here.insert t (f, (List.map (·.1) G).eraseDups.filterMap fun x => (G.find? x).map (x, ·))
      | some (g, H) => here.insert t (g, H.filterMap fun (x, h) => (G.find? x).map fun g => (x, weaken g h))
    match r with
    | .op lib _ args brs =>
      let (some k, some gs) := (kinds lib, G.get args) | continue
      for ((t, xs), b) in brs.zipIdx do
        if let some hs := k.after (brs.length == 1) gs b xs.length then
          here := land here f ((G.drop args).setAll xs hs) t
    | .call entry ps args xs =>
      let some gs := G.get args | continue
      here := land here entry (.ofList ps gs) entry
      if let some out := rets[entry]? then here := land here f ((G.drop args).setAll xs out) (i + 1)
    | .ret args =>
      let some gs := G.get args | continue
      rets := rets.insert f (match rets[f]? with | some hs => List.zipWith weaken gs hs | none => gs)
    | .skip t => here := land here f G t
  return (here, rets)

/-- A table for `Grips.ok`, from the entry points. -/
def _root_.HairyCairoSpec.Improve.Grips.propose (kinds : Nat → Option Kind) (p : Listing) : Grips := Id.run do
  let mut T : Table := ({}, {})
  for (e, ps) in p.funcs do T := (T.1.insert e (e, ps.map fun x => (x, .same)), T.2)
  -- Each pass that changes something adds a statement or weakens a grip. A table that is not final fails the check.
  for _ in List.range (4 * p.rows.size + 16) do
    let U := pass kinds p T
    if U.1.toList == T.1.toList && U.2.toList == T.2.toList then break
    T := U
  return ⟨(Array.range p.rows.size).map (T.1[·]?), (Array.range p.rows.size).map (T.2.getD · [])⟩

/-- Every result of an entry point is the same in all runs. -/
def Join.settledBy (J : Join) (T : Grips) : Bool :=
  J.pair.new.listing.funcs.all fun (e, _) => match T.here[e]? with
    | some (some (f, _)) => (T.result f).all (· == .same)
    | _ => true

/-- Then a run may be read in any way. -/
theorem Join.settledBy.reads {J : Join} {T : Grips} (h : J.settledBy T = true) (dec : List Val → Ending) : Reads J T dec := by
  intro j e ps named f G here vs ws rel
  have one := Array.all_eq_true_iff_forall_mem.mp h _ (Array.mem_of_getElem? named)
  simp only [here] at one
  rw [rel.eq one]

/-- **Run the checks.** `x` compares the optimized program with the original, `x₀` the original with itself, and `c`, `cert` and
`table` belong to the original. The typing gate answers for every call. -/
def repeats (x x₀ : Optimized) (c : Casm) (cert : Cert) (table : Gas.Costs) :
    Except String { T : Grips // Repeats x x₀ c cert T } := do
  let ⟨(_, A), _, covered⟩ ← V1.Target.enroll x₀.join.code c cert table
  let T := Grips.propose (kindOf x.join x₀.join) x₀.join.pair.new.listing
  if gas : A.md.gas = x₀.join.md.gas then
  if usages : A.md.usages = x₀.join.md.usages then
  if inside : V1.Target.contained x₀.join.code ⟨c, cert, x₀.join.md, x₀.report⟩ = true then
  if planned : V1.Target.planned x₀.join.code ⟨c, cert, x₀.join.md, x₀.report⟩ = true then
  if still : x₀.join.still x₀.types = true then
  if same : x.join.repeats x₀.join T = true then
    return ⟨T, inside, planned, fun i => by
      obtain ⟨o, -, a⟩ := covered.admitted.answers i
      have md : A.md = x₀.join.md := by
        generalize A.md = m at gas usages
        cases m; cases h : x₀.join.md
        rw [h] at gas usages
        cases gas; cases usages; rfl
      exact ⟨_, md ▸ a⟩, still, same⟩
  else throw "OBL-REPEAT: two runs of the original may differ, or it is another original"
  else throw "OBL-REPEAT: a system call, a dictionary, a builtin, an open type or an argument outside the class"
  else throw "OBL-REPEAT: an operation without a plan"
  else throw "OBL-REPEAT: control flow"
  else throw "OBL-REPEAT: other prices of builtins"
  else throw "OBL-REPEAT: other gas amounts"

/-- What `repeats` gives for files: each property of all accepted runs of the CASM of `own` is one of `next`. -/
def Accepted.Carries (own next : Accepted) : Prop := ∀ (dec : List Val → Ending) (ψ : Told),
  own.pair.join.EveryRun own.pair.types own.casm own.cert own.pair.report (Tells dec ψ) →
    next.pair.join.EveryRun next.pair.types next.casm next.cert next.pair.report (Tells dec ψ)

/-- **From files to the theorem.** `own` is the original as its own successor, and `next` the optimized program as a successor of
the original. -/
theorem Accepted.carries {own next : Accepted} {T : Grips} (h : Repeats next.pair own.pair own.casm own.cert T)
    (settled : own.pair.join.settledBy T = true) : own.Carries next := fun dec _ told =>
  next.valid.from_original own.valid h (Join.settledBy.reads settled dec) told

end HairyCairoChecker.Improve
