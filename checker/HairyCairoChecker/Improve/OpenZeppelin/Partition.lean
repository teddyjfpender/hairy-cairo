import HairyCairoChecker.Improve.Outline

/-! # Exhaustive kernel checks in bounded batches

A batch fixes some branch choices. At a selected edge it consumes
one bit and follows the edge exactly when its label matches. Calls
that return before reaching the selected statement are checked in both
batches. If two complementary batches pass, the shorter prefix passes.
With no bits left, passing is equivalent to the original path check.

The selected statement numbers affect evaluation cost only. No premise
about the number of branches or the feasibility of any path is needed. -/

namespace HairyCairoChecker.Improve.OpenZeppelin.Partition

open HairyCairoChecker.Improve.Paths
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Simulation (Row)

/-! ## One step of the existing path explorer, before concatenating paths -/

private inductive Step where
  | next (s : Place)
  | finish (ps : Option (List Path))

private inductive Plan where
  | one (step : Step)
  | fork (go : Nat → Nat → List Nat → Step) (brs : List (Nat × List Nat))

private def plan (P : Excerpt) (s : Place) : Plan :=
  match P.code.at s.pc with
  | none => .one (.finish none)
  | some (.skip t) => .one (.next { s with pc := t })
  | some (.call entry ps args xs) => match s.env.get args with
    | none => .one (.finish none)
    | some vs => .one (.next { s with pc := entry, env := .ofList ps vs, stack := ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack })
  | some (.ret args) => match s.env.get args with
    | none => .one (.finish none)
    | some vs => match s.stack with
      | [] => .one (.finish (some [⟨s.facts, s.asks.reverse, vs⟩]))
      | f :: k => .one (.next { s with pc := f.pc, env := f.saved.setAll f.results vs, stack := k })
  | some (.op lib _ args brs) => match libIn P.libs lib, s.env.get args with
    | some l, some vs =>
      let on (t : Nat) (xs : List Nat) (outs : List Term) := { s with pc := t, env := (s.env.drop args).setAll xs outs }
      match l.decl, l.impl with
      | .syscall _, some (.syscallFrame op) => if l.gives.isEmpty then .one (.finish none) else .fork (fun b t xs =>
          .next { on t xs (l.results s.asks.length b xs.length) with
            asks := ⟨op, List.zipWith sent (l.takes.drop 2) (vs.drop 2), b == 0⟩ :: s.asks }) brs
      | .syscall _, _ => .one (.finish none)
      | _, _ => .fork (fun b t xs => match act l vs b with
          | .never => .finish (some [])
          | .gives outs fs =>
            if outs.length = xs.length then
              if fs.any fun f => s.facts.contains f.no then .finish (some [])
              else .next { on t xs outs with facts := fs.filter (!s.facts.contains ·) ++ s.facts }
            else .finish none
          | .unknown => .next (on t xs (List.replicate xs.length .any))) brs
    | _, _ => .one (.finish none)

private def Step.paths (go : Place → Option (List Path)) : Step → Option (List Path)
  | .next s => go s
  | .finish ps => ps

private def Plan.paths (next : Place → Option (List Path)) : Plan → Option (List Path)
  | .one e => e.paths next
  | .fork go brs => branches (fun b t xs => (go b t xs).paths next) 0 brs

private theorem plan_paths (P : Excerpt) (s : Place) (n : Nat) :
    (plan P s).paths (explore P n) = explore P (n+1) s := by
  rw [Paths.explore, plan]
  cases P.code.at s.pc with
  | none => rfl
  | some row =>
    cases row with
    | skip => rfl
    | call _ _ args _ => dsimp only; cases s.env.get args <;> rfl
    | ret args => dsimp only; cases s.env.get args <;> cases s.stack <;> rfl
    | op lib _ args brs =>
      dsimp only
      cases libIn P.libs lib with
      | none => rfl
      | some l =>
        cases s.env.get args with
        | none => rfl
        | some vs =>
          dsimp only
          cases l.decl
          case syscall =>
            cases l.impl with
            | none => rfl
            | some i => cases i <;> first | rfl | dsimp only; split <;> rfl
          all_goals
            dsimp only [Plan.paths]
            congr 1
            funext b t xs
            cases act l vs b
            · rfl
            · dsimp only
              split
              · split <;> rfl
              · rfl
            · rfl

/-! ## Check an individual batch -/

private def check (o : Outline) : Option (List Path) → Bool
  | none => false
  | some ps => ps.all fun p => follows p.facts p.result.getLast? o 0 p.asks

private def Step.test (o : Outline) (next : Place → Bool) : Step → Bool
  | .next s => next s
  | .finish ps => check o ps

private def each (f : Nat → Nat → List Nat → Bool) : Nat → List (Nat × List Nat) → Bool
  | _, [] => true
  | b, (t,xs) :: rest => f b t xs && each f (b+1) rest

private def route (next : List Bool → Bool) (b : Bool) : List Bool → Bool
  | [] => next []
  | choice :: rest => if choice == b then next rest else true

private def run (o : Outline) (P : Excerpt) (select : Nat → Nat → Option Bool) : Nat → Place → List Bool → Bool
  | 0, _, _ => false
  | n+1, s, mask => match plan P s with
    | .one e => e.test o (fun q => run o P select n q mask)
    | .fork go brs => each (fun b t xs =>
        let step := fun tail => (go b t xs).test o (fun q => run o P select n q tail)
        match select s.pc b with
        | some label => route step label mask
        | none => step mask) 0 brs

/-- The check restricted to one part of the tree. -/
def batch (o : Outline) (P : Excerpt) (fuel : Nat) (select : Nat → Nat → Option Bool) (mask : List Bool) : Bool :=
  run o P select fuel ⟨P.start.1, .ofList P.start.2 (entryArgs P.start.2.length), [], [], []⟩ mask

/-! ## Equality with the full check -/

private theorem check_each (o : Outline) (go : Nat → Nat → List Nat → Option (List Path))
    (b : Nat) (bs : List (Nat × List Nat)) :
    check o (branches go b bs) = each (fun i t xs => check o (go i t xs)) b bs := by
  induction bs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,v⟩ := x
    rw [branches, each, ← ih]
    cases go b t v <;> cases branches go (b+1) xs <;> simp [check, List.all_append]

private theorem run_all (o : Outline) (P : Excerpt) (select : Nat → Nat → Option Bool) (n : Nat) (s : Place) :
    run o P select n s [] = check o (Paths.explore P n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have one (a : Step) : a.test o (fun q => run o P select n q []) = check o (a.paths (Paths.explore P n)) := by
      cases a with
      | next q => exact ih q
      | finish _ => rfl
    rw [run, ← plan_paths]
    cases plan P s with
    | one a => exact one a
    | fork go brs =>
      rw [Plan.paths, check_each]
      dsimp only
      congr 1
      funext b t xs
      cases select s.pc b <;> exact one (go b t xs)

/-- A passing unfiltered run implies the original kernel claim. -/
theorem covers {o : Outline} {P : Excerpt} {fuel : Nat} {select : Nat → Nat → Option Bool}
    (pass : batch o P fuel select [] = true) : o.covers P fuel = true := by
  rw [batch, run_all] at pass
  unfold Outline.covers
  change check o (P.paths fuel (entryArgs P.start.2.length)) = true at pass
  cases hs : P.paths fuel (entryArgs P.start.2.length) <;> rw [hs] at pass <;> exact pass

/-! ## Reassemble the two complementary subtrees at each split -/

private def Complete (f : List Bool → Bool) : Prop :=
  ∀ bits, f bits = (f (bits ++ [true]) && f (bits ++ [false]))

private theorem complete_step (o : Outline) (f : Place → List Bool → Bool) (h : ∀ s, Complete (f s))
    (e : Step) : Complete (fun bits => e.test o (fun s => f s bits)) := by
  cases e with
  | next s => exact h s
  | finish ps => intro bits; simp [Step.test]

private theorem complete_route (next : List Bool → Bool) (h : Complete next) (b : Bool) :
    Complete (route next b) := by
  intro bits
  cases bits with
  | nil => cases b <;> simp [route]
  | cons choice bits =>
    simp only [route, List.cons_append]
    split
    · exact h bits
    · rfl

private theorem complete_each (f : Nat → Nat → List Nat → List Bool → Bool)
    (h : ∀ i t xs, Complete (f i t xs)) (b : Nat) (brs : List (Nat × List Nat)) :
    Complete (fun bits => each (fun i t xs => f i t xs bits) b brs) := by
  induction brs generalizing b with
  | nil => intro bits; rfl
  | cons p rest ih =>
    obtain ⟨t,xs⟩ := p
    intro bits
    simp only [each]
    have more := ih (b+1) bits
    dsimp only at more
    rw [h b t xs bits,more]
    ac_rfl

private theorem complete_run (o : Outline) (P : Excerpt) (select : Nat → Nat → Option Bool) (n : Nat) (s : Place) :
    Complete (run o P select n s) := by
  induction n generalizing s with
  | zero => intro bits; rfl
  | succ n ih =>
    intro bits
    simp only [run]
    cases plan P s with
    | one a => exact complete_step o _ ih a bits
    | fork go brs =>
      let test := fun i t xs bs => (go i t xs).test o (fun q => run o P select n q bs)
      refine complete_each (fun i t xs bs => match select s.pc i with
          | some c => route (test i t xs) c bs
          | none => test i t xs bs) ?_ 0 brs bits
      intro i t xs
      cases select s.pc i with
      | none => exact complete_step o _ ih (go i t xs)
      | some c => exact complete_route _ (complete_step o _ ih (go i t xs)) c

/-- Complementary next decisions exhaust all paths, including paths on
which the selected statement is never reached. -/
theorem combine {o : Outline} {P : Excerpt} {fuel : Nat} {select : Nat → Nat → Option Bool} {bits : List Bool}
    (left : batch o P fuel select (bits ++ [true]) = true)
    (right : batch o P fuel select (bits ++ [false]) = true) :
    batch o P fuel select bits = true := by
  rw [batch, complete_run o P select fuel _ bits]
  exact Bool.and_eq_true_iff.mpr ⟨left,right⟩

end HairyCairoChecker.Improve.OpenZeppelin.Partition
