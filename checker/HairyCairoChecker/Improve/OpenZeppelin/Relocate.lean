import HairyCairoChecker.Improve.OpenZeppelin.Outlines

/-! # Path coverage under a change of statement numbers

The two transfer-from selectors have separate copies of the same Sierra
wrapper. Check its rows, jumps, continuations and library table directly.
The bodies of the other functions are shared. This saves a second kernel
reduction of the same 486 paths. No equivalence of compiled code or gas
prices is assumed. Both entry points still have their own `reads` premise.
-/

namespace HairyCairoChecker.Improve.OpenZeppelin.Relocate

open HairyCairoChecker.Improve.Paths
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Simulation (Row)

variable (f : Nat → Nat)

private def arm (p : Nat × List Nat) : Nat × List Nat := (f p.1, p.2)

private def row : Row → Row
  | .skip t => .skip (f t)
  | .op l i args brs => .op l (f i) args (brs.map (arm f))
  | .call entry ps args xs => .call (f entry) ps args xs
  | .ret args => .ret args

private def copied (dst : Rows) : Rows → Bool
  | .leaf a rows => rows.zipIdx.all fun (r,k) =>
      let i := a + k
      dst.at (f i) == some (row f r) && f (i+1) == f i+1
  | .node _ lo hi => copied dst lo && copied dst hi

private theorem lookup {dst src : Rows} {i : Nat} {r : Row}
    (ok : copied f dst src = true) (at_ : src.at i = some r) :
    dst.at (f i) = some (row f r) ∧ f (i+1) = f i+1 := by
  induction src with
  | leaf a rows =>
    rw [Rows.at] at at_
    split at at_
    · rename_i h
      rw [copied, List.all_eq_true] at ok
      have passed := ok (r, i-a) (List.mem_zipIdx_iff_getElem?.mpr at_)
      simpa [Nat.add_sub_of_le h] using passed
    · cases at_
  | node cut lo hi left right =>
    rw [copied, Bool.and_eq_true] at ok
    rw [Rows.at] at at_
    split at at_
    · exact left ok.1 at_
    · exact right ok.2 at_

private def place (s : Place) : Place :=
  { s with pc := f s.pc, stack := s.stack.map fun c => { c with pc := f c.pc } }

private theorem arms (g g' : Nat → Nat → List Nat → Option (List Path))
    (step : ∀ b t xs ps, g b t xs = some ps → g' b (f t) xs = some ps)
    (b : Nat) (bs : List (Nat × List Nat)) (ps : List Path) (h : branches g b bs = some ps) :
    branches g' b (bs.map (arm f)) = some ps := by
  induction bs generalizing b ps with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨t,xs⟩ := p
    rw [branches] at h
    cases test : g b t xs with
    | none => rw [test] at h; cases h
    | some qs =>
      cases more : branches g (b+1) rest with
      | none => rw [test,more] at h; cases h
      | some rs =>
        rw [test,more] at h
        rw [List.map_cons, arm, branches, step b t xs qs test, ih _ _ more]
        exact h

private theorem paths {P Q : Excerpt} (libs : Q.libs = P.libs)
    (ok : copied f Q.code P.code = true) (n : Nat) (s : Place) (ps : List Path)
    (h : Paths.explore P n s = some ps) : Paths.explore Q n (place f s) = some ps := by
  induction n generalizing s ps with
  | zero => cases h
  | succ n ih =>
    rw [Paths.explore] at h ⊢
    cases at_ : P.code.at s.pc with
    | none => rw [at_] at h; cases h
    | some r =>
      obtain ⟨here,next⟩ := lookup f ok at_
      rw [at_] at h
      rw [place]
      dsimp only
      rw [here]
      cases r with
      | skip t => exact ih {s with pc := t} ps h
      | call entry params args xs =>
        dsimp only [row] at h ⊢
        cases hv : s.env.get args with
        | none => rw [hv] at h; cases h
        | some vs =>
          rw [hv] at h
          have e := ih { s with
            pc := entry, env := .ofList params vs, stack := ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack} ps h
          simp only [place, List.map_cons, next] at e
          exact e
      | ret args =>
        dsimp only [row] at h ⊢
        cases hv : s.env.get args with
        | none => rw [hv] at h; cases h
        | some vs =>
          rw [hv] at h
          cases hs : s.stack with
          | nil => rw [hs] at h; exact h
          | cons c k =>
            rw [hs] at h
            exact ih {s with pc := c.pc, env := c.saved.setAll c.results vs, stack := k} ps h
      | op lib i args brs =>
        dsimp only [row] at h ⊢
        rw [libs]
        cases hl : libIn P.libs lib with
        | none => rw [hl] at h; cases h
        | some l =>
          rw [hl] at h
          cases hv : s.env.get args with
          | none => rw [hv] at h; cases h
          | some vs =>
            rw [hv] at h
            dsimp only at h ⊢
            cases hd : l.decl
            case syscall =>
              rw [hd] at h
              cases hi : l.impl with
              | none => rw [hi] at h; cases h
              | some imp =>
                rw [hi] at h
                cases imp <;> try cases h
                rename_i op
                dsimp only at h ⊢
                split at h <;> rename_i hg
                · cases h
                rw [ite_eq_right hg]
                refine arms f _ _ ?_ _ _ _ h
                intro b t xs qs g
                exact ih { s with
                  pc := t, env := (s.env.drop args).setAll xs (l.results s.asks.length b xs.length)
                  asks := ⟨op, List.zipWith sent (l.takes.drop 2) (vs.drop 2), b == 0⟩ :: s.asks } qs g
            all_goals
              rw [hd] at h
              dsimp only at h ⊢
              refine arms f _ _ ?_ _ _ _ h
              intro b t xs qs g
              cases he : act l vs b <;> rw [he] at g
              · exact g
              · rename_i outs fs
                dsimp only at g ⊢
                split at g <;> rename_i len
                · rw [ite_eq_left len]
                  split at g <;> rename_i hit
                  · rw [ite_eq_left hit]; exact g
                  · rw [ite_eq_right hit]
                    exact ih { s with
                      pc := t, env := (s.env.drop args).setAll xs outs
                      facts := fs.filter (!s.facts.contains ·) ++ s.facts} qs g
                · cases g
              · exact ih {s with pc := t, env := (s.env.drop args).setAll xs (List.replicate xs.length .any)} qs g

-- The wrapper starts at 955 and is copied at 1879. The first shared
-- helper starts at 2431. The proof checks the translation on every row.
private def shift (i : Nat) : Nat := if i < 1879 then i + (1879 - 955) else i

private theorem shifted : copied shift transferFromCamelCode.code transferFromCode.code = true := by
  decide +kernel

/-- Every symbolic path of the second selector is checked by coverage of
the first, with a kernel-checked relocation of the wrapper. -/
theorem camel {o : Outline} {n : Nat} (h : o.covers transferFromCode n = true) :
    o.covers transferFromCamelCode n = true := by
  unfold Outline.covers at h ⊢
  cases actual : transferFromCode.paths n (entryArgs transferFromCode.start.2.length) with
  | none => rw [actual] at h; cases h
  | some ps =>
    rw [actual] at h
    have shiftedPaths : transferFromCamelCode.paths n (entryArgs transferFromCamelCode.start.2.length) = some ps :=
      paths shift (P := transferFromCode) (Q := transferFromCamelCode) rfl shifted n
        ⟨transferFromCode.start.1, .ofList transferFromCode.start.2 (entryArgs transferFromCode.start.2.length), [], [], []⟩ ps actual
    rw [shiftedPaths]
    exact h

end HairyCairoChecker.Improve.OpenZeppelin.Relocate
