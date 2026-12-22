import HairyCairoSpec.Refine.AutomaticBookCalls
import HairyCairoSpec.Refine.AutomaticInterval

/-! # Facts that show an argument getting smaller

Without gas, a recursive call is accepted when one unsigned argument falls, or rises
towards the top of its type. These rules carry the needed facts through copies, casts,
trims, constants and the actual subtraction and addition relations. -/

namespace HairyCairoSpec.Refine.TypedFlow.Book

open HairyCairoSpec.Sierra

variable {G : Gauge} {n : Nat} {V W : Env Value} {fs : List Fact} {ins : List Ty}
  {outs : List (List Ty)}

private theorem last {x : Nat} {v : Value} (E : Env Value) : (E.set x v).find? x = some v := by
  rw [Env.find?_set, ite_eq_left rfl]

/-- Both copies keep the facts of the original. -/
theorem Moves.copy {x y z t : Nat} (ne : y ≠ z) :
    Moves (fun _ => duplicate) G ins outs [x] [(t,[y,z])] fs fun _ =>
      fs.flatMap (Fact.renamed x y) ++ (fs.flatMap (Fact.renamed x z) ++ after [x] [y,z] fs) := by
  intro n H V vs b ys ts t' xs he _ rel _ _ hb _ known
  obtain ⟨rfl, v, rfl, rfl⟩ := rel
  cases hb
  have hx : V.find? x = some v := (get_index (k := 0) he rfl).symm
  refine .append (known.renamed ?_) (.append (known.renamed ?_) (known.after _ _ _))
  · show (((V.drop [x]).set y v).set z v).find? y = _
    rw [Env.find?_set, ite_eq_right ne, last, hx]
  · show (((V.drop [x]).set y v).set z v).find? z = _
    rw [last, hx]

/-- A cast keeps its cell. -/
theorem Moves.cast {x y t : Nat} :
    Moves (fun _ => passthrough) G ins outs [x] [(t,[y])] fs
      fun _ => fs.flatMap (Fact.renamed x y) ++ after [x] [y] fs := by
  intro n H V vs b ys ts t' xs he _ rel _ _ hb len known
  obtain ⟨rfl, rfl⟩ := rel
  cases hb
  match ys, len with
  | [v], _ =>
    refine .append (known.renamed ?_) (known.after _ _ _)
    show ((V.drop [x]).set y v).find? y = _
    rw [last]
    exact get_index (k := 0) he rfl

/-- A trimmed endpoint keeps its cell on the second branch. -/
theorem Moves.trim {k : Int} {x y t₀ t₁ : Nat} :
    Moves (fun _ => boundedTrim k) G ins outs [x] [(t₀,[]),(t₁,[y])] fs fun b =>
      if b = 0 then after [x] [] fs else fs.flatMap (Fact.renamed x y) ++ after [x] [y] fs := by
  intro n H V vs b ys ts t' xs he _ rel _ _ hb _ known
  obtain ⟨v, rfl, ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩⟩ := rel
  · cases hb
    exact known.after _ _ _
  · cases hb
    refine .append (known.renamed ?_) (known.after _ _ _)
    show ((V.drop [x]).set y [v]).find? y = _
    rw [last]
    exact get_index (k := 0) he rfl

/-- An immediate is a known value. -/
theorem Moves.constant {k : Int} {y t : Nat} :
    Moves (fun _ => felt252Const k) G ins outs [] [(t,[y])] fs
      fun _ => .value y [Felt.ofInt k] :: after [] [y] fs := by
  intro n H V vs b ys ts t' xs _ _ rel _ _ hb _ known
  obtain ⟨rfl, _, rfl⟩ := rel
  cases hb
  exact .cons (last _) (known.after _ _ _)

/-- A successful unsigned subtraction of a constant lowers the argument by it. -/
theorem Moves.lower {limit r x c a t₀ a₀ b₀ t₁ a₁ b₁ : Nat} {d : Felt}
    (h : .spare x a ∈ fs) (hd : .value c [d] ∈ fs) :
    Moves (fun _ => uintOverflowingSub limit) .falls ins outs [r,x,c]
      [(t₀,[a₀,b₀]),(t₁,[a₁,b₁])] fs fun b =>
        if b = 0 then .spare b₀ (a + d.val) :: after [r,x,c] [a₀,b₀] fs
        else after [r,x,c] [a₁,b₁] fs := by
  intro n H V vs b ys ts t xs he _ rel _ _ hb _ known
  obtain ⟨g, hx, le⟩ := known.at h
  have hc : V.find? c = some [d] := known.at hd
  obtain ⟨rc, u, v, z, rfl, rfl, way⟩ := rel
  have e1 := get_index (k := 1) he rfl
  have e2 := get_index (k := 2) he rfl
  rw [hx] at e1
  rw [hc] at e2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq,
    and_true] at e1 e2
  subst e1 e2
  simp only [Gauge.size] at le
  rcases way with ⟨rfl, le', eq⟩ | ⟨rfl, _, _⟩
  · cases hb
    exact .cons ⟨z, last _, by simp only [Gauge.size]; omega⟩ (known.after _ _ _)
  · cases hb
    exact known.after _ _ _

/-- A successful unsigned addition of a constant brings the argument nearer to the top. -/
theorem Moves.raise {limit top r x c a t₀ a₀ b₀ t₁ a₁ b₁ : Nat} {d : Felt}
    (h : .spare x a ∈ fs) (hd : .value c [d] ∈ fs) (fit : limit ≤ top + 1) :
    Moves (fun _ => uintOverflowingAdd limit) (.rises top) ins outs [r,x,c]
      [(t₀,[a₀,b₀]),(t₁,[a₁,b₁])] fs fun b =>
        if b = 0 then .spare b₀ (a + d.val) :: after [r,x,c] [a₀,b₀] fs
        else after [r,x,c] [a₁,b₁] fs := by
  intro n H V vs b ys ts t xs he _ rel _ _ hb _ known
  obtain ⟨g, hx, le⟩ := known.at h
  have hc : V.find? c = some [d] := known.at hd
  obtain ⟨rc, u, v, z, rfl, rfl, way⟩ := rel
  have e1 := get_index (k := 1) he rfl
  have e2 := get_index (k := 2) he rfl
  rw [hx] at e1
  rw [hc] at e2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq,
    and_true] at e1 e2
  subst e1 e2
  simp only [Gauge.size] at le
  rcases way with ⟨rfl, small, eq⟩ | ⟨rfl, _, _⟩
  · cases hb
    exact .cons ⟨z, last _, by simp only [Gauge.size]; omega⟩ (known.after _ _ _)
  · cases hb
    exact known.after _ _ _

/-- Lower and upper bounds on the residue of a cell, where the cell gives both. -/
def range : Ty → Option (Nat × Nat)
  | .mk _ [.word b] => some (0, 2 ^ b - 1)
  | .mk _ [.carry hi _] => some (0, hi)
  | .mk _ [.nonzeroCarry hi _] => some (1, hi)
  | .mk _ [.positive lo hi _ _] => some (lo.toNat, hi.toNat)
  | _ => none

theorem range_ok {t : Ty} {lo hi : Nat} {v : Value} (h : range t = some (lo,hi)) (ok : t.Valid v) :
    ∃ x : Felt, v = [x] ∧ lo ≤ x.val ∧ x.val ≤ hi := by
  unfold range at h
  split at h <;> try cases h
  all_goals
    cases ok with
    | cons hx rest =>
      cases rest
      refine ⟨_, rfl, ?_⟩
      simp only [Cell.ok] at hx
      omega

/-- An interval subtraction of a constant that cannot wrap. -/
theorem Moves.lowerInterval {x c a t y lo hi : Nat} {d : Felt} {u w : Ty}
    (h : .spare x a ∈ fs) (hd : .value c [d] ∈ fs) (fit : range u = some (lo,hi))
    (enough : d.val ≤ lo) :
    Moves (fun _ => felt252BinOp (· - ·)) .falls [u,w] outs [x,c] [(t,[y])] fs
      fun _ => .spare y (a + d.val) :: after [x,c] [y] fs := by
  intro n H V vs b ys ts t xs he typed rel _ _ hb _ known
  obtain ⟨g, hx, le⟩ := known.at h
  have hc : V.find? c = some [d] := known.at hd
  obtain ⟨rfl, p, q, rfl, rfl⟩ := rel
  have e1 := get_index (k := 0) he rfl
  have e2 := get_index (k := 1) he rfl
  rw [hx] at e1
  rw [hc] at e2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq,
    and_true] at e1 e2
  subst e1 e2
  cases typed with | cons ok _ =>
  obtain ⟨_, e, low, _⟩ := range_ok fit ok
  cases e
  cases hb
  refine .cons ⟨_, last _, ?_⟩ (known.after _ _ _)
  simp only [Gauge.size] at le ⊢
  have := p.isLt
  have := q.isLt
  rw [Felt.val_sub, show PRIME - q.val + p.val = (p.val - q.val) + PRIME by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- An interval addition of a constant that stays below the top. -/
theorem Moves.raiseInterval {top x c a t y lo hi : Nat} {d : Felt} {u w : Ty}
    (h : .spare x a ∈ fs) (hd : .value c [d] ∈ fs) (fit : range u = some (lo,hi))
    (enough : hi + d.val ≤ top) (small : top < PRIME) :
    Moves (fun _ => felt252BinOp (· + ·)) (.rises top) [u,w] outs [x,c] [(t,[y])] fs
      fun _ => .spare y (a + d.val) :: after [x,c] [y] fs := by
  intro n H V vs b ys ts t xs he typed rel _ _ hb _ known
  obtain ⟨g, hx, le⟩ := known.at h
  have hc : V.find? c = some [d] := known.at hd
  obtain ⟨rfl, p, q, rfl, rfl⟩ := rel
  have e1 := get_index (k := 0) he rfl
  have e2 := get_index (k := 1) he rfl
  rw [hx] at e1
  rw [hc] at e2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq,
    and_true] at e1 e2
  subst e1 e2
  cases typed with | cons ok _ =>
  obtain ⟨_, e, _, high⟩ := range_ok fit ok
  cases e
  cases hb
  refine .cons ⟨_, last _, ?_⟩ (known.after _ _ _)
  simp only [Gauge.size] at le ⊢
  rw [Felt.val_add_of_lt (by omega)]
  omega

end HairyCairoSpec.Refine.TypedFlow.Book
