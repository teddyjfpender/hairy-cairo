import HairyCairoSpec.Refine.Decision
import HairyCairoSpec.Refine.TupleChecks
import HairyCairoSpec.Refine.ModArithmetic

/-! # Checked modular inversion or checked failure

The two paths share an initial unconstrained hint. Each path derives
its own product obligations, with all operand bounds proved before any
of the downstream product verifiers are used. The success path checks
nine range-check cells and the failure path seven. Each proof may use only
the cells of its own path.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace Inverse

/-- One signed carry column. The arithmetic code is identical in both
middle columns. -/
def middle (i : Nat) (rc : CellRef) (j : Nat) (a u b c d e f : CellRef) : Flow :=
  .checks i [
    plus (tmp i) a (.deref u),
    plus (tmp (i+1)) (tmp i) (.deref b),
    plus (tmp (i+2)) (tmp (i+1)) (.deref c),
    diff (tmp (i+3)) (tmp (i+2)) (.deref d),
    diff (tmp (i+4)) (tmp (i+3)) (.deref e),
    diff (tmp (i+5)) (tmp (i+4)) (.deref f),
    times (tmp (i+5)) (tmp (i+6)) (.imm (2 ^ 128)),
    diff (tmp (i+7)) (tmp (i+6)) (.imm (-32768)), atPtr (tmp (i+7)) rc j,
    plus (tmp (i+8)) (tmp (i+6)) (.imm (2 ^ 128 - 32768)), atPtr (tmp (i+8)) rc (j+1)]

variable {mem : Memory} {s : Registers}

theorem middle_sound {rc ca cu cb cc cd ce cf : CellRef} {k n i j : Nat}
    {p a u b c d e f v : Felt} {vs : List Value} {sem : LibfuncSem} {ins : List RefExpr}
    (entry : Entry mem s sem ins vs (some (rc, k)) n) (hp : rc.read mem s = some p)
    (lt : j + 1 < k + n)
    (ha : ca.read mem s = some a) (hu : cu.read mem s = some u)
    (hb : cb.read mem s = some b) (hc : cc.read mem s = some c)
    (hd : cd.read mem s = some d) (he : ce.read mem s = some e)
    (hf : cf.read mem s = some f) (hv : (tmp (i+6)).read mem s = some v)
    (code : (middle i rc j ca cu cb cc cd ce cf).Holds mem s) :
    a + u + b + c - d - e - f = v * Felt.ofInt (2 ^ 128) ∧ (biased v).val < 65536 := by
  obtain ⟨x, y, z, t, w, m, eq, sub, lo, add, hi, -⟩ := code
  have sum := read_plus z (read_plus y (read_plus x ha hu) hb) hc
  have left := read_diff m (read_diff w (read_diff t sum hd) he) hf
  exact ⟨Option.some.inj (left.symm.trans (read_times eq hv rfl)), biased_small
    (check_bound entry hp lo (read_diff sub hv rfl))
    (check_bound entry hp hi (read_plus add hv rfl) lt)⟩

/-- Success checks r, k, r < n, then all four radix columns. -/
def success (rc : CellRef) (k : Nat) (d e : CellRef) : Flow :=
  let pre := Flow.checks 1 [
    atPtr (tmp 2) rc k true, atPtr (tmp 3) rc (k+1) true,
    atPtr (tmp 4) rc (k+2) true, atPtr (tmp 5) rc (k+3) true,
    diff (tmp 6) e (.deref (tmp 3))]
  let cmp := WideDiv.compare rc (k+4) d (tmp 2) 6 7 24 24 false
  let low := Flow.checks 24 [
    plus (tmp 25) (tmp 17) (.imm 1), diff (tmp 26) (tmp 25) (.deref (tmp 9)),
    times (tmp 26) (tmp 27) (.imm (2 ^ 128)), times (tmp 27) (tmp 27) (.deref (tmp 27))]
  let mid₁ := middle 28 rc (k+5) (tmp 18) (tmp 27) (tmp 19) (tmp 21) (tmp 10) (tmp 11) (tmp 13)
  let mid₂ := middle 37 rc (k+7) (tmp 20) (tmp 34) (tmp 22) (tmp 23) (tmp 14) (tmp 12) (tmp 15)
  let high := Flow.checks 46 [plus (tmp 16) (tmp 24) (.deref (tmp 43)) false]
  pre.seq ((Flow.reserve 6 18).seq (cmp.seq (low.seq (mid₁.seq (mid₂.seq high)))))

/-- If both g1 and g0 - 1 vanish, n must be exactly one. -/
def nontrivial (d e : CellRef) : Flow :=
  let diff := Flow.checks 7 [diff (tmp 6) (tmp 0) (.imm 1) false]
  let one := Flow.checks 7 [⟨e, .imm 0, false⟩, ⟨d, .imm 1, false⟩]
  Flow.fork (tmp 1) 6 true (diff.seq (.fork (tmp 6) 7 false one (.checks 7 []))) (.checks 7 [])

theorem nontrivial_sound {cd ce : CellRef} {d e g h : Felt}
    (hd : cd.read mem s = some d) (he : ce.read mem s = some e)
    (hg : (tmp 0).read mem s = some g) (hh : (tmp 1).read mem s = some h)
    (ne : g ≠ 0) (code : (nontrivial cd ce).Holds mem s) :
    wideValue d e = 1 ∨ 1 < wideValue g h := by
  have pos : g.val ≠ 0 := fun x => ne (Fin.ext x)
  rcases code with ⟨_, ⟨sub, -⟩, ⟨_, a, b, -⟩ | ⟨_, val, nz, -⟩⟩ | ⟨_, val, nz, -⟩
  · cases hd.symm.trans (read_imm b)
    cases he.symm.trans (read_imm a)
    left
    decide
  · cases val.symm.trans (read_diff sub hg rfl)
    have gt : g.val ≠ 1 := by
      intro eq
      have : g = Felt.ofInt 1 := Fin.ext eq
      rw [this] at nz
      exact nz (by decide)
    right
    unfold wideValue
    omega
  · cases val.symm.trans hh
    have gt : h.val ≠ 0 := fun x => nz (Fin.ext x)
    right
    unfold wideValue
    omega

/-- Select the two cross products and the small factor constraint. -/
def choose : Flow :=
  let left := Flow.checks 8 [times (tmp 9) (tmp 3) (.deref (tmp 0)),
    times (tmp 10) (tmp 5) (.deref (tmp 0))]
  let leftPick := Flow.fork (tmp 12) 10 true
    ((Flow.checks 11 [plus (tmp 11) (tmp 3) (.deref (tmp 5))]).seq (.jump 12 15 true))
    ((Flow.checks 11 [⟨tmp 11, .deref (tmp 0), true⟩]).seq (.jump 12 12 true))
  let right := Flow.checks 8 [times (tmp 9) (tmp 2) (.deref (tmp 1)),
    times (tmp 10) (tmp 4) (.deref (tmp 1)), ⟨tmp 3, .imm 0, true⟩, ⟨tmp 5, .imm 0, true⟩]
  let rightPick := Flow.fork (tmp 12) 12 true
    ((Flow.checks 13 [plus (tmp 11) (tmp 2) (.deref (tmp 4)) false]).seq (.jump 13 1))
    (Flow.checks 13 [⟨tmp 11, .deref (tmp 1), false⟩])
  Flow.fork (tmp 1) 7 true (left.seq leftPick) (right.seq rightPick)

theorem choose_sound {g h u v w z m n a : Felt}
    (hg : (tmp 0).read mem s = some g) (hh : (tmp 1).read mem s = some h)
    (hu : (tmp 2).read mem s = some u) (hv : (tmp 3).read mem s = some v)
    (hw : (tmp 4).read mem s = some w) (hz : (tmp 5).read mem s = some z)
    (hm : (tmp 9).read mem s = some m) (hn : (tmp 10).read mem s = some n)
    (ha : (tmp 11).read mem s = some a) (code : choose.Holds mem s) :
    (h = 0 ∧ m = v * g ∧ n = z * g ∧ Small g v z a) ∨
    (v = 0 ∧ z = 0 ∧ m = u * h ∧ n = w * h ∧ Small h u w a) := by
  rcases code with ⟨zero, ⟨b, c, -⟩, pick⟩ | ⟨_, _, _, ⟨b, c, d, e, -⟩, pick⟩
  · refine Or.inl ⟨Option.some.inj (hh.symm.trans zero),
      Option.some.inj (hm.symm.trans (read_times b hv hg)),
      Option.some.inj (hn.symm.trans (read_times c hz hg)), ?_⟩
    rcases pick with ⟨_, ⟨add, -⟩, -⟩ | ⟨_, _, _, ⟨copy, -⟩, -⟩
    · exact Or.inr (Option.some.inj (ha.symm.trans (read_plus add hv hz)))
    · exact Or.inl (WideDiv.copied copy ha hg)
  · refine Or.inr ⟨Option.some.inj (hv.symm.trans (read_imm d)),
      Option.some.inj (hz.symm.trans (read_imm e)),
      Option.some.inj (hm.symm.trans (read_times b hu hh)),
      Option.some.inj (hn.symm.trans (read_times c hw hh)), ?_⟩
    rcases pick with ⟨_, ⟨add, -⟩, -⟩ | ⟨_, _, _, copy, -⟩
    · exact Or.inr (Option.some.inj (ha.symm.trans (read_plus add hu hw)))
    · exact Or.inl (WideDiv.copied copy ha hh)

/-- Failure checks a nontrivial common divisor (or n = 1), bounds
the cross products and binds the two high input limbs. -/
def failure (rc : CellRef) (k : Nat) (y d e : CellRef) : Flow :=
  let pre := Flow.checks 1 [
    atPtr (tmp 0) rc k true, atPtr (tmp 1) rc (k+1) true,
    atPtr (tmp 2) rc (k+2) true, atPtr (tmp 3) rc (k+3) true,
    atPtr (tmp 4) rc (k+4) true, atPtr (tmp 5) rc (k+5)]
  let final := Flow.checks 13 [
    plus (tmp 13) (tmp 11) (.imm (2 ^ 128 - 2 ^ 65)),
    atPtr (tmp 13) rc (k+6), plus y (tmp 9) (.deref (tmp 7)) false,
    plus e (tmp 10) (.deref (tmp 8)) false]
  pre.seq ((nontrivial d e).seq (choose.seq final))

/-- Product token from four cells. -/
def product (a b : CellRef) (i : Nat) : RefExpr :=
  [.deref a, .deref b, .deref (tmp (i+1)), .deref (tmp i)]

/-- The two-exit instruction layout and branch-specific result cells. -/
def decision (rc : CellRef) (k : Nat) (x y d e : CellRef) : Decision where
  pre := []
  flag := tmp 0
  inc := true
  yes := success rc k d e
  no := failure rc k y d e
  last := .checks 46 []
  ok := [advance rc k 9, [.deref (tmp 2), .deref (tmp 3)],
    product (tmp 2) x 9, product (tmp 2) y 11, product (tmp 3) x 13, product (tmp 3) y 15,
    product d (tmp 4) 17, product d (tmp 5) 19, product e (tmp 4) 21, product e (tmp 5) 23]
  fail := [advance rc k 7, [.deref (tmp 0), .deref (tmp 2), .deref (tmp 7), .deref x],
    [.deref (tmp 0), .deref (tmp 4), .deref (tmp 8), .deref d]]

set_option maxHeartbeats 900000 in
theorem success_sound {rc cx cy cd ce : CellRef} {k : Nat} {p x y d e : Felt} {ins : List RefExpr}
    (entry : Entry mem s inverseWitness ins [[p + Felt.ofInt k], [x, y], [d, e]] (some (rc, k)) 9)
    (hp : rc.read mem s = some p) (hx : cx.read mem s = some x) (hy : cy.read mem s = some y)
    (hd : cd.read mem s = some d) (he : ce.read mem s = some e)
    (checks : (success rc k cd ce).Holds mem s) :
    Result mem s inverseWitness 0 [[p + Felt.ofInt k], [x, y], [d, e]]
      (decision rc k cx cy cd ce).ok := by
  obtain ⟨_, _, _, _, _, eq, X, Y, D, E, -⟩ := entry.typed
  cases eq
  obtain ⟨r, hr⟩ := read_tmp s 2 entry.total
  obtain ⟨t, ht⟩ := read_tmp s 3 entry.total
  obtain ⟨u, hu⟩ := read_tmp s 4 entry.total
  obtain ⟨v, hv⟩ := read_tmp s 5 entry.total
  obtain ⟨l₀, hl₀⟩ := read_tmp s 9 entry.total
  obtain ⟨h₀, hh₀⟩ := read_tmp s 10 entry.total
  obtain ⟨l₁, hl₁⟩ := read_tmp s 11 entry.total
  obtain ⟨h₁, hh₁⟩ := read_tmp s 12 entry.total
  obtain ⟨l₂, hl₂⟩ := read_tmp s 13 entry.total
  obtain ⟨h₂, hh₂⟩ := read_tmp s 14 entry.total
  obtain ⟨l₃, hl₃⟩ := read_tmp s 15 entry.total
  obtain ⟨h₃, hh₃⟩ := read_tmp s 16 entry.total
  obtain ⟨l₄, hl₄⟩ := read_tmp s 17 entry.total
  obtain ⟨h₄, hh₄⟩ := read_tmp s 18 entry.total
  obtain ⟨l₅, hl₅⟩ := read_tmp s 19 entry.total
  obtain ⟨h₅, hh₅⟩ := read_tmp s 20 entry.total
  obtain ⟨l₆, hl₆⟩ := read_tmp s 21 entry.total
  obtain ⟨h₆, hh₆⟩ := read_tmp s 22 entry.total
  obtain ⟨l₇, hl₇⟩ := read_tmp s 23 entry.total
  obtain ⟨h₇, hh₇⟩ := read_tmp s 24 entry.total
  obtain ⟨c₀, hc₀⟩ := read_tmp s 27 entry.total
  obtain ⟨c₁, hc₁⟩ := read_tmp s 34 entry.total
  obtain ⟨c₂, hc₂⟩ := read_tmp s 43 entry.total
  obtain ⟨⟨rr, rt, ru, rv, delta, -⟩, _, cmp, ⟨add, sub, mult, sq, -⟩,
    first, second, last, -⟩ := checks
  have R := check_bound entry hp rr hr
  have T := check_bound entry hp rt ht
  have U := check_bound entry hp ru hu
  have V := check_bound entry hp rv hv
  have lt := WideDiv.compare_sound entry hp (by omega) D E R T hd hr (read_diff delta he ht) cmp
  have lo := Option.some.inj ((read_diff sub (read_plus add hl₄ rfl) hl₀).symm.trans
    (read_times mult hc₀ rfl))
  have bit := Option.some.inj (hc₀.symm.trans (read_times sq hc₀ hc₀))
  obtain ⟨m₁, b₁⟩ := middle_sound (i := 28) entry hp (by omega)
    hh₄ hc₀ hl₅ hl₆ hh₀ hl₁ hl₂ hc₁ first
  obtain ⟨m₂, b₂⟩ := middle_sound (i := 37) entry hp (by omega)
    hh₅ hc₁ hh₆ hl₇ hh₂ hh₁ hl₃ hc₂ second
  have top := Option.some.inj (hh₃.symm.trans (read_plus last hh₇ hc₂))
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 9], [r, t], [r, x, h₀, l₀], [r, y, h₁, l₁],
    [t, x, h₂, l₂], [t, y, h₃, l₃], [d, u, h₄, l₄], [d, v, h₅, l₅],
    [e, u, h₆, l₆], [e, v, h₇, l₇]], ?_, by decide, rfl, ?_, ?_⟩
  · simp only [decision, product, evalRefs, List.mapM_cons, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, hr, ht, hu, hv, hx, hy, hd, he,
      hh₀, hl₀, hh₁, hl₁, hh₂, hl₂, hh₃, hl₃, hh₄, hl₄, hh₅, hl₅, hh₆, hl₆, hh₇, hl₇]
  · simp only [ModInverse.offset, ↓reduceIte, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons]
    exact ⟨⟨_, _, _, _, rfl, R, X⟩, ⟨_, _, _, _, rfl, R, Y⟩,
      ⟨_, _, _, _, rfl, T, X⟩, ⟨_, _, _, _, rfl, T, Y⟩,
      ⟨_, _, _, _, rfl, D, U⟩, ⟨_, _, _, _, rfl, D, V⟩,
      ⟨_, _, _, _, rfl, E, U⟩, ⟨_, _, _, _, rfl, E, V⟩, by simp⟩
  · intro valid
    simp only [ModInverse.offset, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
      List.forall_mem_cons] at valid
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, -⟩ := valid
    exact ⟨_, _, _, _, _, _, rfl, Or.inl ⟨rfl, r, t, rfl, inverse R T lt lo bit m₁ b₁ m₂ b₂ top
      (valid_product p₀) (valid_product p₁) (valid_product p₂) (valid_product p₃)
      (valid_product p₄) (valid_product p₅) (valid_product p₆) (valid_product p₇)⟩⟩

set_option maxHeartbeats 420000 in
theorem failure_sound {rc cx cy cd ce : CellRef} {k : Nat} {p x y d e g : Felt} {ins : List RefExpr}
    (entry : Entry mem s inverseWitness ins [[p + Felt.ofInt k], [x, y], [d, e]] (some (rc, k)) 7)
    (hp : rc.read mem s = some p) (hx : cx.read mem s = some x) (hy : cy.read mem s = some y)
    (hd : cd.read mem s = some d) (he : ce.read mem s = some e)
    (hg : (tmp 0).read mem s = some g) (ne : g ≠ 0)
    (checks : (failure rc k cy cd ce).Holds mem s) :
    Result mem s inverseWitness 1 [[p + Felt.ofInt k], [x, y], [d, e]]
      (decision rc k cx cy cd ce).fail := by
  obtain ⟨h, hh⟩ := read_tmp s 1 entry.total
  obtain ⟨u, hu⟩ := read_tmp s 2 entry.total
  obtain ⟨v, hv⟩ := read_tmp s 3 entry.total
  obtain ⟨w, hw⟩ := read_tmp s 4 entry.total
  obtain ⟨z, hz⟩ := read_tmp s 5 entry.total
  obtain ⟨l, hl⟩ := read_tmp s 7 entry.total
  obtain ⟨t, ht⟩ := read_tmp s 8 entry.total
  obtain ⟨m, hm⟩ := read_tmp s 9 entry.total
  obtain ⟨n, hn⟩ := read_tmp s 10 entry.total
  obtain ⟨a, ha⟩ := read_tmp s 11 entry.total
  obtain ⟨⟨rg, rh, ru, rv, rw, rz, -⟩, nontrivial, pick, add, check, by', be, -⟩ := checks
  have G := check_bound entry hp rg hg
  have H := check_bound entry hp rh hh
  have U := check_bound entry hp ru hu
  have V := check_bound entry hp rv hv
  have W := check_bound entry hp rw hw
  have Z := check_bound entry hp rz hz
  have bound := check_bound entry hp check (read_plus add ha rfl)
  have Y := Option.some.inj (hy.symm.trans (read_plus by' hm hl))
  have E := Option.some.inj (he.symm.trans (read_plus be hn ht))
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 7], [g, u, l, x], [g, w, t, d]],
    ?_, by decide, rfl, ?_, ?_⟩
  · simp only [decision, evalRefs, List.mapM_cons, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, hg, hu, hw, hl, ht, hx, hd]
  · simp only [ModInverse.offset, Nat.one_ne_zero, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, List.forall_mem_cons]
    exact ⟨⟨_, _, _, _, rfl, G, U⟩, ⟨_, _, _, _, rfl, G, W⟩, by simp⟩
  · intro valid
    simp only [ModInverse.offset, Nat.one_ne_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
      List.forall_mem_cons] at valid
    obtain ⟨left, right, -⟩ := valid
    refine ⟨_, _, _, _, _, _, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    rcases nontrivial_sound hd he hg hh ne nontrivial with one | gt
    · exact Or.inl one
    refine Or.inr ⟨wideValue g h, gt, ?_⟩
    rcases choose_sound hg hh hu hv hw hz hm hn ha pick with
      ⟨zero, em, en, pick⟩ | ⟨v0, z0, em, en, pick⟩
    · obtain ⟨a, b⟩ := small_pair G V Z pick bound
      rw [em] at Y
      rw [en] at E
      exact ⟨divides G H U V (valid_product left) (Or.inl ⟨zero, Y, a⟩),
        divides G H W Z (valid_product right) (Or.inl ⟨zero, E, b⟩)⟩
    · obtain ⟨a, b⟩ := small_pair H U W pick bound
      rw [em] at Y
      rw [en] at E
      exact ⟨divides G H U V (valid_product left) (Or.inr ⟨v0, Y, a⟩),
        divides G H W Z (valid_product right) (Or.inr ⟨z0, E, b⟩)⟩

end Inverse

/-- Upstream's two-exit implementation of u256_guarantee_inv_mod_n. -/
def inverseImpl (offset : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x, .deref y], [.deref d, .deref e]] => do
    let (rc, k) ← r.asBuffer
    (Inverse.decision rc k x y d e).build offset (some (rc, k)) (.test (tmp 0) 9 7)
  | _ => none

theorem inverseImpl_sound {offset : Int} {ins : List RefExpr} {c : Compiled}
    (h : inverseImpl offset ins = some c) : c.Implements inverseWitness ins := by
  unfold inverseImpl at h
  split at h
  case h_2 => cases h
  rename_i r cx cy cd ce
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply Decision.sound (sem := fun _ => inverseWitness) h
  intro mem s vs entry _ g hg
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨x, y, _, hx, hy, h₂, rfl⟩ :=
    inputPair (r := [.deref cx, .deref cy]) (a := cx) (b := cy) rfl tail
  obtain ⟨d, e, _, hd, he, done, rfl⟩ :=
    inputPair (r := [.deref cd, .deref ce]) (a := cd) (b := ce) rfl h₂
  cases done
  constructor
  · intro zero holds _
    rw [RcUses.eval_zero (cell := tmp 0) (hg.trans (congrArg some zero))] at entry
    exact Inverse.success_sound entry hp hx hy hd he holds
  · intro nonzero holds
    rw [RcUses.eval_nonzero (cell := tmp 0) (fun z => nonzero (Option.some.inj (hg.symm.trans z)))] at entry
    exact Inverse.failure_sound entry hp hx hy hd he hg nonzero holds

namespace Chain

variable {P Q : Nat → Option PStmt} {i : Nat} {xs : List Nat}

/-- Ordinary values may be dropped, stored or refunded while products
are pending. A unary step must be total at every singleton input list,
so it cannot excuse a missing verifier via an ill-typed continuation. -/
inductive AfterDrops (P : Nat → Option PStmt) (xs : List Nat) : Nat → Prop
  /-- Start checking tokens immediately. -/
  | now {i : Nat} : Checks P .product i xs → AfterDrops P xs i
  /-- Verify both products through a tuple of guarantees, including nested helper calls. -/
  | bundle {i : Nat} : TupleChecks.Bundle P xs i → AfterDrops P xs i
  /-- Drop a variable distinct from every pending product. -/
  | drop {i x : Nat} : x ∉ xs →
    P i = some (.invoke (fun _ => dropValue) [x] [(i+1, [])]) →
    AfterDrops P xs (i+1) → AfterDrops P xs i

  /-- A single fallthrough that neither consumes nor shadows a product. -/
  | unary {i x y : Nat} {sem : ExecSem} : x ∉ xs → y ∉ xs →
    (∀ H v, (sem H).pre [v]) →
    P i = some (.invoke sem [x] [(i+1, [y])]) →
    AfterDrops P xs (i+1) → AfterDrops P xs i

theorem AfterDrops.valid {V : Env Value} {H : RunContext} {ys : List Value}
    (plan : AfterDrops P xs i) (tail : Continues P H i V)
    (get : V.get xs = some ys) (ready : ∀ t ∈ ys, TokenKind.product.Ready t) :
    ∀ t ∈ ys, TokenKind.product.Valid t := by
  induction plan generalizing V with
  | now checks => exact checks.valid tail get ready
  | bundle plan => exact plan.valid tail get ready
  | @drop i x fresh stmt _ ih =>
    obtain ⟨_, _, _, _, ⟨_, _, rfl⟩, next⟩ := tail.next stmt (by
      intro vs get
      simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at get
      obtain ⟨v, _, _, rfl, rfl⟩ := get
      exact ⟨v, rfl⟩)
    have saved := getDropped (V := V) (xs := xs) (args := [x]) (by simpa)
    exact ih next (saved.trans get)
  | @unary i x y sem read write typed stmt _ ih =>
    obtain ⟨_, _, ws, _, _, next⟩ := tail.next stmt (by
      intro vs vals
      simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at vals
      obtain ⟨v, _, _, rfl, rfl⟩ := vals
      exact typed _ v)
    have saved := getDropped (V := V) (xs := xs) (args := [x]) (by simpa)
    apply ih next
    cases ws with
    | nil => exact saved.trans get
    | cons v ws => exact (getAfter v write).trans (saved.trans get)

/-- Both inversion exits start with branch alignment. From that
point every product must be checked in result order or its reverse. -/
def AlignedProducts (P : Nat → Option PStmt) (i : Nat) (xs : List Nat) (n : Nat) : Prop :=
  (xs.drop n).Nodup ∧ P i = some (.invoke (fun _ => Sierra.nothing) [] [(i+1, [])]) ∧
    (AfterDrops P (xs.drop n).reverse (i+1) ∨ AfterDrops P (xs.drop n) (i+1))

theorem AlignedProducts.valid {n : Nat} {V : Env Value} {H : RunContext} {outs : List Value}
    (plan : AlignedProducts P i xs n) (tail : Continues P H i (V.setAll xs outs))
    (len : outs.length = xs.length) (ready : ∀ t ∈ outs.drop n, ModInverse.Ready t) :
    ∀ t ∈ outs.drop n, ModInverse.Valid t := by
  obtain ⟨fresh, align, verifiers⟩ := plan
  obtain ⟨_, _, _, _, ⟨_, _, rfl⟩, next⟩ := tail.next align (by intro vs h; cases h; rfl)
  have saved := getDropped (V := V.setAll xs outs) (xs := xs.drop n) (args := []) (by simp)
  have values := saved.trans (getWritten n len fresh)
  rcases verifiers with backward | forward
  · have valid := backward.valid next (getReverse values) (by
      intro t ht
      exact ready t (List.mem_reverse.mp ht))
    exact fun t ht => valid t (List.mem_reverse.mpr ht)
  · exact forward.valid next values ready

/-- Discharge the obligations of the selected branch by inverting the
actual successful or ill-typed continuation. -/
theorem strengthen_inverse {args ys : List Nat} {j : Nat}
    (producer : P i = some (.invoke (fun _ => inverseWitness) args [(i+1, xs), (j, ys)]))
    (yes : AlignedProducts P (i+1) xs 2) (no : AlignedProducts P j ys 1)
    (strict : Q i = some (.invoke (fun _ => guaranteedInverse) args [(i+1, xs), (j, ys)])) :
    StrengthensAt P Q i := by
  refine Or.inr ⟨_, _, _, _, producer, strict, fun _ => rfl, ?_⟩
  intro H b ins outs dst ids V _ rel target len tail
  obtain ⟨bound, count, ready, prove⟩ := rel
  have valid : ∀ t ∈ outs.drop (ModInverse.offset b), ModInverse.Valid t := by
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · cases target
      exact yes.valid tail len ready
    · cases target
      exact no.valid tail len ready
  exact ⟨prove valid, count, fun t ht => ⟨ready t ht, valid t ht⟩⟩

end Chain

end HairyCairoSpec.Refine
