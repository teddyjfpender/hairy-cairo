import HairyCairoSpec.Refine.Libfuncs.DoubleDiv
import HairyCairoSpec.Sierra.Libfuncs.QuadDiv

/-! # 512-bit division with five deferred multiplication guarantees

Prove each of the four carry equations using only the checked ranges.
The two middle carries fit in two bits. The final product uses the same
four-way conditional as 256-bit division, with different ap increments.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace WideDiv

/-- Each middle digit consists of four partial limbs and a small carry. -/
theorem middle {a b c d e x k : Felt} (ha : a.val < 4) (hb : b.val < 2 ^ 128)
    (hc : c.val < 2 ^ 128) (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (hx : x.val < 2 ^ 128) (hk : k.val < 4)
    (eq : a + b + c + d + e - x = k * Felt.ofInt (2 ^ 128)) :
    a.val + b.val + c.val + d.val + e.val = k.val * 2 ^ 128 + x.val := by
  have p := two_pow_251_lt_PRIME
  have h := CairoPrime.sub_add (a + b + c + d + e) x
  rw [eq] at h
  have v := congrArg Fin.val h.symm
  simp only [Felt.val_add, exact_scale128 (x := k) (by omega), PRIME_eq] at v
  omega

/-- Expand the six possible columns, in base k. -/
theorem expand (q t u v d e k : Nat) :
    (q + t * k + u * (k * k) + v * (k * k * k)) * (d + e * k) =
    q * d + t * d * k + u * d * (k * k) + v * d * (k * k * k) +
      (q * e * k + t * e * (k * k) + u * e * (k * k * k) + v * e * (k * k * k * k)) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem upperDigit {w c h k t : Felt} (hc : c.val < 4)
    (hh : h.val < 2 ^ 128) (hk : k.val < 2 ^ 128) (ht : t.val < 2 ^ 192)
    (high : w = c + h + k + t) :
    w.val = c.val + h.val + k.val + t.val := by
  rw [high, Felt.val_add, Felt.val_add, Felt.val_add]
  simp only [PRIME_eq]
  omega

set_option maxHeartbeats 240000 in
/-- Recover the natural identity from all four carry equations. -/
theorem quad {x y z w d e q t u v r s h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ c₀ c₁ c₂ a b : Felt}
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) (hz : z.val < 2 ^ 128)
    (hq : q.val < 2 ^ 128) (ht : t.val < 2 ^ 128)
    (hu : u.val < 2 ^ 128) (hv : v.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) (he : e.val < 2 ^ 128)
    (hr : r.val < 2 ^ 128) (hs : s.val < 2 ^ 128)
    (lt : wideValue r s < wideValue d e)
    (lo : l₀ + r - x = c₀ * Felt.ofInt (2 ^ 128)) (bit : c₀ = c₀ * c₀)
    (mid₁ : c₀ + h₀ + l₁ + l₂ + s - y = c₁ * Felt.ofInt (2 ^ 128)) (hc₁ : c₁.val < 4)
    (mid₂ : c₁ + h₁ + h₂ + l₃ + l₄ - z = c₂ * Felt.ofInt (2 ^ 128)) (hc₂ : c₂.val < 4)
    (pick : Choice u v d e a b) (fix : (a + Felt.ofInt (2 ^ 128 - 2 ^ 64)).val < 2 ^ 128)
    (high : w = c₂ + h₄ + h₃ + a * b)
    (ok : FiveProducts q t u d e h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄) :
    QuadDivResult x y z w d e q t u v r s := by
  have hc₀ := idempotent bit
  obtain ⟨⟨H₀, L₀, m₀⟩, ⟨H₁, L₁, m₁⟩, ⟨H₂, L₂, m₂⟩, ⟨H₃, L₃, m₃⟩, ⟨H₄, L₄, m₄⟩⟩ := ok
  have low' := lower hx L₀ hr hc₀ lo
  have first := middle (by omega) H₀ L₁ L₂ hs hy hc₁ mid₁
  have second := middle hc₁ H₁ H₂ L₃ L₄ hz hc₂ mid₂
  obtain ⟨term, bound, none⟩ := cross hu hv hd he pick fix
  have w' := upperDigit hc₂ H₄ H₃ bound high
  refine ⟨hq, ht, hu, hv, hr, hs, divmod lt ?_⟩
  simp only [quadValue, wideValue]
  rw [expand, none, m₀, m₁, m₂, m₃, m₄]
  clear hx hy hz hq ht hu hv hd he hr hs lt lo bit mid₁ hc₁ mid₂ hc₂ pick fix high
    H₀ H₁ H₂ H₃ H₄ L₀ L₁ L₂ L₃ L₄ m₀ m₁ m₂ m₃ m₄ bound none hc₀
  omega

end WideDiv

/-- All five consumers are needed in reverse result order. -/
def quadDivDeferred : Deferred where
  kind := .product
  offset := 3
  count := 5
  back := true
  discard := true
  weak := quadDivWitness
  strong := guaranteedQuadDiv
  pre := rfl
  prove := by
    rintro b ins outs typed
      ⟨rfl, p, x, y, z, w, d, e, q, t, u, v, r, s, h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃, h₄, l₄,
        rfl, rfl, hq, ht, hu, result⟩
    obtain ⟨_, _, _, _, _, _, _, eq, _, _, _, _, hd, he, -⟩ := typed
    cases eq
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [List.drop_succ_cons, List.drop_zero, List.forall_mem_cons]
      exact ⟨⟨_, _, _, _, rfl, hq, hd⟩, ⟨_, _, _, _, rfl, hq, he⟩, ⟨_, _, _, _, rfl, ht, hd⟩,
        ⟨_, _, _, _, rfl, ht, he⟩, ⟨_, _, _, _, rfl, hu, hd⟩, by simp⟩
    · intro valid
      simp only [List.drop_succ_cons, List.drop_zero, List.forall_mem_cons] at valid
      obtain ⟨a₀, a₂, a₁, a₃, a₄, -⟩ := valid
      have ok : FiveProducts q t u d e h₀ l₀ h₁ l₁ h₂ l₂ h₃ l₃ h₄ l₄ :=
        ⟨valid_product a₀, valid_product a₁, valid_product a₂, valid_product a₃, valid_product a₄⟩
      exact ⟨rfl, p, x, y, z, w, d, e, q, t, u, v, r, s, h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃,
        h₄, l₄, rfl, rfl, ok, result ok⟩


namespace WideDiv

/-- Accumulate five terms, subtract one input limb and prove that the
result is a multiple of the radix with quotient below four. -/
def middleCode (i : Nat) (rc : CellRef) (j : Nat) (a b c d e x : CellRef) : Flow :=
  .checks i [
    plus (tmp i) a (.deref b), plus (tmp (i+1)) (tmp i) (.deref c),
    plus (tmp (i+2)) (tmp (i+1)) (.deref d), plus (tmp (i+3)) (tmp (i+2)) (.deref e),
    diff (tmp (i+4)) (tmp (i+3)) (.deref x),
    times (tmp (i+4)) (tmp (i+5)) (.imm (2 ^ 128)),
    atPtr (tmp (i+5)) rc j,
    plus (tmp (i+6)) (tmp (i+5)) (.imm (2 ^ 128 - 4)), atPtr (tmp (i+6)) rc (j+1)]

theorem middle_sound {mem : Memory} {s : Registers}
    {rc ca cb cc cd ce cx : CellRef} {k n i j : Nat}
    {p a b c d e x f : Felt} {vs : List Value} {sem : LibfuncSem}
    {ins : List RefExpr}
    (entry : Entry mem s sem ins vs (some (rc, k)) n) (hp : rc.read mem s = some p)
    (lt : j + 1 < k + n)
    (ha : ca.read mem s = some a) (hb : cb.read mem s = some b)
    (hc : cc.read mem s = some c) (hd : cd.read mem s = some d)
    (he : ce.read mem s = some e) (hx : cx.read mem s = some x)
    (hf : (tmp (i+5)).read mem s = some f)
    (code : (middleCode i rc j ca cb cc cd ce cx).Holds mem s) :
    a + b + c + d + e - x = f * Felt.ofInt (2 ^ 128) ∧ f.val < 4 := by
  obtain ⟨m, n, o, q, s', mult, check, add, bound, -⟩ := code
  have sum := read_plus q (read_plus o (read_plus n (read_plus m ha hb) hc) hd) he
  have eq := Option.some.inj ((read_diff s' sum hx).symm.trans (read_times mult hf rfl))
  have small := shifted_bound (limit := 4) (by decide)
    (check_bound entry hp check hf) (check_bound entry hp bound (read_plus add hf rfl) lt)
  exact ⟨eq, small⟩

end WideDiv

/-- The complete 74-word block for a four-limb dividend. -/
def quadDivCode (rc : CellRef) (k : Nat) (x y z w d e : CellRef) : Flow :=
  let pre := Flow.checks 0 [
    atPtr (tmp 0) rc k true, atPtr (tmp 1) rc (k+1) true,
    atPtr (tmp 2) rc (k+2) true, atPtr (tmp 3) rc (k+3) true,
    atPtr (tmp 4) rc (k+4) true, atPtr (tmp 5) rc (k+5) true,
    diff (tmp 6) e (.deref (tmp 5))]
  let cmp := WideDiv.compare rc (k+6) d (tmp 4) 6 7 19 19 false
  let low := Flow.checks 19 [
    plus (tmp 19) (tmp 9) (.deref (tmp 4)), diff (tmp 20) (tmp 19) (.deref x),
    times (tmp 20) (tmp 21) (.imm (2 ^ 128)), times (tmp 21) (tmp 21) (.deref (tmp 21)) false]
  let m := WideDiv.middleCode 22 rc (k+7) (tmp 21) (tmp 10) (tmp 11) (tmp 13) (tmp 5) y
  let n := WideDiv.middleCode 29 rc (k+9) (tmp 27) (tmp 12) (tmp 14) (tmp 15) (tmp 17) z
  let select := WideDiv.select 36 36 false (tmp 2) (tmp 3) d e
  let high := Flow.checks 39 [
    plus (tmp 39) (tmp 36) (.imm (2 ^ 128 - 2 ^ 64)), atPtr (tmp 39) rc (k+11),
    times (tmp 40) (tmp 36) (.deref (tmp 37)), plus (tmp 41) (tmp 34) (.deref (tmp 18)),
    plus (tmp 42) (tmp 41) (.deref (tmp 16)), plus w (tmp 42) (.deref (tmp 40)) false]
  pre.seq ((Flow.reserve 7 12).seq (cmp.seq (low.seq (m.seq (n.seq (select.seq high))))))

/-- The final five tokens are in Sierra result order. -/
def quadDivImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x, .deref y, .deref z, .deref w], [.deref d, .deref e]] => do
    let (rc, k) ← r.asBuffer
    (quadDivCode rc k x y z w d e).build [
      advance rc k 12,
      [.deref (tmp 0), .deref (tmp 1), .deref (tmp 2), .deref (tmp 3)],
      [.deref (tmp 4), .deref (tmp 5)],
      [.deref (tmp 0), .deref d, .deref (tmp 10), .deref (tmp 9)],
      [.deref (tmp 0), .deref e, .deref (tmp 14), .deref (tmp 13)],
      [.deref (tmp 1), .deref d, .deref (tmp 12), .deref (tmp 11)],
      [.deref (tmp 1), .deref e, .deref (tmp 16), .deref (tmp 15)],
      [.deref (tmp 2), .deref d, .deref (tmp 18), .deref (tmp 17)]] (some (rc, k)) 12
  | _ => none

set_option maxHeartbeats 750000 in
theorem quadDivImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : quadDivImpl ins = some c) : c.Implements quadDivWitness ins := by
  unfold quadDivImpl at h
  split at h
  case h_2 => cases h
  rename_i r cx cy cz cw cd ce
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply Flow.sound (sem := fun _ => quadDivWitness) h
  intro mem frame vs entry checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨four, _, hf, h₂, rfl⟩ := evalRefs_cons.mp tail
  obtain ⟨x, y, z, w, hx, hy, hz, hw, same⟩ :=
    fourCells_read (a := cx) (b := cy) (c := cz) (d := cw) (vals := [four])
      (evalRefs_cons.mpr ⟨four, [], hf, rfl, rfl⟩)
  cases same
  obtain ⟨d, e, _, hd, he, done, rfl⟩ :=
    inputPair (r := [.deref cd, .deref ce]) (a := cd) (b := ce) rfl h₂
  cases done
  obtain ⟨_, _, _, _, _, _, _, eq, X, Y, Z, _, D, E, -⟩ := entry.typed
  cases eq
  obtain ⟨q, hq⟩ := read_tmp frame 0 entry.total
  obtain ⟨t, ht⟩ := read_tmp frame 1 entry.total
  obtain ⟨u, hu⟩ := read_tmp frame 2 entry.total
  obtain ⟨v, hv⟩ := read_tmp frame 3 entry.total
  obtain ⟨r, hrem⟩ := read_tmp frame 4 entry.total
  obtain ⟨s, hs⟩ := read_tmp frame 5 entry.total
  obtain ⟨l₀, L₀⟩ := read_tmp frame 9 entry.total
  obtain ⟨h₀, H₀⟩ := read_tmp frame 10 entry.total
  obtain ⟨l₁, L₁⟩ := read_tmp frame 11 entry.total
  obtain ⟨h₁, H₁⟩ := read_tmp frame 12 entry.total
  obtain ⟨l₂, L₂⟩ := read_tmp frame 13 entry.total
  obtain ⟨h₂, H₂⟩ := read_tmp frame 14 entry.total
  obtain ⟨l₃, L₃⟩ := read_tmp frame 15 entry.total
  obtain ⟨h₃, H₃⟩ := read_tmp frame 16 entry.total
  obtain ⟨l₄, L₄⟩ := read_tmp frame 17 entry.total
  obtain ⟨h₄, H₄⟩ := read_tmp frame 18 entry.total
  obtain ⟨c₀, hc₀⟩ := read_tmp frame 21 entry.total
  obtain ⟨c₁, hc₁⟩ := read_tmp frame 27 entry.total
  obtain ⟨c₂, hc₂⟩ := read_tmp frame 34 entry.total
  obtain ⟨a, ha⟩ := read_tmp frame 36 entry.total
  obtain ⟨b, hb⟩ := read_tmp frame 37 entry.total
  obtain ⟨⟨rq, rt, ru, rv, rr, rs, delta, -⟩, _, cmp, ⟨p₁, p₂, mul, sq, -⟩, mid₁, mid₂, pick,
    fix, rf, prod, add, add', top, -⟩ := checks
  have Q := check_bound entry hp rq hq
  have T := check_bound entry hp rt ht
  have U := check_bound entry hp ru hu
  have V := check_bound entry hp rv hv
  have R := check_bound entry hp rr hrem
  have S := check_bound entry hp rs hs
  have lt := WideDiv.compare_sound entry hp (by omega) D E R S hd hrem (read_diff delta he hs) cmp
  have low := Option.some.inj ((read_diff p₂ (read_plus p₁ L₀ hrem) hx).symm.trans
    (read_times mul hc₀ rfl))
  have bit := Option.some.inj (hc₀.symm.trans (read_times sq hc₀ hc₀))
  obtain ⟨m, C₁⟩ := WideDiv.middle_sound entry hp (by omega) hc₀ H₀ L₁ L₂ hs hy hc₁ mid₁
  obtain ⟨n, C₂⟩ := WideDiv.middle_sound entry hp (by omega) hc₁ H₁ H₂ L₃ L₄ hz hc₂ mid₂
  have chosen := WideDiv.select_sound hu hv hd he ha hb pick
  have small := check_bound entry hp rf (read_plus fix ha rfl)
  have high := Option.some.inj (hw.symm.trans
    (read_plus top (read_plus add' (read_plus add hc₂ H₄) H₃) (read_times prod ha hb)))
  refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 12], [q, t, u, v], [r, s], [q, d, h₀, l₀],
    [q, e, h₂, l₂], [t, d, h₁, l₁], [t, e, h₃, l₃], [u, d, h₄, l₄]],
    ?_, rfl, p + Felt.ofInt k, x, y, z, w, d, e, q, t, u, v, r, s,
    h₀, l₀, h₁, l₁, h₂, l₂, h₃, l₃, h₄, l₄, rfl, rfl, Q, T, U,
    WideDiv.quad X Y Z Q T U V D E R S lt low bit m C₁ n C₂ chosen small high⟩
  simp [evalRefs, eval_advance _ _ hp]
  simp [RefExpr.eval, CellExpr.eval, List.mapM_cons, hq, ht, hu, hv, hrem, hs, hd, he, H₀, L₀,
    H₁, L₁, H₂, L₂, H₃, L₃, H₄, L₄]

end HairyCairoSpec.Refine
