import HairyCairoSpec.Refine.Implements

/-! # Proof tools for libfunc bodies

Small lemmas the per-libfunc proofs share: taking the first step of a run at a known
instruction, stopping at an exit, and moving reference values between states that agree on
`ap` and `fp`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Open the hypothesis that a specialised implementation exists: the shape of its inputs, the cells
that they name, and the side conditions. -/
macro "unfold_impl " f:ident " at " h:ident " with " p:Lean.Parser.Tactic.rcasesPatMed : tactic => `(tactic| (
  unfold $f at $h:ident
  split at $h:ident
  rotate_left
  · cases $h:ident
  try simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.pure_def, Option.some.injEq] at $h:ident
  obtain $p := $h:ident))

/-- The first step of a run that starts inside and ends outside, at a loaded instruction. -/
theorem _root_.HairyCairoSpec.Casm.RunIn.stepAt {mem : Memory} {inside : Nat → Prop} {n : Nat} {s u : Registers}
    {ins : Instr} (h : RunIn mem inside n s u) (hin : inside s.pc) (hout : ¬ inside u.pc)
    (hv : ins.valid = true) (hl : Loaded mem s.pc ins.words) :
    ∃ t m, n = m + 1 ∧ ins.Sem mem s t ∧ RunIn mem inside m t u := by
  have hne : u.pc ≠ s.pc := fun he => hout (he ▸ hin)
  obtain ⟨t, m, rfl, _, hs, hr⟩ := h.first hne
  exact ⟨t, m, rfl, Instr.sem_of_step hv hl hs, hr⟩

theorem CellRef.read_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (c : CellRef) : c.read mem t = c.read mem s := by
  simp [CellRef.read, CellRef.addr, Registers.base]
  cases c.register <;> simp [hap, hfp]

theorem DerefOrImm.eval_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (b : DerefOrImm) : b.eval mem t = b.eval mem s := by
  cases b <;> simp [DerefOrImm.eval, CellRef.read_congr hap hfp]

theorem CellExpr.eval_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (e : CellExpr) : e.eval mem t = e.eval mem s := by
  cases e with
  | deref c => simp [CellExpr.eval, CellRef.read_congr hap hfp]
  | doubleDeref c k => simp [CellExpr.eval, CellRef.read_congr hap hfp]
  | imm v => rfl
  | binOp op a b =>
    cases op <;> simp [CellExpr.eval, CellRef.read_congr hap hfp, DerefOrImm.eval_congr hap hfp]

theorem evalRefs_congr {mem : Memory} {s t : Registers} (hap : t.ap = s.ap)
    (hfp : t.fp = s.fp) (rs : List RefExpr) : evalRefs mem t rs = evalRefs mem s rs := by
  unfold evalRefs RefExpr.eval
  congr 1; funext r; congr 1; funext e; exact CellExpr.eval_congr hap hfp e

/-- A relative jump by a small non-negative immediate from a real address lands where expected. -/
theorem relJump_small {pc : Nat} {k : Int} (hpc : pc < 2 ^ 65) (h0 : 0 ≤ k) (h1 : k < 2 ^ 32) :
    (pc + (Felt.ofInt k).val) % PRIME = pc + k.toNat := by
  rw [Felt.val_ofInt_of_nonneg h0 (by rw [PRIME_eq]; omega), PRIME_eq]
  omega

/-- `ap += k` for a small `k` from a real address. -/
theorem apAdd_small {ap : Nat} {k : Int} (hap : ap < 2 ^ 65) (h0 : 0 ≤ k) (h1 : k < 2 ^ 32) :
    (ap + (Felt.ofInt k).val) % PRIME = ap + k.toNat := relJump_small hap h0 h1

/-- Mapping a partial function over a list, one element at a time. `Env.get`, `RefExpr.eval` and
`evalRefs` are such maps, so this takes all of them apart. -/
theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = some ys ↔ ∃ y zs, f x = some y ∧ xs.mapM f = some zs ∧ ys = y :: zs := by
  rw [List.mapM_cons]
  cases f x <;> cases xs.mapM f <;> simp [eq_comm]

/-- The result at an index comes from the argument at that index. -/
theorem mapM_getElem? {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → ∀ {b : Nat} {y : β}, ys[b]? = some y → ∃ x, xs[b]? = some x ∧ f x = some y
  | [], _, h, _, _, hy => by cases h; cases hy
  | x :: _, _, h, 0, _, hy => by obtain ⟨_, _, hz, _, rfl⟩ := mapM_cons_some.mp h; cases hy; exact ⟨x, rfl, hz⟩
  | _ :: _, _, h, _ + 1, _, hy => by
    obtain ⟨_, _, _, hzs, rfl⟩ := mapM_cons_some.mp h
    exact mapM_getElem? hzs hy

/-- The two cells of a pair are references of their own. -/
theorem RefExpr.eval_pair {mem : Memory} {s : Registers} {a b : CellExpr} {v : Value}
    (h : RefExpr.eval mem s [a, b] = some v) :
    ∃ x y, RefExpr.eval mem s [a] = some [x] ∧ RefExpr.eval mem s [b] = some [y] ∧ v = [x, y] := by
  obtain ⟨x, _, hx, rest, rfl⟩ := mapM_cons_some.mp h
  obtain ⟨y, _, hy, ⟨⟩, rfl⟩ := mapM_cons_some.mp rest
  exact ⟨x, y, mapM_cons_some.mpr ⟨x, [], hx, rfl, rfl⟩, mapM_cons_some.mpr ⟨y, [], hy, rfl, rfl⟩, rfl⟩

/-- Reading the value of a one-cell deref reference. -/
theorem evalRefs_single_deref {mem : Memory} {s : Registers} {c : CellRef} {vs : List Value} :
    evalRefs mem s [[.deref c]] = some vs ↔ ∃ x, c.read mem s = some x ∧ vs = [[x]] := by
  simp only [evalRefs, RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨x, hx, _, rfl, rfl⟩, _, rfl, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨[x], ⟨x, hx, [], rfl, rfl⟩, [], rfl, rfl⟩

theorem evalRefs_nil (mem : Memory) (s : Registers) : evalRefs mem s [] = some [] := rfl

theorem evalRefs_cons {mem : Memory} {s : Registers} {r : RefExpr} {rs : List RefExpr}
    {vs : List Value} :
    evalRefs mem s (r :: rs) = some vs ↔
      ∃ v vs', r.eval mem s = some v ∧ evalRefs mem s rs = some vs' ∧ vs = v :: vs' := mapM_cons_some

/-- Reading a buffer reference `[c] + k`: the pointer value plus `k`. -/
theorem RefExpr.eval_asBuffer {mem : Memory} {s : Registers} {r : RefExpr} {c : CellRef} {k : Nat}
    {v : Value} (h : r.asBuffer = some (c, k)) (hv : r.eval mem s = some v) :
    ∃ p, c.read mem s = some p ∧ v = [p + Felt.ofInt k] := by
  unfold RefExpr.asBuffer at h
  split at h
  · cases h
    obtain ⟨p, _, hp, ⟨⟩, rfl⟩ := mapM_cons_some.mp hv
    refine ⟨p, hp, ?_⟩
    have : Felt.ofInt ((0 : Nat) : Int) = 0 := by decide
    rw [this]; simp
  · rename_i c' k'
    split at h
    · rename_i hk
      cases h
      obtain ⟨_, _, sum, ⟨⟩, rfl⟩ := mapM_cons_some.mp hv
      simp only [CellExpr.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at sum
      obtain ⟨p, hp, rfl⟩ := sum
      refine ⟨p, hp, ?_⟩
      rw [Int.toNat_of_nonneg hk]
      rfl
    · cases h
  · cases h

theorem CellRef.read_ap0 (mem : Memory) (s : Registers) :
    CellRef.read mem s ⟨.ap, 0⟩ = mem s.ap := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega)]
  simp

theorem read_ap (mem : Memory) (s : Registers) (o : Int) (h : 0 ≤ (s.ap : Int) + o) :
    CellRef.read mem s ⟨.ap, o⟩ = mem ((s.ap : Int) + o).toNat := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq h]; rfl

/-- The value of the output buffer `[c] + (k + j)`. -/
theorem evalRefs_buffer {mem : Memory} {s : Registers} {c : CellRef} {p : Felt} {k : Int}
    (hp : c.read mem s = some p) :
    (RefExpr.eval mem s [.binOp .add c (.imm k)]) = some [p + Felt.ofInt k] := by
  simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hp]

/-! ## Taking the inputs apart -/

section
variable {mem : Memory} {s : Registers}

/-- A single dereferenced input. -/
theorem inputCell {r : RefExpr} {c : CellRef}
    {rs : List RefExpr} {vs : List Value} (hr : r.asDeref = some c)
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x xs, c.read mem s = some x ∧ evalRefs mem s rs = some xs ∧ vs = [x] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  rw [RefExpr.eval_asDeref hr] at hv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨x, xs, hx, hxs, rfl⟩

/-- A single cell input or an immediate. -/
theorem inputOperand {r : RefExpr} {c : DerefOrImm}
    {rs : List RefExpr} {vs : List Value} (hr : r.asDerefOrImm = some c)
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x xs, c.eval mem s = some x ∧ evalRefs mem s rs = some xs ∧ vs = [x] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  rw [RefExpr.eval_asDerefOrImm hr] at hv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨x, xs, hx, hxs, rfl⟩

/-- A pointer with a static offset, including the offset-zero case. -/
theorem inputBuffer {r : RefExpr} {c : CellRef} {k : Nat}
    {rs : List RefExpr} {vs : List Value} (hr : r.asBuffer = some (c, k))
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ p xs, c.read mem s = some p ∧ evalRefs mem s rs = some xs ∧
      vs = [p + Felt.ofInt k] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hr hv
  exact ⟨p, xs, hp, hxs, rfl⟩

/-- The inputs are a range-check pointer and one cell. -/
theorem input_rc {rrc ra : RefExpr} {rc a : CellRef} {k : Nat} {vs : List Value}
    (hrc : rrc.asBuffer = some (rc, k)) (ha : ra.asDeref = some a)
    (h : evalRefs mem s [rrc, ra] = some vs) :
    ∃ p x, rc.read mem s = some p ∧ a.read mem s = some x ∧ vs = [[p + Felt.ofInt k], [x]] := by
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hrc h
  obtain ⟨x, _, hx, ⟨⟩, rfl⟩ := inputCell ha tail
  exact ⟨p, x, hp, hx, rfl⟩

/-- The inputs are a range-check pointer and two cells. -/
theorem inputs_rc {rrc ra rb : RefExpr} {rc a b : CellRef} {k : Nat} {vs : List Value}
    (hrc : rrc.asBuffer = some (rc, k)) (ha : ra.asDeref = some a) (hb : rb.asDeref = some b)
    (h : evalRefs mem s [rrc, ra, rb] = some vs) :
    ∃ p x y, rc.read mem s = some p ∧ a.read mem s = some x ∧ b.read mem s = some y ∧
      vs = [[p + Felt.ofInt k], [x], [y]] := by
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hrc h
  obtain ⟨x, _, hx, last, rfl⟩ := inputCell ha tail
  obtain ⟨y, _, hy, ⟨⟩, rfl⟩ := inputCell hb last
  exact ⟨p, x, y, hp, hx, hy, rfl⟩

end

/-! ## Code without instructions -/

/-- No instructions, and a fallthrough that only names its outputs. -/
abbrev Compiled.names (outs : List RefExpr) : Compiled := ⟨[], [⟨.fallthrough, 0, 0, outs⟩], 0, none⟩

theorem Compiled.names_outside (outs : List RefExpr) (base pc : Nat) :
    ¬ InRange base (Compiled.names outs).size pc := by
  simp only [Compiled.size, codeSize_nil, InRange]
  omega

theorem Compiled.Setting.names {outs ins : List RefExpr} {sem : LibfuncSem} {mem : Memory} {s : Registers}
    {vals : List Value} (pc : s.pc < 2 ^ 64) (ap : s.ap < 2 ^ 64) (inputs : evalRefs mem s ins = some vals)
    (typed : sem.pre vals) (total : ∀ a, (mem a).isSome) :
    (Compiled.names outs).Setting sem ins mem s vals where
  loaded i hi := by cases hi
  pcBound := pc
  apBound := ap
  exitsOutside _ _ := Compiled.names_outside _ _ _
  inputs := inputs
  typed := typed
  rc _ _ h := by cases h
  total := total

end HairyCairoSpec.Refine
