import HairyCairoChecker.Target.Contain

/-! # A bound on the length of every accepted run

`paces` assigns to each instruction a number of steps, and `paceOk` checks that it falls at every
step: a `call` pays for the callee and for what follows. So an accepted run from an entry has at most
as many steps as the number at the entry (`Contained.paced`). This holds for every memory, also for
one that a dishonest prover made, because it follows the code and not the hints.

The numbers are a guess that `paceOk` checks. Code with a loop or recursion has none.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Target
open HairyCairoChecker.V1.Flow

/-! ## The check -/

/-- The number at `o` covers this instruction and the larger of its successors. -/
def paceAt (w : Nat → Nat) (o : Nat) (i : Instr) : Bool :=
  match i.body with
  | .jump (.imm v) true => (target o v).all fun x => w x + 1 ≤ w o
  | .jnz (.imm v) _ => decide (w (o + i.size) + 1 ≤ w o) && (target o v).all fun x => w x + 1 ≤ w o
  | .call (.imm v) true => (target o v).all fun x => w x + w (o + i.size) + 1 ≤ w o
  | .ret => decide (1 ≤ w o)
  | _ => decide (w (o + i.size) + 1 ≤ w o)

/-- Every instruction is covered. -/
def paceOk (t : Table) (w : Nat → Nat) : Bool :=
  (List.range t.size).all fun o => (t.at o).all fun x => paceAt w o x.1

/-- Every instruction costs something. -/
theorem pace_pos {ws : List Int} {t : Table} {rets : Nat → Bool} {w : Nat → Nat} {o : Nat} {i : Instr}
    (paid : paceAt w o i = true) (so : succOk ws t rets o i = true) : 1 ≤ w o := by
  rcases i with ⟨body, inc⟩
  cases body with
  | assertEq | qm31 | blake | addAp | ret =>
    simp only [paceAt, decide_eq_true_eq] at paid
    omega
  | jump tg rel =>
    cases tg <;> cases rel <;> simp only [succOk, Bool.false_eq_true, Option.any_eq_true] at so
    obtain ⟨a, ha, _⟩ := so
    simp only [paceAt, ha, Option.all_some, decide_eq_true_eq] at paid
    omega
  | jnz tg =>
    cases tg <;> simp only [succOk, Bool.false_eq_true] at so
    simp only [paceAt, Bool.and_eq_true, decide_eq_true_eq] at paid
    omega
  | call tg rel =>
    cases tg <;> cases rel <;>
      simp only [succOk, Bool.false_eq_true, Bool.and_eq_true, Option.any_eq_true] at so
    obtain ⟨_, a, ha, _⟩ := so
    simp only [paceAt, ha, Option.all_some, decide_eq_true_eq] at paid
    omega

/-! ## Along a run -/

variable {m : Memory} {base : Nat} {ws : List Int} {t : Table} {rets : Nat → Bool}
  {entries : List Nat} {F₀ : Nat} {w : Nat → Nat} {x y : Registers}

/-- What the suspended frames above the entry frame still have to run. -/
inductive Owes (m : Memory) (base : Nat) (F₀ : Nat) (w : Nat → Nat) : Nat → Nat → Prop where
  /-- The entry frame suspends nothing. -/
  | entry : Owes m base F₀ w F₀ 0
  /-- The caller goes on at the saved address. -/
  | call {f k o : Nat} {r g : Felt} : frameRead m f (-1) = some r → r.val = base + o →
      frameRead m f (-2) = some g → Owes m base F₀ w g.val k → Owes m base F₀ w f (w o + k)

/-- **Each step pays one.** -/
theorem pace_step (ok : flowOk ws t rets entries = true) (pace : paceOk t w = true)
    (hl : Loaded m base ws) (hb : base + ws.length < 2 ^ 64) (stay : ¬ Leaves base rets F₀ x)
    (h : Inside m base ws t F₀ x) (ap : x.ap < 2 ^ 64) {k : Nat} (owes : Owes m base F₀ w x.fp k)
    (step : Step m x y) :
    ∃ k', Owes m base F₀ w y.fp k' ∧ w (y.pc - base) + k' + 1 ≤ w (x.pc - base) + k := by
  obtain ⟨o, pc, st⟩ := h.pc
  obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
  obtain ⟨sl, hv, so⟩ := flowOk_entry ok e
  have lt := h.lt ok
  have sem := Instr.sem_of_step hv (pc ▸ loaded_slice hl sl) step
  have paid := List.all_eq_true.mp pace o (List.mem_range.mpr (Table.at_lt e))
  simp only [e, Option.all_some] at paid
  have here : x.pc - base = o := by omega
  have big := prime_big
  rw [here]
  -- Within a frame.
  have next : ∀ a, y.pc = base + a → y.fp = x.fp → w a + 1 ≤ w o →
      ∃ k', Owes m base F₀ w y.fp k' ∧ w (y.pc - base) + k' + 1 ≤ w o + k := by
    intro a p q le
    refine ⟨k, q ▸ owes, ?_⟩
    rw [p, Nat.add_sub_cancel_left]
    omega
  have jump : ∀ (v : Int) (a : Nat), target o v = some a → a < ws.length →
      (x.pc + (Felt.ofInt v).val) % PRIME = base + a := by
    intro v a s near
    simp only [target] at s
    split at s
    · cases s
      rw [rel_target (by omega) (by omega)]; omega
    · cases s
  rcases ins with ⟨body, inc⟩
  cases body with
  | assertEq | qm31 | blake =>
    obtain ⟨_, p, _, q⟩ := sem
    exact next _ (by rw [p, pc, Nat.add_assoc]) q (by simpa [paceAt] using paid)
  | addAp =>
    obtain ⟨_, _, p, _, q⟩ := sem
    exact next _ (by rw [p, pc, Nat.add_assoc]) q (by simpa [paceAt] using paid)
  | jump tg rel =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      cases rel
      · simp [succOk] at so
      · obtain ⟨u, hu, p, _, q⟩ := sem
        cases hu
        simp only [succOk, Option.any_eq_true] at so
        obtain ⟨a, ha, s⟩ := so
        exact next a (p.trans (jump v a ha (flowOk_lt ok s))) q (by simpa [paceAt, ha] using paid)
  | jnz tg cc =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      obtain ⟨xv, _, z, nz, _, q⟩ := sem
      simp only [succOk, Bool.and_eq_true, Option.any_eq_true] at so
      obtain ⟨_, a, ha, s⟩ := so
      simp only [paceAt, ha, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at paid
      by_cases zero : xv = 0
      · exact next _ (by rw [z zero, pc, Nat.add_assoc]) q paid.1
      · obtain ⟨u, hu, p⟩ := nz zero
        cases hu
        exact next a (p.trans (jump v a ha (flowOk_lt ok s))) q paid.2
  | call tg rel =>
    cases tg with
    | deref _ => simp [succOk] at so
    | imm v =>
      cases rel
      · simp [succOk] at so
      · obtain ⟨u, hu, m0, m1, p, _, q⟩ := sem
        cases hu
        simp only [succOk, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at so
        obtain ⟨s1, a, ha, _⟩ := so
        have near := flowOk_lt ok s1
        simp only [paceAt, ha, Option.all_some, decide_eq_true_eq] at paid
        have fpx := h.inv.fp
        have r1 : frameRead m y.fp (-1) =
            some (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) true, inc⟩)) := by
          simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, q]
          rw [addr_eq (by omega)]
          simpa [show ((x.ap : Int) + 2 + -1).toNat = x.ap + 1 by omega] using m1
        have r2 : frameRead m y.fp (-2) = some (Felt.ofNat' x.fp) := by
          simp only [frameRead, CellRef.read, CellRef.addr, Registers.base, q]
          rw [addr_eq (by omega)]
          simpa [show ((x.ap : Int) + 2 + -2).toNat = x.ap by omega] using m0
        have back : (Felt.ofNat' x.fp).val = x.fp := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt fpx]
        have site : (Felt.ofNat' (x.pc + Instr.size ⟨.call (.imm v) true, inc⟩)).val =
            base + (o + Instr.size ⟨.call (.imm v) true, inc⟩) := by
          rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
        refine ⟨_, .call r1 site r2 (back.symm ▸ owes), ?_⟩
        have there : y.pc = base + a := by
          simp only [target] at ha
          split at ha
          · next pos =>
            cases ha
            have far : ((o : Int) + v).toNat ≤ ws.length + 2 ^ 32 := by
              rename_i s2
              rcases s2 with s2 | s2
              · have := flowOk_lt ok s2; omega
              · exact s2.2
            rw [p]; simp only [jumpTarget, ite_true]; rw [rel_target (by omega) (by omega)]; omega
          · cases ha
        rw [there, Nat.add_sub_cancel_left]
        omega
  | ret =>
    have hr : rets o = true := by simpa [succOk] using so
    have ne : x.fp ≠ F₀ := fun same => stay ⟨⟨o, hr, pc⟩, same⟩
    obtain ⟨r', g', e1, e2, p, _, q⟩ := sem
    rw [read_fp] at e1 e2
    simp only [paceAt, decide_eq_true_eq] at paid
    cases owes with
    | entry => exact absurd rfl ne
    | @call _ k a r g h1 h2 h3 rest =>
      cases e1.symm.trans h1
      cases e2.symm.trans h3
      refine ⟨k, q ▸ rest, ?_⟩
      rw [p, h2, Nat.add_sub_cancel_left]
      omega

/-- **The whole run.** `leave` says that the `ret` of the entry frame goes to the caller, which is a
fact about the public frame. -/
theorem run_length (ok : flowOk ws t rets entries = true) (pace : paceOk t w = true) {g : Nat}
    (small : growthOk t g = true) (tail : noTail ws t = true) (hl : Loaded m base ws)
    (hb : base + ws.length < 2 ^ 64) {fin : Nat}
    (leave : ∀ u v, Inside m base ws t F₀ u → Leaves base rets F₀ u → u.ap < 2 ^ 64 → Step m u v →
      v.pc = fin)
    {n : Nat} {x z : Registers} (run : RunS m (·.pc ≠ fin) n x z) (done : z.pc = fin)
    (start : Inside m base ws t F₀ x) (short : x.ap + n * g < 2 ^ 64) :
    ∀ {k}, Owes m base F₀ w x.fp k → n ≤ w (x.pc - base) + k := by
  induction run with
  | done => exact fun _ => Nat.zero_le _
  | @step n x y z away a rest ih =>
    intro k owes
    have mul : (n + 1) * g = n * g + g := Nat.succ_mul n g
    have ap : x.ap < 2 ^ 64 := by omega
    by_cases l : Leaves base rets F₀ x
    · have there := leave x y start l ap a
      have over : n = 0 := by
        cases rest with
        | done => rfl
        | step far => exact absurd there far
      obtain ⟨⟨o, hr, pc⟩, _⟩ := id l
      obtain ⟨o', pc', st⟩ := start.pc
      obtain rfl : o' = o := by omega
      obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
      have paid := List.all_eq_true.mp pace o' (List.mem_range.mpr (Table.at_lt e))
      simp only [e, Option.all_some] at paid
      have one := pace_pos paid (flowOk_entry ok e).2.2
      rw [show x.pc - base = o' by omega]
      omega
    · have grow := ap_step ok small hl start a
      obtain ⟨k', owes', le⟩ := pace_step ok pace hl hb l start ap owes a
      have := ih done (inside_step ok tail hl hb l start ap a) (by omega) owes'
      omega

/-! ## The numbers of an artifact -/

/-- One backward pass. An instruction gets a number once every successor has one. -/
def pacing (t : Table) (known : Array (Option Nat)) : Array (Option Nat) :=
  (List.range t.size).foldr (fun o ns =>
    let at_ (x : Nat) : Option Nat := (ns[x]?).bind id
    let own : Option Nat := do
      let (i, _) ← t.at o
      match i.body with
      | .jump (.imm v) true => return (← at_ (← target o v)) + 1
      | .jnz (.imm v) _ => return max (← at_ (o + i.size)) (← at_ (← target o v)) + 1
      | .call (.imm v) true => return (← at_ (← target o v)) + (← at_ (o + i.size)) + 1
      | .ret => return 1
      | _ => return (← at_ (o + i.size)) + 1
    ns.setIfInBounds o own) known

/-- Bounds on the steps to the return, after one pass for each function. An instruction without a
bound gets zero, which `paceOk` refuses. -/
def paces (p : V1.Sierra) (A : Artifact) : Array Nat :=
  let t := tableOf p A
  (p.funcs.foldl (fun ns _ => pacing t ns) (pacing t (.replicate t.size none))).map (·.getD 0)

/-- The numbers fit this artifact. -/
def paced (p : V1.Sierra) (A : Artifact) (ns : Array Nat) : Bool :=
  paceOk (tableOf p A) fun o => ns[o]?.getD 0

/-- **The printed bound for a function**, from the numbers `ns`: the one at its entry point. -/
def stepBound (p : V1.Sierra) (A : Artifact) (ns : Array Nat) (f : SFunc) : Nat :=
  ((p.funcs.zip A.cert.entries).filterMap fun x =>
    if x.1 = f then x.2.map fun e => ns[e]?.getD 0 else none).foldl max 0

private theorem le_foldl_max {xs : List Nat} : ∀ {a}, a ≤ xs.foldl max a ∧
    ∀ y ∈ xs, y ≤ xs.foldl max a := by
  induction xs with
  | nil => exact fun {a} => ⟨Nat.le_refl a, nofun⟩
  | cons x xs ih =>
    intro a
    obtain ⟨start, all⟩ := ih (a := max a x)
    refine ⟨Nat.le_trans (Nat.le_max_left a x) start, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right a y) start
    · exact all y hy

variable {p : V1.Sierra} {A : Artifact} {i : Input p} {l : Layout} {e n : Nat} {z : Registers}

/-- **Every accepted run is at most as long as the bound of its function.** The memory, its hints and
its placement are arbitrary, and `Accepts.short` is not what gives the bound. -/
theorem Contained.paced {ns : Array Nat} (h : Contained p A) (pace : paced p A ns = true)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) :
    n ≤ stepBound p A ns i.f := by
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  obtain ⟨⟨⟨⟨⟨ok, small⟩, tail⟩, _⟩, _⟩, _⟩ := cls
  have hl : Loaded m l.base A.casm.bytecode.toList := acc.loaded
  have region := acc.ok.region
  have caller := acc.ok.caller
  rw [show ((abi p).code A).length = A.casm.bytecode.toList.length from rfl] at region caller
  have frame := acc.ok.frame
  have big := prime_big
  have st : (tableOf p A).start e = true := by
    simp only [flowOk, Bool.and_eq_true, List.all_eq_true] at ok
    exact ok.2 e (List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip entry).2, rfl⟩)
  have start : Inside m l.base A.casm.bytecode.toList (tableOf p A) l.fp (l.start e) :=
    ⟨⟨by simp only [Layout.start]; omega, .entry, .inl ⟨e, rfl, st⟩⟩, e, rfl, st⟩
  have long := run_length (w := fun o => ns[o]?.getD 0) ok pace small tail hl (by omega)
    (fun u v _ ⟨⟨o, ho, upc⟩, ufp⟩ ua last =>
      (Refine.ret_step (h.ret_loaded hl (upc ▸ retAt_sound (c := A.casm) (md := A.md)
        (envs := A.report.envs) ho _)) last (by omega)
        (by rw [ufp]; exact acc.saved) (by rw [ufp]; exact acc.ret) (by omega) (by omega)).1)
    acc.run acc.done start acc.short .entry
  refine Nat.le_trans long ?_
  simp only [Layout.start, Nat.add_sub_cancel_left, Nat.add_zero]
  exact le_foldl_max.2 _ (List.mem_filterMap.mpr ⟨(i.f, some e), entry, by simp⟩)

end HairyCairoChecker.V1.Target
