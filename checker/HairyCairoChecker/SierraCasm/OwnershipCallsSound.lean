import HairyCairoChecker.SierraCasm.OwnershipCalls
import HairyCairoSpec.Refine.OwnershipFrameSound

/-! # Append rights across calls: the theorem

`Calls.planOk` accepts a plan. This file proves that the plan then holds at
every state of every run, at any call depth and through recursion.

* `Stack k I x f ts`: the suspended callers of the function `x` that runs in
  frame `f`. Each keeps its own rights and what it knows, and is ready for
  every return its callee claims. `ts` are the rights of all of them.
* `At k`: the running function owns `cur`, its callers own `kept`, all of them
  together are `Owns`, so no array has two owners anywhere in the call chain, and
  one of the plan's alternatives holds.
* `at_step`: every step keeps `At`. A `call` moves the wanted rights to the callee and pushes
  the caller, a `ret` pops it and gives it the returned rights.
* `at_entry`: `At 0`, from `EntryContract` for the shape of the entry
  function's signature. This is the only use of the caller's promise.
* `program_calls_fresh`: every store of every `array_append` is `Fresh`.
-/

namespace HairyCairoChecker.V1.Calls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Abstract (moves)
open HairyCairoSpec.Refine.Ownership.Calls
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Write

/-- **The suspended callers** of function `x` in frame `f`, which own `ts`. -/
inductive Stack (W : World) (t : Table) (π : Plan) (F₀ k : Nat) (I : List Label) :
    Nat → Nat → List Right → Prop
  /-- The entry function has no caller. -/
  | root {x : Nat} : t.start x = true → Stack W t π F₀ k I x F₀ []
  /-- `x` was called from `x'` in registers `rc`, and returns to `back`. -/
  | call {x x' back : Nat} {rc : Registers} {s : Frame} {mine rest : List Right} {R g : Felt} :
      W.heap.mem (rc.ap + 1) = some R → R.val = W.heap.base + back → W.Elsewhere (rc.ap + 1) →
      W.heap.mem rc.ap = some g → g.val = rc.fp → t.start back = true → Holds W k I rc s mine →
      (∀ q ∈ (π.claim t x).posts, arrives π x' back (s.resume back q) = true) →
      ((π.claim t x).clean = true ∨ mine = [] ∧ (π.claim t x').clean = false) →
      Stack W t π F₀ k I x' rc.fp rest → Stack W t π F₀ k I x (rc.ap + 2) (mine ++ rest)

variable {W : World} {t : Table} {π : Plan} {F₀ k : Nat} {I I' : List Label} {x f : Nat}
  {ts cur kept : List Right}

theorem Stack.mono {k' : Nat} (h : Stack W t π F₀ k I x f ts) (le : k ≤ k') (n : Newer W k I I') :
    Stack W t π F₀ k' I' x f ts := by
  induction h with
  | root s => exact .root s
  | call a b c d e g h i j _ ih => exact .call a b c d e g (h.mono le n) i j ih

/-- **A function that may read anywhere runs with no right suspended.** -/
theorem Stack.unclean (h : Stack W t π F₀ k I x f ts) (c : (π.claim t x).clean = false) : ts = [] := by
  induction h with
  | root => rfl
  | call _ _ _ _ _ _ _ _ j _ ih =>
    rcases j with j | ⟨rfl, j⟩
    · rw [c] at j; contradiction
    · simpa using ih j

/-- **The rights at step `k`.** -/
def At (W : World) (ws : List Int) (t : Table) (π : Plan) (F₀ k : Nat) : Prop :=
  ∃ x cur kept, Owns W k (cur ++ kept) ∧
    Stack W t π F₀ k (labels (cur ++ kept)) x (W.heap.tr k).fp kept ∧
    ((∃ o, (W.heap.tr k).pc = W.heap.base + o ∧ t.start o = true ∧ π.fn o = x ∧
        ∃ s ∈ π.at o, Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur) ∨
      (W.heap.base + ws.length ≤ (W.heap.tr k).pc ∧ t.start x = false ∧
        (W.heap.tr k).ap = (W.heap.tr k).fp))

/-- A checked arrival in a frame that holds. -/
theorem at_arrive {ws : List Int} {s : Frame} {a : Nat} (own : Owns W k (cur ++ kept))
    (st : Stack W t π F₀ k (labels (cur ++ kept)) x (W.heap.tr k).fp kept)
    (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur) (ok : arrives π x a s = true)
    (sa : t.start a = true) (pc : (W.heap.tr k).pc = W.heap.base + a) : At W ws t π F₀ k := by
  simp only [arrives, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨s', m, cur', own', h', sub⟩ := h.coversAny own ok.2
  exact ⟨x, cur', kept, own', st.mono (Nat.le_refl k) (.of_sub sub), .inl ⟨a, pc, sa, ok.1, s', m, h'⟩⟩

/-- **A return.** The callee is in a state its claim allows. -/
theorem at_return {ws : List Int} (v : W.Valid) {ins : Instr} (ex : W.Exec k ins) (thr : ins.through = none)
    (sem : retInstr.Sem W.heap.mem (W.heap.tr k) (W.heap.tr (k + 1))) (own : Owns W k (cur ++ kept))
    (st : Stack W t π F₀ k (labels (cur ++ kept)) x (W.heap.tr k).fp kept)
    (inner : t.start x = true → (W.heap.tr k).fp ≠ F₀) {q : Frame} (mq : q ∈ (π.claim t x).posts)
    (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) q cur) : At W ws t π F₀ (k + 1) := by
  have none : ∀ c, ins.throughCell W.heap.mem (W.heap.tr k) = some c → False := fun c hc => by
    rw [Instr.throughCell_none thr] at hc; contradiction
  obtain ⟨r', g', e1, e2, hpc, hap, hfp⟩ := sem
  generalize hf : (W.heap.tr k).fp = f at st
  cases st with
  | root s => exact (inner s hf).elim
  | @call _ x' back rc s mine rest R g m1 eR src m0 eg sb hs post _ below =>
    have a1 : CellRef.addr (W.heap.tr k) ⟨.fp, -1⟩ = some (rc.ap + 1) := by
      simp only [CellRef.addr, Registers.base, hf]; rw [addr_eq (by omega)]; congr 1; omega
    have a2 : CellRef.addr (W.heap.tr k) ⟨.fp, -2⟩ = some rc.ap := by
      simp only [CellRef.addr, Registers.base, hf]; rw [addr_eq (by omega)]; congr 1; omega
    simp only [CellRef.read, a1, a2, Option.bind_some, m1, m0, Option.some.injEq] at e1 e2
    subst e1; subst e2
    have hh := (hs.resume (back := back) h hf hap (hfp.trans eg) src m1 eR).mono (Nat.le_succ k) .refl
    have own' := own.step v ex fun c hc => (none c hc).elim
    rw [← List.append_assoc] at own' hh
    refine at_arrive own' ?_ hh (post q mq) sb (by rw [hpc, eR])
    rw [hfp, eg, List.append_assoc]
    exact below.mono (Nat.le_succ k) .refl

theorem returnOk_ok {c : Claim} {s : Frame} {r : Registers} (own : Owns W k (cur ++ kept))
    (h : Holds W k (labels (cur ++ kept)) r s cur) (ok : returnOk c s = true) :
    ∃ q ∈ c.posts, ∃ cur', Owns W k (cur' ++ kept) ∧ Holds W k (labels (cur' ++ kept)) r q cur' ∧
      ∀ l ∈ labels (cur' ++ kept), l ∈ labels (cur ++ kept) := by
  simp only [returnOk, Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · exact h.coversAny own ok
  · split at ok
    · next g _ =>
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ok
      by_cases z : g.read W.heap.mem r = some 0
      · obtain ⟨s', e, h'⟩ := h.assume (c := g) (zero := true) (by simp [z])
        have := ok.1; simp only [e, Option.all_some] at this
        exact h'.coversAny own this
      · obtain ⟨s', e, h'⟩ := h.assume (c := g) (zero := false) (by simp [z])
        have := ok.2; simp only [e, Option.all_some] at this
        exact h'.coversAny own this
    · contradiction

/-- A relative target is the offset `target` computes. -/
theorem goes {base o z pc pc' : Nat} {v : Int} {len : Nat} (hb : base + len < 2 ^ 64) (ho : o < len)
    (hz : target o v = some z) (le : z ≤ len + 2 ^ 32) (pc_at : pc = base + o)
    (hpc : pc' = (pc + (Felt.ofInt v).val) % PRIME) : pc' = base + z := by
  unfold target at hz
  split at hz
  · next h0 =>
    cases hz
    rw [hpc, rel_target (by omega) (by omega), pc_at]
    omega
  · contradiction

/-- **A call.** -/
theorem at_call {ws : List Int} (v : W.Valid) (hb : W.heap.base + ws.length < 2 ^ 64)
    (fpl : (W.heap.tr k).fp < PRIME) {o a : Nat} {w : Int} {inc : Bool}
    (ex : W.Exec k ⟨.call (.imm w) true, inc⟩) (pc : (W.heap.tr k).pc = W.heap.base + o)
    (sb : t.start (o + Instr.size ⟨.call (.imm w) true, inc⟩) = true)
    (lb : o + Instr.size ⟨.call (.imm w) true, inc⟩ < ws.length)
    (pc' : (W.heap.tr (k + 1)).pc = W.heap.base + a) (far : t.start a = false → ws.length ≤ a)
    (own : Owns W k (cur ++ kept)) (st : Stack W t π F₀ k (labels (cur ++ kept)) x (W.heap.tr k).fp kept)
    {s : Frame} (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur)
    (cl : ((π.claim t a).clean || !(π.claim t x).clean) = true)
    (enter : (!t.start a || (π.fn a == a && ((π.claim t a).wants.frame).coversAny (π.at a))) = true)
    (ok : callOk t π x a (o + Instr.size ⟨.call (.imm w) true, inc⟩) s = true) :
    At W ws t π F₀ (k + 1) := by
  have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace k ex.1)
  obtain ⟨_, _, m0, m1, _, hap, hfp⟩ := sem
  have none : ∀ c, Instr.throughCell ⟨.call (.imm w) true, inc⟩ W.heap.mem (W.heap.tr k) = some c → False :=
    fun c hc => by rw [Instr.throughCell_none rfl] at hc; contradiction
  have big := prime_big
  unfold callOk at ok
  simp only at ok
  split at ok
  · contradiction
  · next s' hs =>
    obtain ⟨got, mine, own', hg, hm, un, sub⟩ := h.give own hfp hap hs
    have own1 := own'.step v ex fun c hc => (none c hc).elim
    have stack : Stack W t π F₀ (k + 1) (labels (got ++ (mine ++ kept))) a ((W.heap.tr k).ap + 2)
        (mine ++ kept) := by
      refine .call m1 ?_ (.back ex) m0 ?_ sb (hm.mono (Nat.le_succ k) .refl)
        (fun q mq => List.all_eq_true.mp ok q mq) ?_ (st.mono (Nat.le_succ k) (.of_sub sub))
      · rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Felt.val_ofNat', Nat.mod_eq_of_lt fpl]
      · cases e : (π.claim t a).clean with
        | true => exact .inl rfl
        | false => exact .inr ⟨un e, by simpa [e] using cl⟩
    rw [← hfp] at stack
    cases sa : t.start a with
    | true =>
      simp only [sa, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at enter
      exact at_arrive own1 stack (hg.mono (Nat.le_succ k) .refl)
        (by simp [arrives, enter.1, enter.2]) sa pc'
    | false =>
      have less : ∀ l ∈ labels ([] ++ (mine ++ kept)), l ∈ labels (got ++ (mine ++ kept)) := fun l m => by
        simp only [labels, List.map_append, List.mem_append] at m ⊢
        exact .inr (by simpa using m)
      exact ⟨a, [], mine ++ kept, own1.sub (List.sublist_append_right _ _),
        stack.mono (Nat.le_refl _) (.of_sub less), .inr ⟨by have := far sa; omega, sa, by omega⟩⟩

/-- **Every step keeps the rights.** -/
theorem at_step {ws : List Int} (v : W.Valid) {rets : Nat → Bool} {entries : List Nat}
    (flow : flowOk ws t rets entries = true)
    (ok : flowsOk W.heap.image.length t W.heap.sites π = true) (hl : Loaded W.heap.mem W.heap.base ws)
    (hb : W.heap.base + ws.length < 2 ^ 64) (hk : k < W.heap.n)
    (runtime : W.heap.base + ws.length ≤ (W.heap.tr k).pc →
      Loaded W.heap.mem (W.heap.tr k).pc retInstr.words)
    (fpl : (W.heap.tr k).fp < PRIME) (hap : (W.heap.tr k).ap < 2 ^ 64)
    (retPc : ∀ o, rets o = true → (W.heap.tr k).pc = W.heap.base + o → (W.heap.tr k).fp ≠ F₀)
    (h : At W ws t π F₀ k) : At W ws t π F₀ (k + 1) := by
  obtain ⟨x, cur, kept, own, st, pcs⟩ := h
  rcases pcs with ⟨o, pc, so, fn, s, ms, hs⟩ | ⟨far, sx, ap⟩
  · obtain ⟨⟨ins, fo⟩, e⟩ := Table.start_iff.mp so
    obtain ⟨sl, hv, succ⟩ := flowOk_entry flow e
    have lo := flowOk_lt flow so
    have ex : W.Exec k ins := ⟨hk, pc ▸ loaded_slice hl sl, hv⟩
    have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace k hk)
    have edge : edgeOk W.heap.image.length t W.heap.sites π o ins = true := by
      simpa [e] using List.all_eq_true.mp ok o (List.mem_range.mpr (Table.at_lt e))
    -- Every instruction but `call` and `ret` stays in the frame.
    have plain : (dead ins || (π.at o).all (stepOk W.heap.image.length t W.heap.sites π x o ins)) = true →
        (W.heap.tr (k + 1)).fp = (W.heap.tr k).fp →
        ∃ cur' s', Owns W (k + 1) (cur' ++ kept) ∧
          Stack W t π F₀ (k + 1) (labels (cur' ++ kept)) x (W.heap.tr (k + 1)).fp kept ∧
          Holds W (k + 1) (labels (cur' ++ kept)) (W.heap.tr (k + 1)) s' cur' ∧
          s' = (s.exec W.heap.image.length W.heap.sites o ins).1 ∧
          stepOk W.heap.image.length t W.heap.sites π x o ins s = true := by
      intro good fp
      simp only [Bool.or_eq_true] at good
      rcases good with d | good
      · exact (dead_ok sem d).elim
      · have good := List.all_eq_true.mp good s ms
        have placed : (s.exec W.heap.image.length W.heap.sites o ins).2 = true ∨ kept = [] := by
          simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at good
          exact good.1.imp id st.unclean
        obtain ⟨cur', own', h', n⟩ := hs.exec v ex pc hap (.inr fp) own placed
        exact ⟨cur', _, own', fp ▸ st.mono (Nat.le_succ k) n, h', rfl, good⟩
    rcases ins with ⟨body, inc⟩
    unfold edgeOk at edge
    simp only [fn] at edge
    cases body with
    | assertEq a b =>
      obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge sem.2.2.2
      simp only [stepOk, Bool.and_eq_true] at good
      exact at_arrive own' st' h' good.2 succ (by have := sem.2.1; omega)
    | qm31 a b c d =>
      obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge sem.2.2.2
      simp only [stepOk, Bool.and_eq_true] at good
      exact at_arrive own' st' h' good.2 succ (by have := sem.2.1; omega)
    | blake a b c d =>
      obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge sem.2.2.2
      simp only [stepOk, Bool.and_eq_true] at good
      exact at_arrive own' st' h' good.2 succ (by have := sem.2.1; omega)
    | addAp a =>
      obtain ⟨_, _, hpc, _, hfp⟩ := sem
      obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge hfp
      simp only [stepOk, Bool.and_eq_true] at good
      exact at_arrive own' st' h' good.2 succ (by omega)
    | jump tg rel =>
      cases tg with
      | deref _ => simp [succOk] at succ
      | imm w =>
        cases rel with
        | false => simp [succOk] at succ
        | true =>
          obtain ⟨_, hw, hpc, _, hfp⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge hfp
          simp only [succOk] at succ
          cases hz : target o w with
          | none => simp [hz] at succ
          | some z =>
            simp only [hz, Option.any_some] at succ
            simp only [stepOk, hz, Option.all_some, Bool.and_eq_true] at good
            have := flowOk_lt flow succ
            exact at_arrive own' st' h' good.2 succ (goes hb lo hz (by omega) pc hpc)
    | jnz tg c =>
      cases tg with
      | deref _ => simp [succOk] at succ
      | imm w =>
        obtain ⟨xv, hx, z0, z1, hap', hfp⟩ := sem
        obtain ⟨cur', s', own', st', h', rfl, good⟩ := plain edge hfp
        simp only [succOk, Bool.and_eq_true] at succ
        simp only [stepOk, Bool.and_eq_true] at good
        have good := good.2
        cases hc : moveCell (moves ⟨.jnz (.imm w) c, inc⟩) c with
        | none => simp [hc] at good
        | some c' =>
          simp only [hc, Option.any_some, Bool.and_eq_true] at good
          have rd : c'.read W.heap.mem (W.heap.tr (k + 1)) = some xv := by
            rw [← hx]
            simp only [CellRef.read]
            rw [moveCell_ok (r := W.heap.tr k) (fun n hn => ?_) hfp hc]
            simp only [moves, Option.some.injEq] at hn
            subst hn; exact hap'
          by_cases zero : xv = 0
          · obtain ⟨s'', e', h''⟩ := h'.assume (c := c') (zero := true) (by simp [rd, zero])
            have := good.1
            simp only [e', Option.all_some] at this
            exact at_arrive own' st' h'' this succ.1 (by have := z0 zero; omega)
          · obtain ⟨s'', e', h''⟩ := h'.assume (c := c') (zero := false) (by simp [rd, zero])
            obtain ⟨_, hw, hpc⟩ := z1 zero
            simp only [DerefOrImm.eval, Option.some.injEq] at hw
            subst hw
            cases hz : target o w with
            | none => simp [hz] at succ
            | some z =>
              have s2 := succ.2
              have g2 := good.2
              simp only [hz, Option.any_some] at s2
              simp only [hz, Option.all_some, e'] at g2
              have := flowOk_lt flow s2
              exact at_arrive own' st' h'' g2 s2 (goes hb lo hz (by omega) pc hpc)
    | call tg rel =>
      cases tg with
      | deref _ => simp [succOk] at succ
      | imm w =>
        cases rel with
        | false => simp [succOk] at succ
        | true =>
          obtain ⟨_, hw, _, _, hpc, _, _⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          simp only [succOk, Bool.and_eq_true] at succ
          cases hz : target o w with
          | none => simp [hz] at succ
          | some z =>
            have s2 := succ.2
            simp only [hz, Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at s2
            simp only [hz, Option.all_some, Bool.and_eq_true] at edge
            have le : z ≤ ws.length + 2 ^ 32 := by
              rcases s2 with s2 | s2
              · have := flowOk_lt flow s2; omega
              · exact s2.2
            refine at_call v hb fpl ex pc succ.1 (flowOk_lt flow succ.1) (goes hb lo hz le pc hpc)
              (fun n => ?_) own st hs edge.1.1 edge.1.2 (List.all_eq_true.mp edge.2 s ms)
            rcases s2 with s2 | s2
            · rw [n] at s2; contradiction
            · exact s2.1
    | ret =>
      have hr : rets o = true := by simpa [succOk] using succ
      obtain ⟨q, mq, cur', own', h', sub⟩ := returnOk_ok own hs (List.all_eq_true.mp edge s ms)
      exact at_return v ex rfl sem own' (st.mono (Nat.le_refl k) (.of_sub sub))
        (fun _ => retPc o hr pc) mq h'
  · have ex : W.Exec k retInstr := ⟨hk, runtime far, by decide⟩
    have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace k hk)
    have less : ∀ l ∈ labels ([] ++ kept), l ∈ labels (cur ++ kept) := fun l m => by
      simp only [labels, List.map_append, List.mem_append] at m ⊢
      exact .inr (by simpa using m)
    refine at_return v ex rfl sem (cur := []) (own.sub (List.sublist_append_right _ _))
      (st.mono (Nat.le_refl k) (.of_sub less)) (fun h => by rw [sx] at h; contradiction)
      (q := ⟨[], [], [], some 0⟩) (by simp [Plan.claim, sx]) ⟨.nil, by simp, by simp, ?_⟩
    intro d hd
    cases hd; exact ap

/-! ## The entry -/

theorem Each.of_index {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    as.length = bs.length → (∀ i, ∀ h : i < as.length, ∀ h' : i < bs.length, R as[i] bs[i]) → Each R as bs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, r => .cons (r 0 (by simp) (by simp))
      (of_index (by simpa using h) fun i h h' => r (i + 1) (by simpa using h) (by simpa using h'))

/-- The end of array argument `i` at the start. -/
def endOf (W : World) (i : Nat) : Nat :=
  ((W.shape.arrays[i]?.bind fun a => a.stop.read W.heap.mem (W.heap.tr 0)).map (·.val)).getD 0

/-- **The first state**, from the caller's guarantee. -/
theorem at_entry {ws : List Int} (v : W.Valid) {e : Nat} (pc : (W.heap.tr 0).pc = W.heap.base + e)
    (st : t.start e = true) (fr : (W.heap.tr 0).ap = (W.heap.tr 0).fp)
    (ok : arrives π e e (shapeFrame W.shape) = true) : At W ws t π (W.heap.tr 0).fp 0 := by
  let ts : List Right := (List.range W.shape.arrays.length).map fun i => ⟨.arg i, endOf W i⟩
  have own : Owns W 0 (ts ++ []) := by
    rw [List.append_nil]
    refine ⟨fun x m => ?_, ?_⟩
    · obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
      have hi := List.mem_range.mp mi
      have hi' : i < W.lent.length := v.entry.count ▸ hi
      obtain ⟨s, e, _, he, _, le, _⟩ := v.entry.ends i hi hi'
      have ee : endOf W i = e.val := by simp [endOf, List.getElem?_eq_getElem hi, he]
      have p := (v.entry.prior _ (List.getElem_mem hi')).2
      have := v.contract.floor
      exact ⟨hi', ⟨hi, e, he, by simp only [ee]; omega⟩, by simp only [ee]; omega,
        fun _ _ _ ⟨_, lt, _⟩ => by omega⟩
    · have : ts.map Right.label = (List.range W.shape.arrays.length).map Label.arg := by
        simp [ts, List.map_map, Function.comp_def]
      rw [this, List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun h e => h (by injection e)
  refine at_arrive own (by rw [List.append_nil]; exact .root st) ⟨?_, fun x m => ?_, by simp [shapeFrame], ?_⟩ ok st pc
  · refine Each.of_index (by simp [shapeFrame, ts]) fun i h h' => ?_
    have hi : i < W.shape.arrays.length := by simpa [shapeFrame] using h
    have hi' : i < W.lent.length := v.entry.count ▸ hi
    obtain ⟨s, e, hs, he, _, _, j, len⟩ := v.entry.ends i hi hi'
    have ee : endOf W i = e.val := by simp [endOf, List.getElem?_eq_getElem hi, he]
    simp only [CellRef.read, Option.bind_eq_some_iff] at hs he
    obtain ⟨ps, as, ms⟩ := hs
    obtain ⟨pe, ae, me⟩ := he
    intro x m
    simp only [shapeFrame, List.getElem_map, List.mem_cons, List.not_mem_nil, or_false] at m
    simp only [ts, List.getElem_map, List.getElem_range]
    rcases m with rfl | rfl
    · exact ⟨pe, ae, ⟨pe, ⟨hi, .inr ae⟩, .source⟩, e, me, by simp [ee]⟩
    · exact ⟨ps, as, ⟨ps, ⟨hi, .inl as⟩, .source⟩, s, j, ms, by simp only [ee]; omega⟩
  · simp only [shapeFrame, List.mem_map] at m
    obtain ⟨c, mc, rfl⟩ := m
    obtain ⟨y, hy⟩ := v.entry.held c mc
    simp only [CellRef.read, Option.bind_eq_some_iff] at hy
    obtain ⟨p, hp, _⟩ := hy
    exact ⟨p, hp, p, .inl (.argument mc hp), .source⟩
  · intro d hd
    cases hd; exact fr

/-- **The rights hold at every state of the run.** -/
theorem at_all {ws : List Int} (v : W.Valid) {rets : Nat → Bool} {entries : List Nat}
    (flow : flowOk ws t rets entries = true) (ok : flowsOk W.heap.image.length t W.heap.sites π = true)
    (hl : Loaded W.heap.mem W.heap.base ws) (hb : W.heap.base + ws.length < 2 ^ 64)
    (runtime : ∀ j, j < W.heap.n → W.heap.base + ws.length ≤ (W.heap.tr j).pc →
      Loaded W.heap.mem (W.heap.tr j).pc retInstr.words)
    (fpl : ∀ j, j ≤ W.heap.n → (W.heap.tr j).fp < PRIME) (hap : ∀ j, j ≤ W.heap.n → (W.heap.tr j).ap < 2 ^ 64)
    (retPc : ∀ j, j < W.heap.n → ∀ o, rets o = true → (W.heap.tr j).pc = W.heap.base + o →
      (W.heap.tr j).fp ≠ F₀) (init : At W ws t π F₀ 0) : ∀ k, k ≤ W.heap.n → At W ws t π F₀ k
  | 0, _ => init
  | k + 1, h => at_step v flow ok hl hb h (runtime k h) (fpl k (by omega)) (hap k (by omega)) (retPc k h)
      (at_all v flow ok hl hb runtime fpl hap retPc init k (by omega))

/-- **A checked store is fresh.** -/
theorem At.store {ws : List Int} (v : W.Valid) (h : At W ws t π F₀ k) {o : Nat} {ins : Instr}
    (olt : o < ws.length) (pc : (W.heap.tr k).pc = W.heap.base + o) (ex : W.Exec k ins)
    (ok : storeOk t π o ins = true) :
    ∃ cell, ins.throughCell W.heap.mem (W.heap.tr k) = some cell ∧ Fresh W cell k := by
  obtain ⟨x, cur, kept, own, _, pcs⟩ := h
  rcases pcs with ⟨o', pc', _, _, s, ms, hs⟩ | ⟨far, _⟩
  · obtain rfl : o' = o := by omega
    simp only [storeOk, Bool.and_eq_true] at ok
    have ok := ok.2
    split at ok
    · next b off thr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      exact hs.store v own ex thr ok.1 (List.all_eq_true.mp ok.2 s ms)
    · contradiction
  · omega

/-! ## Programs -/

/-- Every store of every `array_append` of a run is `Fresh`: its cell is unread, does not wrap,
and lies past the end of an array the run owns. -/
def StoresFresh (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (W : World) : Prop :=
  ∀ i as brs comp, i < p.stmts.size → instAt p c cert md i = some (.arrayAppend, as, brs) →
    compAt p c cert md envs i = some comp →
    ∀ j (hj : j < comp.code.length), ∀ k, k < W.heap.n →
      (W.heap.tr k).pc = W.heap.base + posOf (pcOfCert cert i) comp.code j →
      ∃ cell, comp.code[j].throughCell W.heap.mem (W.heap.tr k) = some cell ∧ Fresh W cell k

/-- `planOk` proves `StoresFresh` for every live trace from the entry of `f`. -/
theorem stores_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {sites : List AllocSite} {π : Plan} (ok : planOk p c cert md envs sites π = true)
    {m : Memory} {base : Nat} {tr : Nat → Registers} {N : Nat}
    (live : LiveTrace p c cert md envs (innerAt p c cert md envs) m base tr N) {f : SFunc}
    (entry : ∃ e, (f, some e) ∈ p.funcs.zip cert.entries ∧ (tr 0).pc = base + e)
    (fr : (tr 0).ap = (tr 0).fp) {R : Relocation} {makers : List Nat} {allocs : List Allocation}
    {lent : List Segment}
    (hc : AllocatorContract R base c.bytecode.toList sites makers m tr N allocs)
    (he : EntryContract R base c.bytecode.toList.length sites m tr N allocs (shapeOf p f) lent) :
    StoresFresh p c cert md envs
      ⟨⟨R, base, c.bytecode.toList, sites, makers, m, tr, N, allocs⟩, shapeOf p f, lent⟩ := by
  simp only [planOk, verifyWrite, verifyFlow, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ctl, _⟩, _⟩, _⟩, _⟩, _⟩, nb⟩, flows⟩, ents⟩, apps⟩ := ok
  have flow := controlOk_flow ctl
  let W : World := ⟨⟨R, base, c.bytecode.toList, sites, makers, m, tr, N, allocs⟩, shapeOf p f, lent⟩
  have v : W.Valid := by
    refine ⟨live.trace, hc, he, fun k hk w ins hw hd => ?_⟩
    rcases (live.inv k (Nat.le_of_lt hk)).pc with ⟨o, po, st⟩ | ⟨rtk, _⟩
    · obtain ⟨⟨ins', f'⟩, eo⟩ := Table.start_iff.mp st
      have hl' : Loaded m (tr k).pc ins'.words := po ▸ loaded_slice live.code (flowOk_entry flow eo).1
      rw [fetch_decode hl' hw hd]
      exact Append.noBlake_ext nb eo
    · rw [fetch_decode (live.runtime k hk rtk) hw hd]
      exact .inl (by decide)
  obtain ⟨e, mem, epc⟩ := entry
  have first : arrives π e e (shapeFrame W.shape) = true := by
    have := List.all_eq_true.mp ents _ mem
    simpa [entryOk] using this
  have se : (table p c cert md envs).start e = true := by
    simp only [flowOk, Bool.and_eq_true, List.all_eq_true] at flow
    exact flow.2 e (List.mem_filterMap.mpr ⟨some e, (List.of_mem_zip mem).2, rfl⟩)
  have flows : flowsOk W.heap.image.length (table p c cert md envs) W.heap.sites π = true := by
    simpa [W] using flows
  have all := at_all (W := W) v flow flows live.code live.bound live.runtime
    (fun j hj => (live.inv j hj).fp) live.ap live.rets (at_entry v epc se fr first)
  intro i as brs comp hi inst hcomp j hj k hk pc
  have row := List.all_eq_true.mp apps i (List.mem_range.mpr hi)
  simp only [inst, hcomp, List.all_eq_true, List.mem_range] at row
  have row := row j hj
  simp only [List.getElem?_eq_getElem hj, Option.any_some] at row
  have here := row
  simp only [storeOk, Bool.and_eq_true] at here
  have here := here.1.1
  cases eo : (table p c cert md envs).at (posOf (pcOfCert cert i) comp.code j) with
  | none => simp [eo] at here
  | some e' =>
    obtain ⟨ins', f'⟩ := e'
    simp only [eo, Option.any_some, beq_iff_eq] at here
    subst here
    obtain ⟨sl, hv, _⟩ := flowOk_entry flow eo
    have ex : W.Exec k comp.code[j] := ⟨hk, pc ▸ loaded_slice live.code sl, hv⟩
    exact (all k (Nat.le_of_lt hk)).store v (flowOk_lt flow (Table.start_iff.mpr ⟨_, eo⟩)) pc ex row

/-- **Append freshness across calls.** For a program that passes `planOk`, in
every run of the backend theorem that starts in `f`: if the VM's allocator
satisfies `AllocatorContract` and the caller of `f` satisfies `EntryContract` for
the pointer arguments in the signature of `f`, then every store of every
`array_append`, in any function, iteration and recursion depth, is `Fresh`. -/
theorem program_calls_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {sites : List AllocSite} {π : Plan} (ok : planOk p c cert md r.envs sites π = true)
    {f : SFunc} {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ R makers allocs lent, AllocatorContract R base c.bytecode.toList sites makers m tr N allocs →
        EntryContract R base c.bytecode.toList.length sites m tr N allocs (shapeOf p f) lent →
        StoresFresh p c cert md r.envs
          ⟨⟨R, base, c.bytecode.toList, sites, makers, m, tr, N, allocs⟩, shapeOf p f, lent⟩ := by
  have ctl := ok
  simp only [planOk, verifyWrite, verifyFlow, Bool.and_eq_true] at ctl
  obtain ⟨N, tr, h0, hn, live⟩ := live_trace ctl.1.1.1.1.1.1.1.1.1 run
  exact ⟨N, tr, h0, hn, live.trace, fun _ _ _ _ hc he =>
    stores_fresh ok live (h0 ▸ run.entry) (h0 ▸ run.frame) hc he⟩

end HairyCairoChecker.V1.Calls
