import Contents
import HairyCairoSpec.Source.Contract
/-! # A toy write-once machine, with the project's own `Source.Preserves`.
Memory is one total function on field elements, fixed before the run by a prover. An allocation hint is
a cell without any constraint. Stack and heap share the memory, so a prover may let them overlap. -/
namespace Obs.Toy
open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Source
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev Mem := Felt → Felt
/-- The same memory in the project's form. Field-indexed by construction. -/
def heap (m : Mem) : Heap := fun a => some (m (Felt.ofNat' a))

inductive Op where
  | const (k : Felt)          -- push `k`
  | add (i : Nat) (k : Felt)  -- push `stack[i] + k`
  | hint                      -- push a cell that nothing constrains: an allocation
  | store (p v : Nat)         -- assert `[stack[p]] = stack[v]`
  | jnz (i pc : Nat)          -- jump if `stack[i] ≠ 0`
  | nop
  | ret

structure St where
  pc : Nat
  ap : Nat

/-- `i` cells below the top of the stack. -/
def at_ (m : Mem) (s : St) (i : Nat) : Felt := m (Felt.ofNat' (s.ap - 1 - i))

/-- The run of `n` steps in memory `m`, if every assertion holds and it is then at `ret`. -/
def go (m : Mem) (code : List Op) : Nat → St → Option St
  | 0, s => match code[s.pc]? with | some .ret => some s | _ => none
  | n + 1, s => match code[s.pc]? with
    | some (.const k) => if m (Felt.ofNat' s.ap) = k then go m code n ⟨s.pc + 1, s.ap + 1⟩ else none
    | some (.add i k) => if m (Felt.ofNat' s.ap) = at_ m s i + k then go m code n ⟨s.pc + 1, s.ap + 1⟩ else none
    | some .hint => go m code n ⟨s.pc + 1, s.ap + 1⟩
    | some (.store p v) => if m (at_ m s p) = at_ m s v then go m code n ⟨s.pc + 1, s.ap⟩ else none
    | some (.jnz i pc) => if at_ m s i = 0 then go m code n ⟨s.pc + 1, s.ap⟩ else go m code n ⟨pc, s.ap⟩
    | some .nop => go m code n ⟨s.pc + 1, s.ap⟩
    | _ => none

structure Input where
  x : Felt
  gas : Felt

/-- The gas left, then `PanicResult`: a felt, or the panic data. -/
abbrev Res : Ty := .pair .felt (.sum .felt (.arr .felt))

/-- An accepted run at frame `fp`, and its four returned cells. Placement and memory are the prover's. -/
def Accepts (m : Mem) (code : List Op) (i : Input) (fp : Nat) (cells : Value) : Prop :=
  m (Felt.ofNat' fp) = i.x ∧ m (Felt.ofNat' (fp + 1)) = i.gas ∧
    ∃ n s, go m code n ⟨0, fp + 2⟩ = some s ∧ cells = [at_ m s 3, at_ m s 2, at_ m s 1, at_ m s 0]

/-- What a verifier sees: content, or `none` for malformed. -/
def look (m : Mem) (cells : Value) : Option Res.den := read (2 ^ 64) (heap m) Res cells

/-- HONEST ONLY. A placement and a memory for each input. -/
abbrev Prover := Input → Nat × Mem

/-- The machine as one of the project's `Semantics`, observed by content. -/
def machine (w : Prover) : Semantics (List Op) Input (Option Res.den) where
  admissible _ := True
  possible b i o := ∃ fp m cells, Accepts m b i fp cells ∧ o = look m cells
  honest b i
    | some o => ∃ cells, Accepts (w i).2 b i (w i).1 cells ∧ o = look (w i).2 cells
    | none => ¬ ∃ cells, Accepts (w i).2 b i (w i).1 cells
  honest_possible h := let ⟨c, a, e⟩ := h; ⟨_, _, c, a, e⟩

/-- `fn f(x) { if x == 0 { panic([word]) } x }`, with exact gas. No memory and no address. -/
def source (word : Felt) (i : Input) : Res.den :=
  if i.x = 0 then (i.gas - 20, .inr [word]) else (i.gas - 10, .inl i.x)

def pure : Semantics Felt Input (Option Res.den) where
  admissible _ := True
  possible a i o := o = some (source a i)
  honest a i | some o => o = some (source a i) | none => False
  honest_possible h := h

/-- The compiled program. `store = false` drops the store of the panic word. -/
def code (store : Bool) (word : Felt) : List Op :=
  [ .jnz 1 9,
    .hint, .const word, (if store then .store 1 0 else .nop), .add 2 (-20), .const 1, .add 3 0, .add 0 1, .ret,
    .add 0 (-10), .const 0, .const 0, .add 4 0, .ret ]

/-- Another compiler's program: it allocates twice and uses the second address. -/
def code₂ (word : Felt) : List Op :=
  [ .jnz 1 10,
    .hint, .hint, .const word, .store 1 0, .add 3 (-20), .const 1, .add 3 0, .add 0 1, .ret,
    .add 0 (-10), .const 0, .const 0, .add 4 0, .ret ]

private theorem get_heap (m : Mem) (p : Felt) : (heap m).read p 1 = some [m p] := by
  have : Felt.ofNat' p.val = p := by apply Fin.ext; rw [Felt.val_ofNat', Nat.mod_eq_of_lt p.isLt]
  simp [Heap.read, heap, List.range_succ, this]

theorem look_ok (m : Mem) (g x : Felt) : look m [g, 0, 0, x] = some (g, .inl x) := by
  simp [look, read, Ty.size]

theorem look_err (m : Mem) (g p : Felt) : look m [g, 1, p, p + 1] = some (g, .inr [m p]) := by
  have a : read (2 ^ 64) (heap m) (.arr .felt) [p, p + 1] = some [m p] :=
    read_append (cap := 2 ^ 64) (t := .felt) (read_new p) (get_heap m p) rfl (by decide) (by decide)
  have ne : (1 : Felt) ≠ 0 := by decide
  unfold look
  unfold read
  simp only [Ty.size, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  unfold read
  simp only [Ty.size, ne, ite_false, ite_true]
  simp only [show max 1 2 - 2 = 0 from rfl, List.take_zero, List.replicate_zero, List.drop_zero, ite_true, a]
  rfl

/-! One step backwards, for each instruction. -/
section
variable {m : Mem} {c : List Op} {n pc ap : Nat} {s : St}

theorem go_const {k : Felt} (h : c[pc]? = some (.const k)) (r : go m c n ⟨pc, ap⟩ = some s) :
    m (Felt.ofNat' ap) = k ∧ ∃ n, go m c n ⟨pc + 1, ap + 1⟩ = some s := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; split at r <;> first | exact ⟨‹_›, n, r⟩ | cases r
theorem go_add {i : Nat} {k : Felt} (h : c[pc]? = some (.add i k)) (r : go m c n ⟨pc, ap⟩ = some s) :
    m (Felt.ofNat' ap) = m (Felt.ofNat' (ap - 1 - i)) + k ∧ ∃ n, go m c n ⟨pc + 1, ap + 1⟩ = some s := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; split at r <;> first | exact ⟨‹_›, n, r⟩ | cases r
theorem go_hint (h : c[pc]? = some .hint) (r : go m c n ⟨pc, ap⟩ = some s) :
    ∃ n, go m c n ⟨pc + 1, ap + 1⟩ = some s := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; exact ⟨n, r⟩
theorem go_nop (h : c[pc]? = some .nop) (r : go m c n ⟨pc, ap⟩ = some s) :
    ∃ n, go m c n ⟨pc + 1, ap⟩ = some s := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; exact ⟨n, r⟩
theorem go_store {p v : Nat} (h : c[pc]? = some (.store p v)) (r : go m c n ⟨pc, ap⟩ = some s) :
    m (m (Felt.ofNat' (ap - 1 - p))) = m (Felt.ofNat' (ap - 1 - v)) ∧ ∃ n, go m c n ⟨pc + 1, ap⟩ = some s := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; split at r <;> first | exact ⟨‹_›, n, r⟩ | cases r
theorem go_jnz {i t : Nat} (h : c[pc]? = some (.jnz i t)) (r : go m c n ⟨pc, ap⟩ = some s) :
    (m (Felt.ofNat' (ap - 1 - i)) = 0 ∧ ∃ n, go m c n ⟨pc + 1, ap⟩ = some s) ∨
    (m (Felt.ofNat' (ap - 1 - i)) ≠ 0 ∧ ∃ n, go m c n ⟨t, ap⟩ = some s) := by
  cases n with
  | zero => simp [go, h] at r
  | succ n => simp only [go, h] at r; split at r <;> first | exact .inl ⟨‹_›, n, r⟩ | exact .inr ⟨‹_›, n, r⟩
theorem go_ret (h : c[pc]? = some .ret) (r : go m c n ⟨pc, ap⟩ = some s) : s = ⟨pc, ap⟩ := by
  cases n with
  | zero => simp [go, h] at r; exact r.symm
  | succ n => simp [go, h] at r
end

/-- **The raw contract, with a free address.** It holds with and without the store, and for every word.
Only the clause on `m p` knows about the store. Nothing here says that `p` is fresh. -/
theorem raw {store : Bool} {word : Felt} {m : Mem} {i : Input} {fp : Nat} {cells : Value}
    (h : Accepts m (code store word) i fp cells) :
    if i.x = 0 then ∃ p, cells = [i.gas - 20, 1, p, p + 1] ∧ (store = true → m p = word)
    else cells = [i.gas - 10, 0, 0, i.x] := by
  obtain ⟨hx, hg, n, s, r, rfl⟩ := h
  rcases go_jnz rfl r with ⟨z, n, r⟩ | ⟨z, n, r⟩ <;> simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_zero, hx] at z
  · obtain ⟨n, r⟩ := go_hint rfl r
    obtain ⟨w, n, r⟩ := go_const rfl r
    have : ∃ n, go m (code store word) n ⟨4, fp + 2 + 1 + 1⟩ = some s ∧
        (store = true → m (m (Felt.ofNat' (fp + 2))) = word) := by
      cases store with
      | true => obtain ⟨e, n, r⟩ := go_store rfl r; exact ⟨n, r, fun _ => e.trans w⟩
      | false => obtain ⟨n, r⟩ := go_nop rfl r; exact ⟨n, r, nofun⟩
    obtain ⟨n, r, st⟩ := this
    obtain ⟨g, n, r⟩ := go_add rfl r
    obtain ⟨one, n, r⟩ := go_const rfl r
    obtain ⟨a, n, r⟩ := go_add rfl r
    obtain ⟨b, n, r⟩ := go_add rfl r
    cases go_ret rfl r
    simp only [z, ite_true]
    refine ⟨m (Felt.ofNat' (fp + 2)), ?_, st⟩
    simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_zero, Nat.sub_zero, at_] at *
    simp only [a, b, one, g, hg, Fin.add_zero, List.cons.injEq, and_true, true_and]
    exact (Fin.sub_eq_add_neg ..).symm
  · obtain ⟨g, n, r⟩ := go_add rfl r
    obtain ⟨o, n, r⟩ := go_const rfl r
    obtain ⟨q, n, r⟩ := go_const rfl r
    obtain ⟨a, n, r⟩ := go_add rfl r
    cases go_ret rfl r
    simp only [z, ite_false]
    simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_zero, Nat.sub_zero, at_] at *
    simp only [a, o, q, g, hg, hx, Fin.add_zero, List.cons.injEq, and_true, true_and]
    exact (Fin.sub_eq_add_neg ..).symm

theorem raw₂ {word : Felt} {m : Mem} {i : Input} {fp : Nat} {cells : Value}
    (h : Accepts m (code₂ word) i fp cells) :
    if i.x = 0 then ∃ p, cells = [i.gas - 20, 1, p, p + 1] ∧ m p = word
    else cells = [i.gas - 10, 0, 0, i.x] := by
  obtain ⟨hx, hg, n, s, r, rfl⟩ := h
  rcases go_jnz rfl r with ⟨z, n, r⟩ | ⟨z, n, r⟩ <;> simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.add_zero, hx] at z
  · obtain ⟨n, r⟩ := go_hint rfl r
    obtain ⟨n, r⟩ := go_hint rfl r
    obtain ⟨w, n, r⟩ := go_const rfl r
    obtain ⟨e, n, r⟩ := go_store rfl r
    obtain ⟨g, n, r⟩ := go_add rfl r
    obtain ⟨one, n, r⟩ := go_const rfl r
    obtain ⟨a, n, r⟩ := go_add rfl r
    obtain ⟨b, n, r⟩ := go_add rfl r
    cases go_ret rfl r
    simp only [z, ite_true]
    refine ⟨m (Felt.ofNat' (fp + 2 + 1)), ?_, e.trans w⟩
    simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_zero, Nat.sub_zero, at_] at *
    simp only [a, b, one, g, hg, Fin.add_zero, List.cons.injEq, and_true, true_and]
    exact (Fin.sub_eq_add_neg ..).symm
  · obtain ⟨g, n, r⟩ := go_add rfl r
    obtain ⟨o, n, r⟩ := go_const rfl r
    obtain ⟨q, n, r⟩ := go_const rfl r
    obtain ⟨a, n, r⟩ := go_add rfl r
    cases go_ret rfl r
    simp only [z, ite_false]
    simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSubDiff, Nat.add_zero, Nat.sub_zero, at_] at *
    simp only [a, o, q, g, hg, hx, Fin.add_zero, List.cons.injEq, and_true, true_and]
    exact (Fin.sub_eq_add_neg ..).symm

/-- Raw contract and contents give the observation. -/
theorem seen {word : Felt} {m : Mem} {i : Input} {cells : Value}
    (h : if i.x = 0 then ∃ p, cells = [i.gas - 20, 1, p, p + 1] ∧ m p = word
      else cells = [i.gas - 10, 0, 0, i.x]) : look m cells = some (source word i) := by
  unfold source
  split at h
  · next z => obtain ⟨p, rfl, w⟩ := h; rw [look_err, w, ite_eq_left z]
  · next z => subst h; rw [look_ok, ite_eq_right z]

/-- **Soundness against every prover**: any memory, any placement, any address, overlapping or not. -/
theorem sound {word : Felt} {m : Mem} {i : Input} {fp : Nat} {cells : Value}
    (h : Accepts m (code true word) i fp cells) : look m cells = some (source word i) := by
  refine seen ?_
  have := raw h
  split at this
  · next z => rw [ite_eq_left z]; exact this.imp fun _ x => ⟨x.1, x.2 rfl⟩
  · next z => rw [ite_eq_right z]; exact this

/-! ## The honest prover. Freshness is used here and nowhere else. -/

/-- A memory from a list of cells. -/
def fill (l : List (Nat × Felt)) : Mem := fun a => ((l.find? fun c => c.1 == a.val).map Prod.snd).getD 0

/-- Stack from 10, heap at 1000. `extra` is the number of allocations that nothing uses. -/
def honest (extra : Nat) (word : Felt) : Prover := fun i => (10, fill (
  [(10, i.x), (11, i.gas)] ++
  if i.x = 0 then (List.range extra).map (fun k => (12 + k, 0)) ++
    [(12 + extra, 1000), (13 + extra, word), (14 + extra, i.gas - 20), (15 + extra, 1), (16 + extra, 1000),
     (17 + extra, 1001), (1000, word)]
  else [(12, i.gas - 10), (13, 0), (14, 0), (15, i.x)]))


theorem fill_at (l : List (Nat × Felt)) {k : Nat} (h : k < 2 ^ 64) :
    fill l (Felt.ofNat' k) = ((l.find? fun c => c.1 == k).map Prod.snd).getD 0 := by
  unfold fill
  rw [show (Felt.ofNat' k).val = k by rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

theorem honest_run (store : Bool) (word : Felt) (i : Input) :
    ∃ cells, Accepts (honest 0 word i).2 (code store word) i (honest 0 word i).1 cells := by
  have p : (1000 : Felt) = Felt.ofNat' 1000 := rfl
  have q : (1001 : Felt) = Felt.ofNat' 1000 + 1 := rfl
  by_cases z : i.x = 0
  · refine ⟨_, ?_, ?_, 8, ⟨8, 18⟩, ?_, rfl⟩ <;>
      cases store <;> simp [honest, go, code, at_, z, fill_at, p, q, Fin.sub_eq_add_neg]
  · refine ⟨_, ?_, ?_, 5, ⟨13, 16⟩, ?_, rfl⟩ <;> simp [honest, go, code, at_, z, fill_at, Fin.sub_eq_add_neg]

theorem honest_run₂ (word : Felt) (i : Input) :
    ∃ cells, Accepts (honest 1 word i).2 (code₂ word) i (honest 1 word i).1 cells := by
  have p : (1000 : Felt) = Felt.ofNat' 1000 := rfl
  have q : (1001 : Felt) = Felt.ofNat' 1000 + 1 := rfl
  by_cases z : i.x = 0
  · refine ⟨_, ?_, ?_, 9, ⟨9, 19⟩, ?_, rfl⟩ <;>
      simp [honest, go, code₂, at_, z, fill_at, p, q, Fin.sub_eq_add_neg]
  · refine ⟨_, ?_, ?_, 5, ⟨14, 16⟩, ?_, rfl⟩ <;> simp [honest, go, code₂, at_, z, fill_at, Fin.sub_eq_add_neg]

/-! ## The claims -/

theorem pure_defined (word : Felt) : Defined pure word :=
  ⟨⟨⟨0, 0⟩⟩, trivial, fun _ => ⟨_, rfl⟩, fun _ h => h⟩

/-- From soundness and one honest run to the project's `Preserves`. -/
theorem preserves {word : Felt} {b : List Op} {w : Prover}
    (sound : ∀ {m i fp cells}, Accepts m b i fp cells → look m cells = some (source word i))
    (run : ∀ i, ∃ cells, Accepts (w i).2 b i (w i).1 cells) : Preserves pure (machine w) word b where
  source := pure_defined word
  legal := trivial
  safe i h := h (run i)
  reflect i o := fun ⟨_, _, _, a, e⟩ => e.trans (sound a)
  realize i o e := let ⟨c, a⟩ := run i; ⟨c, a, e.trans (sound a).symm⟩

/-- **The panic program is correct, exactly**: value, panic word and gas, for all provers. -/
theorem correct (word : Felt) : Preserves pure (machine (honest 0 word)) word (code true word) :=
  preserves sound (honest_run true word)

/-- So is the one that allocates twice. -/
theorem correct₂ (word : Felt) : Preserves pure (machine (honest 1 word)) word (code₂ word) :=
  preserves (fun a => seen (raw₂ a)) (honest_run₂ word)

/-- **Two compilers, two allocation strategies, one claim.** By the project's `parallel`, unchanged.
No map between addresses occurs. -/
theorem interchangeable (word : Felt) :
    Preserves (machine (honest 0 word)) (machine (honest 1 word)) (code true word) (code₂ word) :=
  (correct word).parallel (correct₂ word)

/-- **REFUSED: the wrong panic word.** No honest prover rescues it. -/
theorem wrong_word_refused {word word' : Felt} (ne : word' ≠ word) (w : Prover) :
    ¬ Preserves pure (machine w) word (code true word') := by
  intro h
  obtain ⟨c, a⟩ := honest_run true word' ⟨0, 0⟩
  have x := h.reflect ⟨0, 0⟩ _ ⟨_, _, c, a, rfl⟩
  have y := (sound a).symm.trans x
  simp only [source, ite_true, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at y
  exact ne (List.cons.inj y.2).1

/-- **REFUSED: the missing store**, for every word. An honest run shows the right word. A prover may put
any other word there, so `reflect` fails. -/
theorem missing_store_refused (word : Felt) (w : Prover) : ¬ Preserves pure (machine w) word (code false word) := by
  intro h
  -- the memory of the honest run for another word, with the constant of this program
  let l : List (Nat × Felt) := [(10, 0), (11, 0), (12, 1000), (13, word), (14, 0 - 20), (15, 1), (16, 1000),
    (17, 1001), (1000, word + 1)]
  have p : (1000 : Felt) = Felt.ofNat' 1000 := rfl
  have q : (1001 : Felt) = Felt.ofNat' 1000 + 1 := rfl
  have a : Accepts (fill l) (code false word) ⟨0, 0⟩ 10 [0 - 20, 1, 1000, 1000 + 1] := by
    refine ⟨?_, ?_, 8, ⟨8, 18⟩, ?_, ?_⟩ <;> simp [l, go, code, at_, fill_at, p, q, Fin.sub_eq_add_neg]
  have x := h.reflect ⟨0, 0⟩ _ ⟨_, _, _, a, rfl⟩
  rw [look_err] at x
  have : fill l 1000 = word + 1 := by rw [p]; simp [l, fill_at]
  rw [this] at x
  have x : some _ = some (source word ⟨0, 0⟩) := x
  simp only [source, ite_true, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at x
  have x := congrArg Fin.val (List.cons.inj x.2).1
  have := word.isLt
  rw [Felt.val_add, show ((1 : Felt).val) = 1 from rfl] at x
  simp only [PRIME_eq] at *; omega

/-- **ACCEPTED by the raw contract**: both wrong programs have the family of the right one. -/
theorem family_blind (store : Bool) {word : Felt} {m : Mem} {i : Input} {fp : Nat} {cells : Value} (z : i.x = 0)
    (h : Accepts m (code store word) i fp cells) : ∃ p, cells = [i.gas - 20, 1, p, p + 1] := by
  have := raw h
  rw [ite_eq_left z] at this
  exact this.imp fun _ x => x.1

/-- **A dishonest run, accepted and right.** The array lies on the stack, on the cell of the constant. -/
theorem overlap (word : Felt) : ∃ m, Accepts m (code true word) ⟨0, 0⟩ 10 [0 - 20, 1, 13, 13 + 1] ∧
    look m [0 - 20, 1, 13, 13 + 1] = some (0 - 20, .inr [word]) := by
  let l : List (Nat × Felt) := [(10, 0), (11, 0), (12, 13), (13, word), (14, 0 - 20), (15, 1), (16, 13), (17, 14)]
  have p : (13 : Felt) = Felt.ofNat' 13 := rfl
  have q : (14 : Felt) = Felt.ofNat' 13 + 1 := rfl
  have a : Accepts (fill l) (code true word) ⟨0, 0⟩ 10 [0 - 20, 1, 13, 13 + 1] := by
    refine ⟨?_, ?_, 8, ⟨8, 18⟩, ?_, ?_⟩ <;> simp [l, go, code, at_, fill_at, p, q, Fin.sub_eq_add_neg]
  exact ⟨_, a, sound a⟩

/-- **A clash has no run.** The hint names the cell of `x`, which holds 0. This is what freshness is for:
progress of the honest prover, not the value returned. -/
theorem clash {word : Felt} (ne : word ≠ 0) {m : Mem} {cells : Value} (hint : m (Felt.ofNat' 12) = Felt.ofNat' 10) :
    ¬ Accepts m (code true word) ⟨0, 0⟩ 10 cells := by
  rintro ⟨x, g, n, s, r, -⟩
  simp only at x
  rcases go_jnz rfl r with ⟨-, n, r⟩ | ⟨z, -⟩
  · obtain ⟨n, r⟩ := go_hint rfl r
    obtain ⟨w, n, r⟩ := go_const rfl r
    obtain ⟨e, -⟩ := go_store rfl r
    simp only [Nat.reduceAdd, Nat.reduceSub] at e w
    rw [hint, x, w] at e
    exact ne e.symm
  · simp only [Nat.reduceAdd, Nat.reduceSub] at z; exact z x

/-- `UpToPanicData` as a function of the observation. It cannot tell the two words apart. -/
def blur : Option Res.den → Option (Felt × Option Felt)
  | some (g, .inl x) => some (g, some x)
  | some (g, .inr _) => some (g, none)
  | none => none
theorem blurred_accepts_wrong (word word' : Felt) :
    Preserves (pure.map blur) ((machine (honest 0 word')).map blur) word (code true word') := by
  have same : ∀ i, blur (some (source word i)) = blur (some (source word' i)) := by
    intro i; unfold source; split <;> rfl
  have c := correct word'
  refine ⟨⟨⟨⟨0, 0⟩⟩, trivial, fun i => ⟨_, _, rfl, rfl⟩, fun _ h => h⟩, trivial, c.safe, ?_, ?_⟩
  · rintro i o ⟨y, run, rfl⟩
    exact ⟨_, rfl, by rw [c.reflect i y run]; exact same i⟩
  · rintro i o ⟨y, e, rfl⟩
    exact ⟨_, c.realize i _ rfl, by rw [show y = _ from e]; exact (same i).symm⟩

#eval look (honest 0 77 ⟨0, 100⟩).2 [80, 1, 1000, 1001]
#print axioms correct
#print axioms interchangeable
#print axioms wrong_word_refused
#print axioms missing_store_refused
#print axioms overlap
#print axioms clash
#print axioms blurred_accepts_wrong
end Obs.Toy
