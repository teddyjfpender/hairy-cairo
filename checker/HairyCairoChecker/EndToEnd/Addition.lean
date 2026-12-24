import HairyCairoChecker.EndToEnd.AdditionRun
import HairyCairoChecker.EndToEnd.Receipt
import HairyCairoChecker.Source.AddTranslation

/-!
# Unsigned addition, from source bytes to the machine

The first receipt for compiler output that is an instance of the end-to-end claim. It is an instance
for **one program**, not for a class: the receipt accepts one source text and one list of bytecode
words per width (`CompiledAdd.words`), and the proof that a run exists follows these words by hand
(`AdditionRun`). The general part is `EndToEnd/Receipt`. For the exact
source `fn main(x: uN, y: uN) -> (uN, bool) { x.overflowing_add(y) }` and artifacts of Cairo 2.22.0 that
`AddTranslation.verify` accepts, every accepted run at every legal placement shows the sum and the
overflow flag, and at every placement such a run exists.

The claim names the artifact, which is the bytecode **and the table of entry points**. The table is
read from the certificate (`artifact`), so the claim is about the entry points that the certificate
reports. Nothing here compares them with the entry points of the deployed class. Apart from this table, the
Sierra program, the certificate and the report occur in the hypotheses and never in the claim.
-/

namespace HairyCairoChecker.EndToEnd.Addition

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd HairyCairoSpec.Source.Addition
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source

/-- The first function, with the range-check pointer and both operands. The advanced pointer, the
sum and the flag come back. -/
def entry (bits : Nat) : Entry (Input bits) where
  index _ := 0
  args i := [.rangeCheck, .word (Felt.ofNat' i.1.val), .word (Felt.ofNat' i.2.val)]
  width _ := 3
  pointer _ := some (⟨.fp, -5⟩, 3)
  room _ := 6
  finish _
    | [_, sum, carry] => ⟨.returned [sum, carry], 0⟩
    | _ => ⟨.malformed, 0⟩
  used _ cursor
    | q :: _ => q.val - cursor
    | [] => 0

/-- The printed price: at most nine instructions, and exactly one range check. -/
def price (bits : Nat) (_ : Input bits) : Usage Counter
  | .steps => 9
  | .rangeChecks => 1

/-- The sum and the flag. -/
def data (bits : Nat) (i : Input bits) : List Felt :=
  let r := Math.Unsigned.unsignedAdd bits i.1.val i.2.val
  [Felt.ofNat' r.value, if r.overflow then 1 else 0]

/-- The outcome that the source prescribes for each pair. -/
def answer (bits : Nat) (i : Input bits) : Outcome := ⟨.returned (data bits i), 0⟩

/-- Three facts that the receipt checker does not demand. All are decided from the artifacts: the
range-check segment check passed, the program never calls the word after its code, and the signature
puts the pointer where `entry` does. -/
def Extra (p : V1.Sierra) (f : SFunc) (r : Report) : Prop :=
  r.rcSegment = true ∧ r.rcTail = false ∧ rcAbi p f = some (⟨.fp, -5⟩, 3)

instance (p : V1.Sierra) (f : SFunc) (r : Report) : Decidable (Extra p f r) := by
  unfold Extra; infer_instance

/-- The use of the program by one invocation. -/
def use (bits : Nat) (f : SFunc) (i : Input bits) : Use where
  function := f
  args P := [[Felt.ofNat' P], [Felt.ofNat' i.1.val], [Felt.ofNat' i.2.val]]
  result P := [[Felt.ofNat' P + 1], data bits i]
  bounds := bounds (decide (bits = 128))
  fuel := 9

/-- The control-flow check accepts the words of all five widths. -/
theorem flow : ∀ bits ∈ [8, 16, 32, 64, 128], forward (bounds (decide (bits = 128)))
    (CompiledAdd.words (2 ^ bits) (decide (bits = 128))) 9 0 0 = true := by decide +kernel

variable {bits : Nat} {bytes : ByteArray} {version : Upstream}
  {p : V1.Sierra} {c : V1.Casm} {cert : Cert}

-- The layout check of the receipt, read as facts about the bytecode and its annotation.
private theorem shape (v : AddTranslation.Verified version bits bytes p c cert) :
    c.bytecode.toList = CompiledAdd.words (2 ^ bits) (decide (bits = 128)) ∧
      (bounds (decide (bits = 128))).size = c.bytecode.size ∧
      pcOfCert cert p.stmts.size = c.bytecode.size ∧
      ∀ o, o < c.bytecode.size → Automatic.atReturn (annotOf p c cert {} v.r.envs) (1 + o) =
        (bounds (decide (bits = 128))).rets.contains o := by
  have h : CompiledAdd.ValidLayout p c cert v.r v.f (2 ^ bits) (decide (bits = 128)) = true :=
    v.layout
  revert h
  generalize decide (bits = 128) = wide
  intro h
  simp only [CompiledAdd.ValidLayout, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, code⟩, -⟩, ready⟩ := h
  simp only [CompiledAdd.ready, Bool.and_eq_true, beq_iff_eq] at ready
  obtain ⟨⟨⟨len, -⟩, rets⟩, -⟩ := ready
  have size : c.bytecode.size = if wide then 23 else 24 := by
    rw [← Array.length_toList, code]; cases wide <;> rfl
  refine ⟨code, by rw [size]; cases wide <;> rfl, len.trans (by rw [size]; cases wide <;> rfl), ?_⟩
  intro o lt
  rw [size] at lt
  have hit := beq_iff_eq.mp (List.all_eq_true.mp rets (1 + o) (List.mem_range.mpr
    (by cases wide <;> exact (Nat.add_comm 1 o ▸ Nat.succ_lt_succ lt))))
  refine hit.trans ?_
  clear hit rets len size code
  revert o
  cases wide <;> decide

private theorem value {v : Nat} (h : v < 2 ^ bits) (fits : 2 ^ bits < PRIME) :
    (Felt.ofNat' v).val = v :=
  (Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt (Nat.lt_trans h fits))

-- The run in the honest memory, with either carry and either code shape.
private theorem run (i : Input bits) {l : Placement} (legal : bits ∈ [8, 16, 32, 64, 128])
    (fits : l.Legal (CompiledAdd.words (2 ^ bits) (decide (bits = 128))).length 3 6) :
    ∃ n o a b d rc, rc.val < 2 ^ 128 ∧
      (o < (CompiledAdd.words (2 ^ bits) (decide (bits = 128))).length ∧
        (CompiledAdd.words (2 ^ bits) (decide (bits = 128)))[o]? = retInstr.words[0]?) ∧
      RunS (memory (2 ^ bits) (decide (bits = 128)) l (Felt.ofNat' l.cursor)
        (Felt.ofNat' i.1.val) (Felt.ofNat' i.2.val) rc
        ([a, b, d, Felt.ofNat' l.cursor + 1] ++ data bits i))
        ((bounds (decide (bits = 128))).Inside l.base l.fp) n (begin l) (stop l o) := by
  have big : 2 ^ 128 + 2 ^ 128 < PRIME := by decide
  have wide : bits ≤ 128 := by
    revert legal; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have le : 2 ^ bits ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) wide
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := i
  have vx := value hx (by omega)
  have vy := value hy (by omega)
  have sum : (Felt.ofNat' x + Felt.ofNat' y).val = x + y := by
    rw [Felt.val_add_of_lt (by omega), vx, vy]
  obtain ⟨small, join⟩ := Math.Unsigned.add_spec hx hy
  simp only [Math.Unsigned.addMod, decide_eq_true_eq] at small join
  have residue := value small (by omega)
  simp only [data, Math.Unsigned.unsignedAdd, Math.Unsigned.addMod, decide_eq_true_eq]
  by_cases low : x + y < 2 ^ bits
  · have eq : Felt.ofNat' x + Felt.ofNat' y = Felt.ofNat' ((x + y) % 2 ^ bits) :=
      Fin.ext (by rw [residue, Nat.mod_eq_of_lt low, sum])
    rw [ite_eq_right (Nat.not_le_of_lt low)]
    by_cases h : bits = 128
    · rw [decide_eq_true h] at fits ⊢
      exact ⟨7, 16, _, _, _, _, by omega, ⟨Nat.le_of_ble_eq_true rfl, rfl⟩, full fits eq⟩
    · rw [decide_eq_false h] at fits ⊢
      refine ⟨7, 17, _, _, _, _, ?_, ⟨Nat.le_of_ble_eq_true rfl, rfl⟩, narrow fits eq rfl⟩
      rw [Felt.val_add, residue, Felt.val_ofInt_of_nonneg (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt low]
      omega
  · have ge := Nat.le_of_not_gt low
    rw [ite_eq_left ge] at join ⊢
    have wrap : Felt.ofNat' ((x + y) % 2 ^ bits) + Felt.ofInt ((2 ^ bits : Nat) : Int) =
        Felt.ofNat' x + Felt.ofNat' y := by
      apply Fin.ext
      rw [Felt.val_add, residue, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega), sum, ← join]
    by_cases h : bits = 128
    · rw [decide_eq_true h] at fits ⊢
      refine ⟨8, 22, _, _, _, _, by omega, ⟨Nat.le_of_ble_eq_true rfl, rfl⟩, full_carry fits ?_⟩
      rw [← wrap, h]; rfl
    · rw [decide_eq_false h] at fits ⊢
      exact ⟨8, 23, _, _, _, _, by omega, ⟨Nat.le_of_ble_eq_true rfl, rfl⟩, narrow_carry fits wrap⟩

/-- The accepted artifact meets every side condition of `receipt`. -/
theorem fit (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) : Fit p c cert {} v.r (entry bits) i (use bits v.f i) := by
  obtain ⟨code, size, len, rets⟩ := shape v
  obtain ⟨funcs, -, entries, -, -⟩ := v.function
  have offset : (artifact c cert).offset 0 = 0 := by
    simp [artifact, Artifact.offset, Artifact.entry, entries]
  have words : (artifact c cert).words = CompiledAdd.words (2 ^ bits) (decide (bits = 128)) := code
  refine ⟨?_, ?_, fun _ => rfl, fun _ => v.shape, fun _ => rfl, extra.2.2.symm, extra.2.1,
    ⟨size.trans len.symm, Nat.le_of_eq size⟩, fun o lt => rets o (size ▸ lt), ?_,
    ⟨(by decide : 9 < 2 ^ 64), ?_⟩, ?_⟩
  · simp only [entry, offset, use, funcs, entries]
    exact List.mem_singleton.mpr rfl
  · intro P
    exact ⟨_, v.signature, .cons (.cons trivial .nil)
      (.cons (.cons
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (value i.1.isLt v.fits)) i.1.isLt) .nil)
        (.cons (.cons
        (Nat.lt_of_le_of_lt (Nat.le_of_eq (value i.2.isLt v.fits)) i.2.isLt) .nil) .nil))⟩
  · simp only [use, entry]; cases decide (bits = 128) <;> decide
  · simp only [entry, offset, use, code]
    exact flow bits v.legal.1
  · intro l legal
    rw [code] at legal
    obtain ⟨n, o, a, b, d, rc, bound, last, body⟩ := run i v.legal.1 legal
    have start : (entry bits).start (artifact c cert) i l = begin l := by
      simp only [Entry.start, entry, offset]; rfl
    refine ⟨_, _, _, image_accepts (e := entry bits) (b := artifact c cert) (i := i)
      (f := bounds (decide (bits = 128))) (n := n) (o := o) (d := 6)
      (locals := [a, b, d, Felt.ofNat' l.cursor + 1] ++ data bits i) (checked := [rc])
      (words ▸ legal) (Nat.le_of_eq (size.trans Array.length_toList.symm)) ?_ (words ▸ last) ?_, ?_⟩
    · rw [start, words]; exact body
    · rw [start, words]; exact ranged legal bound rfl 0
    · rw [words]; exact returned legal _ _

private theorem shown (bits : Nat) (i : Input bits) {P : Nat} (h : P < 2 ^ 63) (f : SFunc) :
    (entry bits).finish i ((use bits f i).result P).flatten = answer bits i ∧
      (entry bits).used i P ((use bits f i).result P).flatten = 1 := by
  refine ⟨rfl, ?_⟩
  change (Felt.ofNat' P + 1).val - P = 1
  have big : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  have one : (1 : Felt).val = 1 := by decide
  have val : (Felt.ofNat' P).val = P := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Felt.val_add_of_lt (by omega), val, one]
  omega

/-- What the caller sees of Sierra values: the declared results without the builtin pointer. -/
def observe (vs : List Sierra.Value) : Outcome := (entry 8).finish (0, 0) vs.flatten

private theorem observe_output (i : Input bits) :
    observe (AddTranslation.output i) = answer bits i := rfl

/-- The source as an open component that asks nothing. -/
abbrev source (bits : Nat) : Component ByteArray (Input bits) Request Reply Outcome :=
  closed ((model bits).map observe)

/-- Its printed price. Cairo source has none of its own. -/
abbrev printed (bits : Nat) : Meter (source bits) (Usage Counter) :=
  tariff ((model bits).map observe) fun i _ => price bits i

/-- The source allows exactly the mathematical answer. -/
theorem source_iff {i : Input bits} {tr : Trace Request Reply} {o : Outcome} :
    (source bits).accepts bytes i tr o ↔ tr = [] ∧ o = answer bits i := by
  constructor
  · rintro ⟨rfl, _, h, rfl⟩
    rw [Addition.possible_iff.mp h]
    exact ⟨rfl, observe_output i⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, _, Addition.possible_iff.mpr rfl, observe_output i⟩

-- Any representation with the results of the policy has a receipt of its own.
private theorem meets {S : Type} {s : Semantics S (Input bits) (List Sierra.Value)} {a : S}
    (A : Interface (Input bits) Request Reply)
    (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (defined : Defined s a)
    (exact_ : ∀ i vs, s.possible a i vs ↔ vs = AddTranslation.output i) :
    EndToEnd A (within allowance) Outcome.Settled (tariff (s.map observe) fun i _ => price bits i)
      (direct (entry bits)) a (artifact c cert) := by
  have only : ∀ i o, (s.map observe).possible a i o ↔ o = answer bits i := by
    intro i o
    constructor
    · rintro ⟨_, h, rfl⟩
      rw [(exact_ i _).mp h]
      exact observe_output i
    · rintro rfl
      exact ⟨_, (exact_ i _).mpr rfl, observe_output i⟩
  have entries : ∀ i, (artifact c cert).entry ((entry bits).index i) = some 0 := fun _ => by
    simp [artifact, Artifact.entry, entry, v.function.2.2.1]
  have size : c.bytecode.size < 2 ^ 32 := by
    rw [← (shape v).2.1]; cases decide (bits = 128) <;> decide
  refine receipt A (u := use bits v.f) (fun i _ => fit v extra i) v.accepted extra.1 size
    (fun _ => (by decide : 3 + 6 < 2 ^ 62)) ?_ ?_ ?_ ?_ (fun _ => Nat.le_refl 9) ?_
  · refine ⟨defined.inhabited, defined.legal, ?_, defined.safe⟩
    intro i
    obtain ⟨o, h⟩ := defined.total i
    exact ⟨_, o, h, rfl⟩
  · exact fun i _ _ h g => ((only i _).mp h).trans ((only i _).mp g).symm
  · intro i o h
    rw [(only i o).mp h]
    trivial
  · intro i h
    cases (entries i).symm.trans h
  · intro i P _ h
    exact ⟨(only i _).mpr (shown bits i h v.f).1, (shown bits i h v.f).2⟩

/-- **From source bytes to the plain machine**, against any interface, because the program asks
nothing. The hypotheses are the receipt and three decidable facts about its artifacts. The platform
`direct` assumes the range-check rule, and `Casm.Step` as the machine. -/
theorem endToEnd (A : Interface (Input bits) Request Reply)
    (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r) :
    EndToEnd A (within allowance) Outcome.Settled (printed bits) (direct (entry bits)) bytes
      (artifact c cert) :=
  meets A v extra v.evidence.defined fun _ _ => Addition.possible_iff

/-- The same in plain words, at every legal placement: a run is accepted, and every accepted run
shows the sum and the flag, uses one range check and at most nine instructions. -/
theorem runs (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6) :
    let m := direct (entry bits)
    let b := artifact c cert
    (∃ mem n t, Accepts m b i l mem n t) ∧ ∀ mem n t, Accepts m b i l mem n t → n ≤ 9 ∧
      (stackRef 3).eval mem t = some ((Felt.ofNat' l.cursor + 1) :: data bits i) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨mem, n, t, acc, -⟩ := (fit v extra i).honest l legal
    exact ⟨mem, n, t, acc⟩
  · intro mem n t acc
    exact EndToEnd.shown (fit v extra i) v.accepted extra.1 (by
      rw [← (shape v).2.1]; cases decide (bits = 128) <;> decide) legal acc

/-! ## Over field elements -/

/-- The instructions of both code shapes. No operand is more than five cells below its register. -/
def plan (wide : Bool) : Air.Layout :=
  ⟨if wide then [0, 1, 3, 5, 6, 8, 9, 11, 13, 14, 16, 17, 19, 20, 22]
    else [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23], 5, []⟩

/-- The code check accepts the words of all five widths, and no instruction is an extended one. -/
theorem planned : ∀ bits ∈ [8, 16, 32, 64, 128],
    (plan (decide (bits = 128))).check (CompiledAdd.words (2 ^ bits) (decide (bits = 128))) = true ∧
    (plan (decide (bits = 128))).plain (CompiledAdd.words (2 ^ bits) (decide (bits = 128))) = true := by
  decide +kernel

/-- **From source bytes to the model of the AIR.** `endToEnd` is about runs of `Casm.Step`. This claim is
about every run that `Air.Step` allows, over field elements, so it does not assume that `Casm.Step` has
all of them. It still assumes the range-check rule, and that the deployed AIR allows no more than
`Air.Step`. -/
theorem fieldCorrect (A : Interface (Input bits) Request Reply)
    (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r) :
    FieldCorrect A (within allowance) Outcome.Settled (printed bits) (direct (entry bits)) bytes
      (artifact c cert) := by
  obtain ⟨code, size, -, -⟩ := shape v
  have len : c.bytecode.toList.length = c.bytecode.size := Array.length_toList
  have offset : (artifact c cert).offset 0 = 0 := by
    simp [artifact, Artifact.offset, Artifact.entry, v.function.2.2.1]
  refine EndToEnd.field (u := use bits v.f) (k := plan (decide (bits = 128)))
    (endToEnd A v extra).correct (fun i _ => fit v extra i) (code ▸ (planned bits v.legal.1).1) rfl
    (code ▸ (planned bits v.legal.1).2) ?_ ?_ ?_ ?_
  · intro i _
    simp only [entry, offset]
    cases decide (bits = 128) <;> decide
  · intro i
    change _ ≤ _ + 3 + 2 ∧ _ ≤ _ + 3 + 2
    rw [len, ← size]
    simp only [use]
    cases decide (bits = 128) <;> decide
  · intro i x hx
    simp only [use] at hx
    revert x
    cases decide (bits = 128) <;> decide
  · intro i x q h
    cases h
    decide

/-- The same in plain words, at every legal placement: `Air.Step` allows a run, and every run that it
allows shows the sum and the flag, within nine steps. -/
theorem fieldRuns (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6) :
    let m := direct (entry bits)
    let b := artifact c cert
    (∃ mem n t, FieldAccepts m b i l mem n t) ∧ ∀ mem n t, FieldAccepts m b i l mem n t → n ≤ 9 ∧
      (stackRef 3).eval mem.lower t.regs =
        some ((Felt.ofNat' l.cursor + 1) :: data bits i) := by
  obtain ⟨code, size, -, -⟩ := shape v
  have f := fit v extra i
  have len : c.bytecode.toList.length = c.bytecode.size := Array.length_toList
  have offset : (artifact c cert).offset 0 = 0 := by
    simp [artifact, Artifact.offset, Artifact.entry, v.function.2.2.1]
  have words : (artifact c cert).words = CompiledAdd.words (2 ^ bits) (decide (bits = 128)) := code
  have above := legal.above
  obtain ⟨⟨mem, n, t, acc⟩, every⟩ := runs v extra i legal
  refine ⟨⟨_, _, _, (acc.field legal (f := (use bits v.f i).bounds) (len ▸ f.size.2) f.room ?_ f.flow.2
    ?_ ?_).1⟩, fun mem n t acc => every _ _ _ (acc.casm_forward (c := plan (decide (bits = 128)))
      legal (words ▸ (planned bits v.legal.1).1) (words ▸ (planned bits v.legal.1).2) ?_ ?_ (.nil rfl)
      (f := (use bits v.f i).bounds)
      (len ▸ f.size.2) f.room f.flow.1 f.flow.2)⟩
  · refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_left 5 _) above)
    simp only [use]
    cases decide (bits = 128) <;> decide
  · intro x hx
    simp only [use] at hx
    revert x
    cases decide (bits = 128) <;> decide
  · intro x q h
    cases h
    decide
  · change _ ≤ c.bytecode.toList.length + 3 + 2
    rw [len, ← size]
    cases decide (bits = 128) <;> decide
  · simp only [entry, offset]
    cases decide (bits = 128) <;> decide

/-- **Inside the run of any caller**, for example the entry code of the 2.22.0 runner. Take any
trace that enters the function in a legal frame and ends outside the code. The call returned to its
caller, and if the range rule holds up to that return, the caller finds the sum and the flag. -/
theorem part (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) {l : Placement} (legal : l.Legal c.bytecode.toList.length 3 6)
    {mem : Memory} (total : ∀ a, (mem a).isSome)
    (cells : ∀ x ∈ (direct (entry bits)).cells (artifact c cert) i l, mem x.1 = some x.2)
    {n : Nat} {u : Registers} (trace : Run mem n ((entry bits).start (artifact c cert) i l) u)
    (out : ¬ InRange l.base c.bytecode.toList.length u.pc) :
    ∃ k t, k ≤ n ∧ t.pc = l.halt ∧ t.fp = l.saved ∧
      RunS mem (fun x => x.pc ≠ l.halt) k ((entry bits).start (artifact c cert) i l) t ∧
      Run mem (n - k) t u ∧
      (RangeRule mem (some (⟨.fp, -5⟩, 3)) ((entry bits).start (artifact c cert) i l) t → k ≤ 9 ∧
        (stackRef 3).eval mem t = some ((Felt.ofNat' l.cursor + 1) :: data bits i)) :=
  EndToEnd.part (fit v extra i) v.accepted extra.1 (by
    rw [← (shape v).2.1]; cases decide (bits = 128) <;> decide) legal total cells trace out

/-! ## The same claim by vertical composition -/

/-- The receipt for Sierra, and the existing theorem for Sierra in front of it. -/
theorem through_sierra (A : Interface (Input bits) Request Reply)
    (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (H : Sierra.RunContext) :
    let below := tariff (Q := Request) (R := Reply)
      (((AddTranslation.policy p cert bits).sierra p {} H).map observe) fun i _ => price bits i
    Pass A (within allowance) (printed bits) below bytes v.f ∧
      EndToEnd A (within allowance) Outcome.Settled below (direct (entry bits)) v.f
        (artifact c cert) ∧
      EndToEnd A (within allowance) Outcome.Settled (printed bits) (direct (entry bits)) bytes
        (artifact c cert) := by
  intro below
  have up := v.sierra H
  have pass : Pass A (within allowance) (printed bits) below bytes v.f :=
    closed_pass A (up.map _) (within_refl _) _
  have low : EndToEnd A (within allowance) Outcome.Settled below (direct (entry bits)) v.f
      (artifact c cert) :=
    meets A v extra up.target fun i vs => (up.possible_iff i vs).trans Addition.possible_iff
  exact ⟨pass, low, low.compose (fun _ _ _ _ => within_trans) pass⟩

/-- And for the placed blocks of the native route. -/
theorem through_lir (A : Interface (Input bits) Request Reply) {l s w : Lean.Json} {lh sh : String}
    {tr : LirSierra.Translation}
    (v : AddTranslation.Verified version bits bytes tr.target c cert)
    (replay : LirSierra.check l s w lh sh = .ok tr) (extra : Extra tr.target v.f v.r)
    (H : Sierra.RunContext) :
    let below := tariff (Q := Request) (R := Reply)
      (((AddTranslation.policy tr.target cert bits).lowered tr {} H).map observe)
      fun i _ => price bits i
    Pass A (within allowance) (printed bits) below bytes v.f ∧
      EndToEnd A (within allowance) Outcome.Settled below (direct (entry bits)) v.f
        (artifact c cert) := by
  intro below
  have up := v.lir replay H
  exact ⟨closed_pass A (up.map _) (within_refl _) _,
    meets A v extra up.target fun i vs => (up.possible_iff i vs).trans Addition.possible_iff⟩

end HairyCairoChecker.EndToEnd.Addition
