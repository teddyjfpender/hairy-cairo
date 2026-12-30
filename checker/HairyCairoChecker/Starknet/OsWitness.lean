import HairyCairoChecker.Starknet.OsControls

/-! # A chain of finished calls as evidence

`Certified.sound_in_chain` has many premises about one memory: the conditions O1 to O6, the certificate of the
class, a placement, public cells and a halted run. `InChain` collects them for one call. `chain` and `inChain`
compute them for a memory that some VM left behind, for all calls of the chain in the same memory. The rules for the
builtins are **not** checked for the call. They follow from the chain (`rules_of_chain`).

`tools/check_contract_class.lean` does this for six calls of a compiled contract. So the premises can hold together.
It is a test with compiled code, not a theorem of this file, and its calling program is not the operating system of
Starknet. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet HairyCairoSpec.Trust
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm (Memory Registers)
open HairyCairoSpec.Target (maxGrowth)
open HairyCairoChecker.V1.Target (Artifact)
open OsControls (plain rangeB rangeB_iff segmentB segmentB_iff osChain_iff osSegmentChain_iff RangeRule SegmentRule)

variable {F : AirFns} {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact} {cap : Nat}

/-- One call that was made: the function and the registers at both ends. -/
structure Visit where
  /-- The function of the entry point. -/
  entry : SFunc
  /-- Registers at the first step. -/
  start : Registers
  /-- Registers after the return. -/
  stop : Registers

/-- The calls of a list, for the conditions on the OS. -/
def visits (p : Sierra) (l : List Visit) (j : Nat) : OsCall := match l[j]? with
  | some v => callOf p v.entry v.start v.stop
  | none => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, none, fun _ => none⟩

/-- **All premises of `Certified.sound_in_chain`** about call `j` with the frame `i`, which shows `x`. -/
structure InChain (F : AirFns) (p : Sierra) (b : Class Artifact) (m : Memory) (n : Nat) (call : Nat → OsCall) (r : OsRange)
    (seg : Trust.Kind → OsSegment) (j : Nat) (i : Frame cap) (s : Seat) (x : Trace Request Reply × Outcome × Nat) : Prop where
  /-- The range-check segment. -/
  range : OsChain m n call r
  /-- The segments of the builtins that the function takes. -/
  chains : ∀ e f, b.find i = some e → home p b.code e = some f → ∀ K, Takes p f K → OsSegmentChain F K m n call r (seg K)
  /-- The call is in the chain. -/
  lt : j < n
  /-- The frame is not turned away. -/
  enters : Starknet.turned (b.find i) i = none
  /-- The placement. -/
  fits : (platform F p cap).fits b i s
  /-- Memory has no holes. -/
  total : ∀ a, (m a).isSome
  /-- The public cells. -/
  cells : ∀ c ∈ (platform F p cap).cells b i s, m c.1 = some c.2
  /-- Addresses are field elements. -/
  field : FieldMemory m
  /-- The table of prices. -/
  prices : Tabled p b.code.md ⟨m, s.layout.base + b.code.casm.bytecode.toList.length⟩
  /-- The halted run of call `j`, and what it shows. -/
  ran : ∃ steps z, Is p b i s call j z ∧ Casm.RunS m (fun x => x.pc ≠ (platform F p cap).halt s) steps ((platform F p cap).start b i s) z ∧
    z.pc = (platform F p cap).halt s ∧ s.layout.fp + steps * maxGrowth < 2 ^ 64 ∧ (platform F p cap).read b i s m steps z = x
  /-- The host kept its contract. -/
  conforms : (starknet cap).Conforms i [] x.1

/-- The conclusion of the class theorem, for a call with these premises. -/
theorem InChain.sound (h : Certified p a b) {m : Memory} {n : Nat} {call : Nat → OsCall} {r : OsRange}
    {seg : Trust.Kind → OsSegment} {j : Nat} {i : Frame cap} {s : Seat} {x : Trace Request Reply × Outcome × Nat}
    (c : InChain F p b m n call r seg j i s x) : x.2.1.Settled ∧ Accepted F p a i x.1 x.2.1 := by
  obtain ⟨_, _, here, run, halted, short, shows⟩ := c.ran
  exact h.sound_in_chain c.range c.chains c.lt here c.enters c.fits c.total c.cells run halted c.field short c.prices
    shows c.conforms

private def no {α : Type} (why : String) : Except String α := .error s!"OS-CHAIN: {why}"

/-- Check all five ordinary segments as before, and each modular segment used
by any entry. An empty call list asks for neither modular segment. -/
def requiredSegment (p : Sierra) (l : List Visit) (K : Trust.Kind) : Bool :=
  decide (K ∈ plain) || l.any fun v =>
    (slot p K (v.entry.params.map Prod.snd)).isSome || (slot p K v.entry.rets).isSome

theorem requiredSegment_of_takes {p : Sierra} {l : List Visit} {K : Trust.Kind} {v : Visit}
    (mem : v ∈ l) (takes : Takes p v.entry K) : requiredSegment p l K = true := by
  simp only [requiredSegment, Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨v, mem, .inl takes.1⟩

/-- Only the whole-segment rule changes. Check the bounded image for modular
arithmetic and the ordinary per-instance rule for the other five kinds. -/
def imageRule (F : AirFns) (K : Trust.Kind) (cells : Array Felt) (written : Nat → Bool)
    (n : Nat) (call : Nat → OsCall) (r : OsRange) (s : OsSegment) (x : SegmentRule) : Bool :=
  match K, x with
  | .addMod, .whole => Modular.check .add (visible cells written) cells.size s.base.val s.stop.val
  | .mulMod, .whole => Modular.check .mul (visible cells written) cells.size s.base.val s.stop.val
  | _, _ => segmentB F K (solid cells) n call r s x

theorem imageRule_sound {K : Trust.Kind} {cells : Array Felt} {written : Nat → Bool} {n : Nat}
    {call : Nat → OsCall} {r : OsRange} {s : OsSegment} {x : SegmentRule}
    (ok : imageRule F K cells written n call r s x = true) :
    SegmentRule.Holds F K (solid cells) n call r s x := by
  have whole (k : Modular.Family)
      (valid : Modular.check k (visible cells written) cells.size s.base.val s.stop.val = true) :
      SegmentRule.Holds F k.kind (solid cells) n call r s .whole := by
    obtain ⟨_, size, count, last, checked⟩ := Modular.check_iff.mp valid
    intro c le j hj
    rw [Modular.Family.width] at le ⊢
    have row := checked.instanceAt (visible_bounded size written) (visible_agrees size written)
      (solid_field cells) (j := j) (by omega) F
    rw [Felt.ofNat'_val] at row
    exact row
  by_cases ordinary : K ∈ plain
  · apply (segmentB_iff ordinary (solid_field cells) x).mp
    cases K <;> first | exact ok | simp [plain] at ordinary
  · by_cases hw : x = .whole
    · subst x
      cases K <;> first | exact whole .add ok | exact whole .mul ok | simp [plain] at ordinary
    · apply (OsControls.pointers_iff (G := F) x hw).mp
      unfold imageRule at ok
      split at ok <;> first | contradiction | exact ok

/-- Compute all required chain conditions. Each error names the failed rule.
The same written-cell mask applies to every modular batch, including batches
whose last row occurs after the return of the call that started them. -/
def chain (F : AirFns) (p : Sierra) (cells : Array Felt) (l : List Visit) (r : OsRange)
    (seg : Trust.Kind → OsSegment) (written : Nat → Bool := fun _ => true) :
    Except String (PLift (OsChain (solid cells) l.length (visits p l) r ∧
      ∀ K, requiredSegment p l K = true → OsSegmentChain F K (solid cells) l.length (visits p l) r (seg K))) :=
  let kinds := Trust.Kind.all.filter (requiredSegment p l)
  let test := fun K => imageRule F K cells written l.length (visits p l) r (seg K)
  if range : (RangeRule.all.all fun x => rangeB (solid cells) l.length (visits p l) r x) = true then
    if others : (kinds.all fun K => SegmentRule.all.all (test K)) = true then
      .ok ⟨osChain_iff.mpr fun x => (rangeB_iff x).mp (List.all_eq_true.mp range x x.mem_all), fun K is =>
        osSegmentChain_iff.mpr fun x => imageRule_sound
          (List.all_eq_true.mp (List.all_eq_true.mp others K
            (List.mem_filter.mpr ⟨K.mem_all, is⟩)) x x.mem_all)⟩
    else no s!"{kinds.filterMap fun K => (SegmentRule.all.find? fun x =>
      !test K x).map fun x => (K.typeName, reprStr x)}"
  else no s!"{(RangeRule.all.filter fun x => !rangeB (solid cells) l.length (visits p l) r x).map reprStr}"

/-- Execute call `j` of a chain, and compute every other premise. -/
def inChain (F : AirFns) (p : Sierra) (b : Class Artifact) (cells : Array Felt) (l : List Visit) (r : OsRange)
    (seg : Trust.Kind → OsSegment) (ok : OsChain (solid cells) l.length (visits p l) r ∧
      ∀ K, requiredSegment p l K = true → OsSegmentChain F K (solid cells) l.length (visits p l) r (seg K))
    (j : Nat) (i : Frame cap) (s : Seat) (fuel : Nat) :
    Except String {x : Trace Request Reply × Outcome × Nat //
      InChain F p b (solid cells) l.length (visits p l) r seg j i s x} := do
  let m := solid cells
  let ⟨fits⟩ ← placed F p b i s
  match visit : l[j]? with
  | none => no "no such call"
  | some v =>
  if enters : (Starknet.turned (b.find i) i).isNone = true then
    if loaded : ((platform F p cap).cells b i s).all (fun c => m c.1 = some c.2) = true then
      if priced : tabledOk p b.code.md ⟨m, s.layout.base + b.code.casm.bytecode.toList.length⟩ = true then
        match arrive m ((platform F p cap).halt s) fuel ((platform F p cap).start b i s) with
        | none => no "the run does not arrive"
        | some ⟨(steps, z), run, there⟩ =>
          match found : b.find i with
          | none => no "no such entry point"
          | some e =>
            match own : home p b.code e with
            | none => no "no such function"
            | some f =>
              let x := (platform F p cap).read b i s m steps z
              if same : v.entry = f ∧ v.start = s.layout.start e ∧ v.stop = z then
                if short : s.layout.fp + steps * maxGrowth < 2 ^ 64 then
                  if kept : conformsOk i x.1 = true then
                    return ⟨x, {
                      range := ok.1
                      chains := fun e' f' he hf K takes => by
                        cases found.symm.trans he
                        cases own.symm.trans hf
                        apply ok.2
                        apply requiredSegment_of_takes (List.mem_of_getElem? visit)
                        rw [same.1]
                        exact takes
                      lt := (List.getElem?_eq_some_iff.mp visit).1
                      enters := Option.isNone_iff_eq_none.mp enters
                      fits := fits
                      total := solid_total cells
                      cells := fun c hc => by simpa using List.all_eq_true.mp loaded c hc
                      field := solid_field cells
                      prices := tabledOk_sound priced
                      ran := ⟨steps, z, fun e' f' he hf => by
                        cases found.symm.trans he
                        cases own.symm.trans hf
                        simp only [visits, visit, same.1, same.2.1, same.2.2], run, there, short, rfl⟩
                      conforms := conformsOk_sound kept }⟩
                  else no "a reply breaks the host contract"
                else no "too many steps"
              else no "another call"
      else no "another price table"
    else no "a public cell differs"
  else no "the frame is turned away"

end HairyCairoChecker.V1.Starknet
