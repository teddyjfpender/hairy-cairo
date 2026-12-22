import HairyCairoSpec.EndToEnd.Direct
import HairyCairoSpec.Target.Semantics

/-! # Accepted runs as a platform of the end-to-end statement

`EndToEnd.Accepts` and `Target.Accepts` describe the same event in two forms: public cells as a
list with a set of placements, and named conditions. `platform` puts the conditions of `Target` into
the first form, and `accepts_iff` proves that nothing is lost or added.

`EndToEnd.direct` is another platform for a call of one function. `direct_iff` compares the two:
the public cells are the same list, the range-check rules are equivalent, and the placements differ
in the ways listed at `legal_iff`. See docs/spec/21-target-progress.md section 21.11.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.EndToEnd

variable {P I O Q R : Type}

/-! ## Argument cells -/

private theorem mapM_iff {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys ↔
      xs.length = ys.length ∧ ∀ k : Nat, xs[k]?.bind g = ys[k]?
  | [], ys => by
    constructor
    · intro h; cases h; simp
    · rintro ⟨len, _⟩
      cases ys with
      | nil => rfl
      | cons => cases len
  | x :: xs, ys => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    constructor
    · rintro ⟨y, hy, ys, rest, rfl⟩
      obtain ⟨len, cells⟩ := mapM_iff.mp rest
      refine ⟨by simp [len], fun k => ?_⟩
      cases k with
      | zero => simpa using hy
      | succ k => simpa using cells k
    · rintro ⟨len, cells⟩
      cases ys with
      | nil => cases len
      | cons y ys =>
        exact ⟨y, by simpa using cells 0, ys, mapM_iff.mpr
          ⟨by simpa using len, fun k => by simpa using cells (k + 1)⟩, rfl⟩

/-- **The entry reads its arguments** exactly if they are public cells below the frame. If there
are any, they have addresses. -/
theorem params_iff {m : Memory} {s : Registers} {vs : List Felt} (two : 2 ≤ s.fp) :
    (paramCells vs.length).eval m s = some vs ↔
      vs.length + 2 ≤ s.fp ∧ ∀ c ∈ block (s.fp - 2 - vs.length) vs, m c.1 = some c.2 := by
  have shape : (paramCells vs.length).eval m s = (List.range vs.length).mapM fun k : Nat =>
      CellRef.read m s ⟨.fp, (k : Int) - (vs.length : Int) - 2⟩ := by
    simp only [paramCells, RefExpr.eval, List.mapM_map]
    rfl
  have cell : vs.length + 2 ≤ s.fp → ∀ k : Nat,
      CellRef.read m s ⟨.fp, (k : Int) - (vs.length : Int) - 2⟩ =
        m (s.fp - 2 - vs.length + k) := by
    intro room k
    simp only [CellRef.read, CellRef.addr, Registers.base]
    rw [addr_eq (by omega), Option.bind_some]
    exact congrArg m (by omega)
  rw [shape, mapM_iff]
  constructor
  · rintro ⟨_, cells⟩
    have room : vs.length + 2 ≤ s.fp := by
      cases vs with
      | nil => simpa using two
      | cons v vs =>
        have first := cells 0
        simp only [List.length_cons, List.getElem?_range (Nat.succ_pos _), Option.bind_some,
          List.getElem?_cons_zero] at first
        refine Nat.le_of_not_lt fun no => ?_
        have below : Casm.addr s.fp (((0 : Nat) : Int) - ((v :: vs).length : Int) - 2) = none :=
          ite_eq_left (by omega)
        obtain ⟨a, at_, _⟩ := Option.bind_eq_some_iff.mp first
        exact absurd (below.symm.trans at_) nofun
    refine ⟨room, fun c hc => ?_⟩
    obtain ⟨k, lt, rfl⟩ := block_mem hc
    have own := cells k
    rw [List.getElem?_range lt, Option.bind_some, cell room, List.getElem?_eq_getElem lt] at own
    exact own
  · rintro ⟨room, cells⟩
    refine ⟨List.length_range, fun k => ?_⟩
    by_cases lt : k < vs.length
    · rw [List.getElem?_range lt, Option.bind_some, cell room, List.getElem?_eq_getElem lt]
      exact cells _ (block_cell lt)
    · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (by omega)]
      rfl

/-- The code is loaded exactly if its words are public cells. -/
theorem loaded_iff {m : Memory} {base : Nat} {ws : List Int} :
    Loaded m base ws ↔ ∀ c ∈ block base (ws.map Felt.ofInt), m c.1 = some c.2 := by
  constructor
  · intro h c hc
    obtain ⟨k, lt, rfl⟩ := block_mem hc
    simpa using h k (by simpa using lt)
  · intro h k hk
    have lt : k < (ws.map Felt.ofInt).length := by simpa using hk
    exact (h _ (block_cell lt)).trans (congrArg some (List.getElem_map ..))

/-! ## The platform -/

/-- What the loader chooses: a layout, and an entry offset that the artifact lists. -/
structure Loading where
  /-- Where things are. -/
  layout : Layout
  /-- Offset of the entry point. -/
  entry : Nat

/-- All public cells: code, arguments and the saved frame. -/
def Abi.cells (abi : Abi P I) (b : P) (i : I) (l : Layout) : List (Nat × Felt) :=
  block l.base ((abi.code b).map Felt.ofInt) ++ block (l.fp - 2 - (abi.args i).length) (abi.args i) ++
    [(l.fp - 2, Felt.ofNat' l.old), (l.fp - 1, Felt.ofNat' l.fin)]

/-- Every placement at which a verifier accepts a run. -/
structure Loading.Legal (abi : Abi P I) (b : P) (i : I) (s : Loading) : Prop where
  /-- The offset is an entry of the called function. -/
  entry : abi.entry b i s.entry
  /-- The public rules. -/
  ok : s.layout.Ok (abi.code b).length
  /-- The arguments have addresses. -/
  room : (abi.args i).length + 2 ≤ s.layout.fp

/-- **`Target.casm` as an execution system of the end-to-end statement**, for programs that ask
nothing of the host. `place` restricts the loader further. A claim must name it, because
`provable` is asked only for the placements it admits. The last component shown is the number of steps. -/
def platform (abi : Abi P I) (view : View I O) (place : P → I → Layout → Prop) :
    Platform P I Q R O Nat Loading where
  admissible := abi.legal
  refuses _ _ := none
  fits b i s := s.Legal abi b i ∧ place b i s.layout
  start _ _ s := s.layout.start s.entry
  cells b i s := abi.cells b i s.layout
  halt s := s.layout.fin
  rules _ i s m n z := Checked m z (abi.base i) (abi.slot i) ∧
    s.layout.fp + n * maxGrowth < 2 ^ 64
  read _ i _ m n z := ([], view i (result abi i m z), n)

variable {abi : Abi P I} {view : View I O} {place : P → I → Layout → Prop} {b : P} {i : I}
  {m : Memory} {n : Nat} {z : Registers}

/-- The two forms of the public memory. -/
theorem cells_iff {l : Layout} (e : Nat) (two : 2 ≤ l.fp) :
    (∀ c ∈ abi.cells b i l, m c.1 = some c.2) ∧ (abi.args i).length + 2 ≤ l.fp ↔
      Loaded m l.base (abi.code b) ∧
      (paramCells (abi.args i).length).eval m (l.start e) = some (abi.args i) ∧
      m (l.fp - 1) = some (Felt.ofNat' l.fin) ∧ m (l.fp - 2) = some (Felt.ofNat' l.old) := by
  rw [params_iff (s := l.start e) two, loaded_iff]
  simp only [Abi.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Layout.start]
  constructor
  · rintro ⟨all, room⟩
    exact ⟨fun c h => all c (.inl (.inl h)), ⟨room, fun c h => all c (.inl (.inr h))⟩,
      all _ (.inr (.inr rfl)), all _ (.inr (.inl rfl))⟩
  · rintro ⟨code, ⟨room, args⟩, fin, old⟩
    refine ⟨?_, room⟩
    rintro c ((h | h) | rfl | rfl)
    · exact code c h
    · exact args c h
    · exact old
    · exact fin

/-- **Placement, public cells and rules agree.** An accepted run of the platform is an accepted run
of `Target` on a total memory, with nothing left over on either side. -/
theorem accepts_iff {s : Loading} :
    (platform (Q := Q) (R := R) abi view place).fits b i s ∧
        EndToEnd.Accepts (platform (Q := Q) (R := R) abi view place) b i s m n z ↔
      ((∀ a, (m a).isSome) ∧ abi.entry b i s.entry ∧ Accepts abi b i s.layout s.entry m n z) ∧
        place b i s.layout := by
  constructor
  · rintro ⟨⟨⟨entry, ok, room⟩, there⟩, total, cells, run, done, checked, short⟩
    obtain ⟨load, params, fin, old⟩ := (cells_iff s.entry ok.frame.1).mp ⟨cells, room⟩
    exact ⟨⟨total, entry, ok, load, params, fin, old, run, done, checked, short⟩, there⟩
  · rintro ⟨⟨total, entry, acc⟩, there⟩
    obtain ⟨cells, room⟩ := (cells_iff s.entry acc.ok.frame.1).mpr
      ⟨acc.loaded, acc.params, acc.ret, acc.saved⟩
    exact ⟨⟨⟨entry, acc.ok, room⟩, there⟩, total, cells, acc.run, acc.done, acc.checked, acc.short⟩

/-- **What accepted runs show agrees**: over all placements the platform accepts exactly the
observations of `Target.casm`, whichever provers `w` and `π` stand on the honest sides. -/
theorem platform_accepts {w : EndToEnd.Prover P I Q R Loading} {π : Prover P} {tr : Trace Q R} {o : O} :
    ((platform abi view fun _ _ _ => True).component w).accepts b i tr o ↔
      (closed (Q := Q) (R := R) (casm abi view π)).accepts b i tr o := by
  constructor
  · rintro ⟨s, m, k, fits, shows⟩
    cases shows with
    | refused no => cases no
    | @ran n z _ _ _ _ acc eq =>
      cases eq
      obtain ⟨⟨total, entry, acc⟩, _⟩ := accepts_iff.mp ⟨fits, acc⟩
      exact ⟨rfl, s.layout, m, total, s.entry, k, z, entry, acc, rfl⟩
  · rintro ⟨rfl, l, m, total, e, n, z, entry, acc, rfl⟩
    obtain ⟨fits, acc⟩ := accepts_iff (view := view) (place := fun _ _ _ => True) (s := ⟨l, e⟩).mpr
      ⟨⟨total, entry, acc⟩, trivial⟩
    exact ⟨⟨l, e⟩, m, n, fits, .ran rfl acc rfl⟩

/-! ## The platform for one direct call -/

/-- The layout of a placement. The range-check cursor is part of the input in `Target`. -/
def layoutOf (l : Placement) : Layout := ⟨l.base, l.fp, l.halt, l.saved⟩

/-- The calling convention of `direct` in the terms of `Target`. The input contains the first free
range-check cell. -/
def abiOf (e : Entry I) : Abi Artifact (I × Nat) where
  legal b := b.words.length < 2 ^ 32
  code := Artifact.words
  entry b i o := b.entry (e.index i.1) = some o
  args i := (e.args i.1).map (Arg.cell i.2)
  width i := e.width i.1
  base i := i.2
  slot i := (e.pointer i.1).map Prod.snd

/-- The reader of `direct`, without its counters. -/
def viewOf (e : Entry I) : View (I × Nat) Outcome := fun i cells => (e.show i.1 i.2 0 cells).2.1

/-- The cell that `pointer` names is a range-check argument. -/
def Pointed (e : Entry I) (i : I) : Prop :=
  ∀ cell q, e.pointer i = some (cell, q) → ∃ k : Nat, (e.args i)[k]? = some .rangeCheck ∧
    cell = ⟨.fp, (k : Int) - ((e.args i).length : Int) - 2⟩

/-- **Where the two notions of placement differ.** `direct` fixes the order code, frame, range
checks and asks for smaller addresses. `Target` allows any order but not a return to the word after
the code. -/
theorem legal_iff {l : Placement} {words args room : Nat} (short : words < 2 ^ 32) :
    l.Legal words args room ∧ l.halt ≠ l.base + words ↔
      (layoutOf l).Ok words ∧ l.base + words + args + 2 ≤ l.fp ∧ l.fp + room ≤ l.cursor ∧
        l.halt < 2 ^ 63 ∧ l.saved < 2 ^ 63 ∧ l.cursor < 2 ^ 63 := by
  constructor
  · rintro ⟨⟨code, above, outside, stack, small⟩, ne⟩
    exact ⟨⟨by simp only [layoutOf]; omega, by simp only [layoutOf]; omega,
      by simp only [layoutOf]; omega⟩, above, stack, small⟩
  · rintro ⟨⟨region, frame, caller⟩, above, stack, small⟩
    simp only [layoutOf] at region frame caller
    exact ⟨⟨by omega, above, by omega, stack, small⟩, by omega⟩

/-- The public cells are the same list. -/
theorem direct_cells (e : Entry I) (b : Artifact) (i : I) (l : Placement) :
    (direct e).cells b i l = (abiOf e).cells b (i, l.cursor) (layoutOf l) := by
  simp [direct, Abi.cells, abiOf, layoutOf, Entry.cells]

/-- **The two range-check rules are the same**, if the named cell holds the segment base. -/
theorem range_iff {pointer : Option (CellRef × Nat)} {s : Registers} {base : Nat}
    (small : base < 2 ^ 63)
    (holds : ∀ cell q, pointer = some (cell, q) → cell.read m s = some (Felt.ofNat' base)) :
    RangeRule m pointer s z ↔ Checked m z base (pointer.map Prod.snd) := by
  have val : (Felt.ofNat' base).val = base := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
  constructor
  · intro h q hq Q read
    obtain ⟨⟨cell, _⟩, at_, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨B, own, _, seg⟩ := h cell _ at_
    cases own.symm.trans (holds _ _ at_)
    exact val ▸ seg Q read
  · intro h cell q at_
    refine ⟨_, holds _ _ at_, by omega, fun Q read => ?_⟩
    rw [val]
    exact h q (by rw [at_]; rfl) Q read

/-- **Accepted runs of `direct` are accepted runs of `Target`**, at the same placement and in the
same memory. The premises name every difference: a return to the word after the code, a function
without an entry point, a wrong pointer cell, and the bound on the trace, which `direct` does not
have. -/
theorem direct_iff {e : Entry I} {b : Artifact} {i : I} {l : Placement} {o : Nat}
    (size : b.words.length < 2 ^ 32) (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (away : l.halt ≠ l.base + b.words.length) (found : b.entry (e.index i) = some o)
    (pointed : Pointed e i) :
    EndToEnd.Accepts (direct e) b i l m n z ∧ l.fp + n * maxGrowth < 2 ^ 64 ↔
      (∀ a, (m a).isSome) ∧ Accepts (abiOf e) b (i, l.cursor) (layoutOf l) o m n z := by
  have ok := ((legal_iff size).mp ⟨legal, away⟩).1
  have offset : b.offset (e.index i) = o := by simp [Artifact.offset, found]
  have start : (direct e).start b i l = (layoutOf l).start o := by
    simp [direct, Entry.start, Layout.start, layoutOf, offset]
  have len : ((abiOf e).args (i, l.cursor)).length = (e.args i).length := List.length_map _
  have room : ((abiOf e).args (i, l.cursor)).length + 2 ≤ (layoutOf l).fp := by
    have := legal.above
    rw [len]; simp only [layoutOf]; omega
  have rule : (∀ c ∈ (direct e).cells b i l, m c.1 = some c.2) →
      (RangeRule m (e.pointer i) ((direct e).start b i l) z ↔
        Checked m z ((abiOf e).base (i, l.cursor)) ((abiOf e).slot (i, l.cursor))) := by
    intro cells
    refine range_iff legal.small.2.2 fun cell q at_ => ?_
    obtain ⟨k, arg, rfl⟩ := pointed cell q at_
    rw [direct_cells] at cells
    have lt : k < ((abiOf e).args (i, l.cursor)).length := by
      rw [len]; exact (List.getElem?_eq_some_iff.mp arg).1
    have own := cells _ (by
      simp only [Abi.cells, List.append_assoc, List.mem_append]
      exact .inr (.inl (block_cell lt)))
    have value : ((abiOf e).args (i, l.cursor))[k] = Felt.ofNat' l.cursor := by
      have : ((abiOf e).args (i, l.cursor))[k]? = some (Felt.ofNat' l.cursor) := by
        simp [abiOf, arg, Arg.cell]
      exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans this)
    have fp : ((direct e).start b i l).fp = (layoutOf l).fp := by rw [start]; rfl
    rw [value] at own
    simp only [CellRef.read, CellRef.addr, Registers.base, fp]
    rw [addr_eq (by omega), Option.bind_some]
    refine Eq.trans (congrArg m ?_) own
    simp only
    omega
  constructor
  · rintro ⟨⟨total, cells, run, done, rules⟩, short⟩
    have checked := (rule cells).mp rules
    rw [direct_cells] at cells
    rw [start] at run
    obtain ⟨load, params, fin, old⟩ := (cells_iff o ok.frame.1).mp ⟨cells, room⟩
    exact ⟨total, ok, load, params, fin, old, run, done, checked, short⟩
  · rintro ⟨total, acc⟩
    have cells := ((cells_iff o ok.frame.1).mpr ⟨acc.loaded, acc.params, acc.ret, acc.saved⟩).1
    rw [← direct_cells] at cells
    exact ⟨⟨total, cells, start ▸ acc.run, acc.done, (rule cells).mpr acc.checked⟩, acc.short⟩

/-- What `direct` shows for such a run is an observation of `Target.casm`. -/
theorem direct_shows {e : Entry I} {b : Artifact} {i : I} {l : Placement} {o : Nat} {y : Outcome}
    {tr : Trace Request Reply} {k : Usage Counter} {π : Prover Artifact}
    (size : b.words.length < 2 ^ 32) (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (away : l.halt ≠ l.base + b.words.length) (found : b.entry (e.index i) = some o)
    (pointed : Pointed e i)
    (short : ∀ n t, EndToEnd.Accepts (direct e) b i l m n t → l.fp + n * maxGrowth < 2 ^ 64)
    (h : EndToEnd.Shows (direct e) b i l m tr y k) :
    (casm (abiOf e) (viewOf e) π).possible b (i, l.cursor) y := by
  cases h with
  | refused no => simp [direct, found] at no
  | @ran n t _ _ _ _ acc eq =>
    obtain ⟨total, run⟩ := (direct_iff size legal away found pointed).mp ⟨acc, short n t acc⟩
    refine ⟨layoutOf l, m, total, o, n, t, found, run, ?_⟩
    have shown := congrArg (fun r => r.2.1) eq
    refine shown.symm.trans ?_
    simp only [direct, viewOf, result, abiOf]
    cases (stackRef (e.width i)).eval m t <;> rfl

end HairyCairoSpec.Target
