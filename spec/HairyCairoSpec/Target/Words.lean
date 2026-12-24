import HairyCairoSpec.Refine.ArrayFlow
import HairyCairoSpec.Target.EndToEnd

/-! # Reading what a returned pointer points to

A `View` sees the returned cells. The words of a panic are not among them: the result holds two
pointers, and the words lie between them in memory. A `Look` sees the memory too.

* `payload` reads the words between two pointers, and `lastWords` those of the last two cells.
* `platformWith` is `platform` with a `Look`. Placements, public cells, rules and costs are the same.
* `sierraWith` is `sierra` with a `Look`. The relation of `array_append` does not say what is stored,
  so the behaviours are those of a second program, `said`, that records it (`Refine/Recorded`). A
  call **fails** as before, by the statements without the record: a context that recorded something
  else is not a failure of the program, and is no execution of it either.
* `EndToEnd.reread` and `SoundOnly.reread` carry a claim from cells to memory. Their premise is that
  every accepted run shows the same through both readers. Nothing about an honest prover is assumed.

`payload` uses the natural number that each field element names. That is the address the machine
uses for a pointer without an offset. Memory here is a function on all naturals, and the machine can
reach an address above the prime by adding an offset, so `Stored` alone does not fix what `payload`
reads (`stored_elsewhere`).
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.EndToEnd
open HairyCairoSpec.Refine.WriteOnce

variable {P P' I O Q R : Type}

/-- Reads the returned cells and the memory they point into. -/
abbrev Look (I O : Type) := I → Memory → Option (List Felt) → O

/-! ## The words between two pointers -/

/-- The cells from `a` up to `b`. `none` if one of them has no value. -/
def payload (m : Memory) (a b : Felt) : Option (List Felt) :=
  (List.range (b - a).val).mapM fun k => m (a + Felt.ofNat' k).val

/-- The cells between the last two of the returned cells. -/
def lastWords (m : Memory) (cells : List Felt) : Option (List Felt) :=
  match cells.reverse with
  | b :: a :: _ => payload m a b
  | _ => none

theorem lastWords_append (m : Memory) (cells : List Felt) (a b : Felt) :
    lastWords m (cells ++ [a, b]) = payload m a b := by
  simp [lastWords]

private theorem distance (a : Felt) (n : Nat) : (a + Felt.ofNat' n - a).val = n % PRIME := by
  have := a.isLt
  rw [Felt.val_sub, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod,
    show PRIME - a.val + (a.val + n % PRIME) = PRIME + n % PRIME by omega, Nat.add_mod_left, Nat.mod_mod]

theorem payload_one {m : Memory} {a w : Felt} (h : m a.val = some w) : payload m a (a + 1) = some [w] := by
  have one : (a + 1 - a).val = 1 := distance a 1
  simp [payload, one, List.range_succ, add_zero', h]

/-- Elements of one cell are the cells themselves. -/
private theorem elems_cells {m : Memory} : ∀ {xs : List Sierra.Value} {a : Felt}, Elems m 1 a xs →
    (List.range xs.length).mapM (fun k => m (a + Felt.ofNat' k).val) = some xs.flatten
  | [], _, _ => rfl
  | x :: xs, a, ⟨head, tail⟩ => by
    obtain ⟨w, hw, rfl⟩ : ∃ w, m a.val = some w ∧ x = [w] := by
      cases hw : m a.val with
      | none => simp [Sierra.Heap.read, List.range_succ, hw] at head
      | some w =>
        simp [Sierra.Heap.read, List.range_succ, hw] at head
        exact ⟨w, rfl, head.symm⟩
    have rest := elems_cells tail
    have shift : (fun k => m (a + Felt.ofNat' 1 + Felt.ofNat' k).val) =
        (fun k => m (a + Felt.ofNat' k).val) ∘ Nat.succ := by
      funext k
      simp only [Function.comp, Nat.succ_eq_one_add, ofNat'_add]
      rw [Felt.add_assoc']
    rw [shift, ← List.mapM_map] at rest
    rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, add_zero', hw, rest]
    rfl

/-- **An array of single cells is read word for word**, whatever its length. The premise says that
the end pointer has not gone round the field. -/
theorem payload_holds {m : Memory} {a b : Felt} {xs : List Sierra.Value} (h : Holds m 1 a b xs)
    (small : xs.length < PRIME) : payload m a b = some xs.flatten := by
  obtain ⟨elems, rfl⟩ := h
  rw [Nat.mul_one]
  unfold payload
  rw [distance, Nat.mod_eq_of_lt small]
  exact elems_cells elems

/-- A stored element need not be where `payload` looks, unless memory is indexed by the field. Here
the element is one prime further. So a claim about words needs `AppendPlaced` or `FieldMemory`. -/
theorem stored_elsewhere : ∃ (m : Memory) (b w : Felt), (∀ a, (m a).isSome) ∧ Stored m b [w] ∧
    payload m b (b + 1) ≠ some [w] := by
  let m : Memory := fun a => if a = PRIME then some 1 else some 0
  have zero : m (0 : Felt).val = some 0 := by
    show (if 0 = PRIME then some (1 : Felt) else some 0) = some 0
    rw [ite_eq_right (by rw [PRIME_eq]; decide)]
  refine ⟨m, 0, 1, ?_, ⟨PRIME, ⟨(Nat.mod_self _).symm, by omega⟩, ite_eq_left rfl, trivial⟩, ?_⟩
  · intro a
    show (if a = PRIME then some (1 : Felt) else some 0).isSome = true
    split <;> rfl
  · rw [payload_one zero]
    decide

/-! ## The two instances -/

/-- **Sierra, with the memory of the execution.** -/
def sierraWith (s : Meaning P I) (said : P → Nat → Option PStmt) (look : Look I O) :
    Source.Semantics P I O where
  admissible := s.legal
  possible a i o := ∃ H vs, Returns (said a) H (s.entry i) (s.env i) vs ∧
    o = look i H.heap (some vs.flatten)
  honest a i
    | some o => ∃ H vs, Returns (said a) H (s.entry i) (s.env i) vs ∧
        o = look i H.heap (some vs.flatten)
    | none => ∃ H, ¬ SierraSteps.Finishes (s.code a) H (fun _ => True)
        (.running (s.entry i) (s.env i) [])
  honest_possible h := h

/-- **`platform` with a reader that sees the memory.** Only the outcome differs. -/
def platformWith (abi : Abi P I) (look : Look I O) (place : P → I → Layout → Prop) :
    Platform P I Q R O Nat Loading where
  admissible := abi.legal
  refuses _ _ := none
  fits b i s := s.Legal abi b i ∧ place b i s.layout
  start _ _ s := s.layout.start s.entry
  cells b i s := abi.cells b i s.layout
  halt s := s.layout.fin
  rules _ i s m n z := Checked m z (abi.base i) (abi.slot i) ∧
    s.layout.fp + n * maxGrowth < 2 ^ 64
  read _ i _ m n z := ([], look i m (result abi i m z), n)

/-- A reader that ignores the memory changes nothing. -/
theorem platformWith_view (abi : Abi P I) (view : View I O) (place : P → I → Layout → Prop) :
    platformWith (Q := Q) (R := R) abi (fun i _ c => view i c) place = platform abi view place := rfl

variable {abi : Abi P I} {view : View I O} {look : Look I O} {place : P → I → Layout → Prop} {b : P}

/-- **Every accepted run shows the same through both readers**, on any memory and at any placement. -/
def Rereads (abi : Abi P I) (view : View I O) (look : Look I O) (b : P) : Prop :=
  ∀ {i l e m n z}, (∀ a, (m a).isSome) → abi.entry b i e → Accepts abi b i l e m n z →
    look i m (result abi i m z) = view i (result abi i m z)

/-- So both platforms show the same. -/
theorem Rereads.shows (h : Rereads abi view look b) {i : I} {s : Loading} {m : Memory} {tr : Trace Q R}
    {o : O} {k : Nat} (fits : (platform (Q := Q) (R := R) abi view place).fits b i s) :
    EndToEnd.Shows (platformWith abi look place) b i s m tr o k ↔
      EndToEnd.Shows (platform abi view place) b i s m tr o k := by
  have same : ∀ {n z}, EndToEnd.Accepts (platform (Q := Q) (R := R) abi view place) b i s m n z →
      look i m (result abi i m z) = view i (result abi i m z) := fun acc => by
    obtain ⟨⟨total, entry, run⟩, _⟩ := accepts_iff.mp ⟨fits, acc⟩
    exact h total entry run
  constructor
  · intro shown
    cases shown with
    | refused no => cases no
    | ran no acc eq =>
      have acc' : EndToEnd.Accepts (platform (Q := Q) (R := R) abi view place) b i s m _ _ :=
        ⟨acc.total, acc.loaded, acc.run, acc.halted, acc.rules⟩
      refine .ran rfl acc' (Eq.trans ?_ eq)
      simp only [platform, platformWith, same acc']
  · intro shown
    cases shown with
    | refused no => cases no
    | ran no acc eq =>
      refine .ran rfl ⟨acc.total, acc.loaded, acc.run, acc.halted, acc.rules⟩ (Eq.trans ?_ eq)
      simp only [platform, platformWith, same acc]

variable {s : Component P' I Q R O} {src : Meter s Nat} {a : P'} {A : Interface I Q R}
  {rel : I → Nat → Nat → Prop} {fine : O → Prop}

/-- **The full claim, with a reader that sees the memory.** The prover is the same. -/
theorem _root_.HairyCairoSpec.EndToEnd.EndToEnd.reread
    (h : EndToEnd A rel fine src (platform abi view place) a b) (same : Rereads abi view look b) :
    EndToEnd A rel fine src (platformWith abi look place) a b where
  observe := by
    obtain ⟨w, r⟩ := h.observe
    refine ⟨w, r.source, r.legal, ?_, ?_, ?_⟩
    · rintro x ⟨s, fits, no⟩
      refine r.safe x ⟨s, fits, ?_⟩
      rintro ⟨tr, o, k, shown, follows⟩
      exact no ⟨tr, o, k, (same.shows fits).mpr shown, follows⟩
    · rintro x y ⟨⟨s, m, k, fits, shown⟩, follows⟩
      exact r.reflect x y ⟨⟨s, m, k, fits, (same.shows fits).mp shown⟩, follows⟩
    · intro x y run
      obtain ⟨s, k, fits, shown, follows⟩ := r.realize x y run
      exact ⟨s, k, fits, (same.shows fits).mpr shown, follows⟩
  resources con fits shown := h.resources con fits ((same.shows fits).mp shown)
  settles := h.settles

/-- The same for soundness alone. -/
theorem SoundOnly.reread {dom : I → Prop}
    (h : SoundOnly A rel fine src (platform abi view place) dom a b) (same : Rereads abi view look b) :
    SoundOnly A rel fine src (platformWith abi look place) dom a b where
  real := h.real
  answers := h.answers
  sound d con fits shown := h.sound d con fits ((same.shows fits).mp shown)

/-- **Soundness at every placement, with a reader that sees the memory**, from what each accepted run
shows. No prover occurs, and the source may allow several outcomes of a call. -/
theorem sound_looking {s : Source.Semantics P' I O} {price : I → Nat} {dom : I → Prop}
    (source : s.admissible a) (legal : abi.legal b) (some_ : ∃ i, dom i)
    (answers : ∀ i, dom i → ∃ o, s.possible a i o)
    (shows : ∀ {i l e m n z}, dom i → (∀ a, (m a).isSome) → abi.entry b i e → Accepts abi b i l e m n z →
      s.possible a i (look i m (result abi i m z)))
    (paced : Paced abi b price) (settles : ∀ i o, dom i → s.possible a i o → fine o) (A : Interface I Q R) :
    SoundOnly A atMost fine (tariff s fun i _ => price i) (platformWith abi look anywhere) dom a b where
  real := ⟨source, legal, some_⟩
  answers d := by
    obtain ⟨o, run⟩ := answers _ d
    exact ⟨[], o, trivial, rfl, run⟩
  sound {i l m _ _ _} d _ fits shown := by
    cases shown with
    | refused no => cases no
    | ran no acc eq =>
      cases eq
      obtain ⟨⟨total, entry, run⟩, _⟩ := accepts_iff.mp (⟨fits, ⟨acc.total, acc.loaded, acc.run, acc.halted, acc.rules⟩⟩ :
        (platform (Q := Q) (R := R) abi (fun _ c => c) anywhere).fits b i l ∧
          EndToEnd.Accepts (platform (Q := Q) (R := R) abi (fun _ c => c) anywhere) b i l m _ _)
      have run' := shows d total entry run
      exact ⟨settles _ _ d run', _, ⟨⟨rfl, run'⟩, rfl⟩, paced total entry run⟩

/-! ## The source side -/

/-- **From the recorded program to the program**, if each call has one answer and some recorded
execution gives it. -/
theorem sierraWith_preserves {x : Meaning P' I} {said : P' → Nat → Option PStmt}
    (d : Source.Defined (sierra x view) a)
    (some_ : ∀ i, ∃ o, (sierraWith x said look).possible a i o)
    (same : ∀ i o, (sierraWith x said look).possible a i o → (sierra x view).possible a i o)
    (one : ∀ i o o', (sierra x view).possible a i o → (sierra x view).possible a i o' → o = o') :
    Source.Preserves (sierraWith x said look) (sierra x view) a a where
  source := ⟨d.inhabited, d.legal, some_, d.safe⟩
  legal := d.legal
  safe := d.safe
  reflect i o run := by
    obtain ⟨o', own⟩ := some_ i
    exact one i o' o (same i o' own) run ▸ own
  realize i o run := same i o run

end HairyCairoSpec.Target
