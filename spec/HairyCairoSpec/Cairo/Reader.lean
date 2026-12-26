import HairyCairoSpec.Cairo.Parser
import HairyCairoSpec.Cairo.Elaborate
import HairyCairoSpec.Cairo.Sound
import HairyCairoSpec.Cairo.Halts

/-!
# The meaning of source bytes

`read` turns the bytes of one file into a core program, or refuses it with a reason. Two
independent checks stand between an untrusted step and an accepted program. The tree of the parser
is written back and compared with the tokens of the file, and the output of the elaborator is
typed again by `Program.check`. `read_sound` states what an accepted file satisfies.

`meaning` is the instance of `Source.Semantics` whose programs are source bytes. The reader is
fixed, so nobody can choose another one to make a claim easier. A refused file has no input at
all, and so no claim about it can hold. See docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- The functions of a file, in order. An entry is a position in this list. -/
def SourceUnit.names (u : SourceUnit) : List String :=
  u.filterMap fun | .fn _ _ x _ _ _ _ => some x | _ => none

/-- Reads a file: its function names and its core program. -/
def readFile (src : ByteArray) : Except Refusal (List String × Program) := do
  let ts ← tokenize (← decode src)
  let u ← Parser.parse ts
  match u.toks with
  | none => .error (.invalid "operators that need parentheses")
  | some back =>
      if back = ts then do
        let P ← Elab.program u (4 * ts.length + 8)
        if P.check then .ok (u.names, P) else .error (.mismatch "the core program is ill-typed")
      else .error (.mismatch "the tree differs from the text")

/-- Reads the program of a file. -/
def read (src : ByteArray) : Except Refusal Program := (·.2) <$> readFile src

/-- What is known of an accepted file. The parser does not occur here. -/
structure Reads (src : ByteArray) (P : Program) : Prop where
  /-- Some tree has exactly the tokens of the file as its text, and `P` is its elaboration. -/
  tree : ∃ cs pieces u, decode src = .ok cs ∧ lex cs.length cs = .ok pieces ∧
    pieces.flatMap (·.2) = cs ∧ u.toks = some (pieces.filterMap token?) ∧
    Elab.program u (4 * (pieces.filterMap token?).length + 8) = .ok P
  /-- The core program is well typed. -/
  typed : P.check = true

/-- **An accepted file is the text of the tree that was elaborated.** -/
theorem read_sound {src : ByteArray} {P : Program} (h : read src = .ok P) : Reads src P := by
  unfold read readFile tokenize at h
  cases d : decode src with
  | error => simp [d, bind, Except.bind, Functor.map, Except.map] at h
  | ok cs =>
    cases l : lex cs.length cs with
    | error => simp [d, l, bind, Except.bind, Functor.map, Except.map] at h
    | ok pieces =>
      cases p : Parser.parse (pieces.filterMap token?) with
      | error => simp [d, l, p, bind, Except.bind, Functor.map, Except.map] at h
      | ok u =>
        simp only [d, l, p, bind, Except.bind, Functor.map, Except.map] at h
        cases t : u.toks with
        | none => simp [t] at h
        | some back =>
          simp only [t] at h
          by_cases same : back = pieces.filterMap token?
          · cases e : Elab.program u (4 * (pieces.filterMap token?).length + 8) with
            | error => simp [same, e] at h
            | ok Q =>
              by_cases c : Q.check = true
              · simp only [same, e, c, ite_true, Except.ok.injEq] at h
                exact h ▸ ⟨⟨cs, pieces, u, d, l, lex_text l, same ▸ t, e⟩, c⟩
              · simp [same, e, c] at h
          · simp [same] at h

/-! ## The contract instance -/

/-- The admitted invocations of a file. A refused file has none. -/
abbrev SourceInput (src : ByteArray) (m : Mode) :=
  { i : Invocation // ∃ P, read src = .ok P ∧ P.admits m i = true }

/-- The meaning of one file. Its programs are bytes, and only the bytes `src` are admissible. -/
def meaning (src : ByteArray) (m : Mode) (τ : Tariff) :
    Source.Semantics ByteArray (SourceInput src m) Observation where
  admissible b := b = src ∧ ∃ P, read src = .ok P
  possible b i o := b = src ∧ ∃ P, read src = .ok P ∧ o.gas = (τ.at m).left i.1 ∧
    Behaves P (τ.at m) i.1 (some o.ending)
  honest b i r := b = src ∧ ∃ P, read src = .ok P ∧ match r with
    | some o => o.gas = (τ.at m).left i.1 ∧ Behaves P (τ.at m) i.1 (some o.ending)
    | none => Behaves P (τ.at m) i.1 none
  honest_possible h := h

/-- **A file is defined exactly when its core program is.** So a proof about the core program of
an accepted file is a proof about its bytes. -/
theorem meaning_defined_iff {src : ByteArray} {m : Mode} {τ : Tariff} {P : Program}
    (h : read src = .ok P) :
    Source.Defined (meaning src m τ) src ↔ Source.Defined (P.meaning m τ) P := by
  have only : ∀ {Q}, read src = .ok Q → Q = P := fun q => by rw [h] at q; cases q; rfl
  rw [Program.defined_iff]
  constructor
  · intro d
    obtain ⟨i, Q, q, a⟩ := d.inhabited
    refine ⟨⟨i, only q ▸ a⟩, fun j stuck => ?_⟩
    exact d.safe ⟨j.1, P, h, j.2⟩ ⟨rfl, P, h, stuck⟩
  · rintro ⟨⟨i⟩, safe⟩
    refine ⟨⟨i.1, P, h, i.2⟩, ⟨rfl, P, h⟩, fun ⟨j, Q, q, a⟩ => ?_, ?_⟩
    · obtain rfl := only q
      obtain ⟨r, b⟩ := Behaves.exists Q (τ.at m) j
      cases r with
      | none => exact absurd b (safe ⟨j, a⟩)
      | some e => exact ⟨⟨e, (τ.at m).left j⟩, rfl, Q, q, rfl, b⟩
    · rintro ⟨j, Q, q, a⟩ ⟨-, R, r, stuck⟩
      obtain rfl := only q
      obtain rfl := only r
      exact safe ⟨j, a⟩ stuck

/-- A refused file is not defined, whatever the policy. -/
theorem refused_undefined {src : ByteArray} {m : Mode} {τ : Tariff} {r : Refusal}
    (h : read src = .error r) : ¬ Source.Defined (meaning src m τ) src := by
  intro d
  obtain ⟨-, P, q⟩ := d.legal
  rw [h] at q; exact nomatch q

/-- One observation for each input of a file. -/
theorem meaning_unique {src b : ByteArray} {m : Mode} {τ : Tariff} {i : SourceInput src m}
    {x y : Observation} (hx : (meaning src m τ).possible b i x)
    (hy : (meaning src m τ).possible b i y) : x = y := by
  obtain ⟨-, P, p, g, a⟩ := hx
  obtain ⟨-, Q, q, g', a'⟩ := hy
  rw [p] at q; cases q
  have e := Option.some.inj (a.unique a')
  cases x; cases y; simp_all

/-! ## Every accepted file -/

/-- **Every accepted file is defined**, in both gas modes and under every tariff, as soon as it has
one admitted input. No program needs a proof of its own. -/
theorem source_defined_iff {src : ByteArray} {m : Mode} {τ : Tariff} :
    Source.Defined (meaning src m τ) src ↔ Nonempty (SourceInput src m) := by
  constructor
  · exact fun d => d.inhabited
  · rintro ⟨i, P, r, a⟩
    exact (meaning_defined_iff r).mpr (Program.defined (read_sound r).typed a τ)

/-- `source_defined_iff` for a file whose program is known. -/
theorem source_defined {src : ByteArray} {P : Program} {m : Mode} (r : read src = .ok P)
    {i : Invocation} (a : P.admits m i = true) (τ : Tariff) :
    Source.Defined (meaning src m τ) src := source_defined_iff.mpr ⟨i, P, r, a⟩

/-- Why no run of a program diverges: it has no loop and no call cycle, or a gas counter stops
it. -/
def Program.Ends (P : Program) (m : Mode) (τ : Tariff) : Prop :=
  P.halts .unmetered = true ∨ m = .metered ∧ τ.Finite

/-- **Every admitted run shows exactly one ending, and it is not divergence.** `Source.Defined`
alone allows divergence. -/
theorem source_ends {src : ByteArray} {P : Program} {m : Mode} {τ : Tariff}
    (r : read src = .ok P) (ends : P.Ends m τ) (i : SourceInput src m) :
    ∃ o, o.ending ≠ .diverged ∧ ∀ x, (meaning src m τ).possible src i x ↔ x = o := by
  obtain ⟨o, run⟩ := (source_defined_iff (τ := τ).mpr ⟨i⟩).total i
  have run := (meaning src m τ).honest_possible run
  refine ⟨o, fun d => ?_, fun x => ⟨fun y => meaning_unique y run, fun e => e ▸ run⟩⟩
  obtain ⟨-, Q, q, -, b⟩ := run
  rw [r] at q; cases q
  rcases ends with h | ⟨rfl, finite⟩
  · exact b.ends h d
  · exact b.ends_metered (read_sound r).typed finite d

end HairyCairoSpec.Cairo
