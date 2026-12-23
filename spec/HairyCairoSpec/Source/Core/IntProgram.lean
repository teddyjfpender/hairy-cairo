import HairyCairoSpec.Source.Core.IntReader

/-! # Meaning of an integer-core unit (`derived-int/v1`)

An input selects one declaration and supplies arguments of its parameter
types. The observation is the complete result list: the advanced range
pointer when the declaration is ranged, then the flat cells of the value.
The argument list has the same layout, starting from `cursor`.

No target artifact, certificate or producer label enters this meaning.
-/

namespace HairyCairoSpec.Source.Core.Int

/-- Arguments are valid for the unit, or the placeholder of a rejected unit. -/
def InputValid (bytes : ByteArray) (entry : Nat) (args : List Val) : Prop :=
  match read bytes with
  | .ok ds => Valid ds entry args
  | .error _ => entry = 0 ∧ args = []

instance (bytes : ByteArray) (entry : Nat) (args : List Val) :
    Decidable (InputValid bytes entry args) := by
  unfold InputValid
  split <;> infer_instance

/-- One invocation of one declaration of the unit. -/
structure Input (bytes : ByteArray) where
  /-- Declaration position, in source order. -/
  entry : Nat
  /-- Arguments, in parameter order. -/
  args : List Val
  /-- The declaration exists and the arguments have its parameter types. -/
  valid : InputValid bytes entry args

/-- The declaration threads the range pointer. -/
def ranged (bytes : ByteArray) (entry : Nat) : Bool :=
  match read bytes with
  | .ok ds => (ds[entry]?.map (·.2.ranged)).getD false
  | .error _ => false

/-- Source value and consumed range cells, when defined. -/
def run (bytes : ByteArray) (entry : Nat) (args : List Val) : Option (Val × Nat) :=
  match read bytes with
  | .ok ds => match (Program.fns ds)[entry]? with
    | some g => g args
    | none => none
  | .error _ => none

/-- The range pointer cell, when present. -/
def pointer (bytes : ByteArray) (entry : Nat) (k : Nat) : List Sierra.Value :=
  if ranged bytes entry then [[Felt.ofNat' (cursor + k)]] else []

/-- Verifier-owned argument layout. -/
def args (bytes : ByteArray) (i : Input bytes) : List Sierra.Value :=
  pointer bytes i.entry 0 ++ i.args.map Val.cells

/-- The complete observation. An undefined evaluation observes nothing; no
checked target can return the empty list for a ranged or valued entry. -/
def result (bytes : ByteArray) (i : Input bytes) : List Sierra.Value :=
  match run bytes i.entry i.args with
  | some (v, k) => pointer bytes i.entry k ++ [v.cells]
  | none => []

/-- The first declaration on zero arguments, or the placeholder. -/
def anchor (bytes : ByteArray) : Input bytes :=
  match h : read bytes with
  | .ok ds => ⟨0, ds.zeros, by unfold InputValid; rw [h]; exact read_entry h⟩
  | .error _ => ⟨0, [], by unfold InputValid; rw [h]; exact ⟨rfl, rfl⟩⟩

/-- A unit is admitted when the reader accepts it. -/
def Admitted (bytes : ByteArray) : Prop := ∃ ds, read bytes = .ok ds

/-- Admission fixes every source byte. The result is the source value. -/
def model (src : ByteArray) : Semantics ByteArray (Input src) (List Sierra.Value) where
  admissible bytes := bytes = src ∧ Admitted src
  possible _ i vs := vs = result src i
  honest _ i o := o = some (result src i)
  honest_possible h := Option.some.inj h

/-- An admitted unit has an inhabited input domain and one observation for each
input. This does not say that evaluation succeeds: `result` is the empty list
when `eval` is stuck, and no theorem excludes that for every accepted unit.
Accepted proofs do not rely on it. `IntPaths.paths_sound` proves that every
covered declaration with parameters evaluates, and the result of a closed
declaration is replayed against its nonempty observation. -/
theorem defined {src : ByteArray} (ok : Admitted src) : Defined (model src) src :=
  ⟨⟨anchor src⟩, ⟨rfl, ok⟩, fun _ => ⟨_, rfl⟩, fun _ h => by simp [model] at h⟩

/-- Every valid input of an accepted unit names a declaration and its typed arguments. -/
theorem Input.lookup {src : ByteArray} {ds : Program} (h : read src = .ok ds) (i : Input src) :
    ∃ d, ds[i.entry]? = some d ∧ Typed i.args d.2.params := by
  have v : Valid ds i.entry i.args := by
    have w := i.valid
    simp only [InputValid, h] at w
    exact w
  unfold Valid at v
  cases hd : ds[i.entry]? with
  | none => rw [hd] at v; exact v.elim
  | some d => rw [hd] at v; exact ⟨d, rfl, v⟩

private def step (acc : List Fn) (d : String × Function) : List Fn :=
  acc ++ [fun args => eval acc args.reverse d.2.body]

private theorem fold_prefix : ∀ (ds : Program) (acc : List Fn) (k : Nat), k < acc.length →
    (ds.foldl step acc)[k]? = acc[k]?
  | [], _, _, _ => rfl
  | d :: ds, acc, k, h => by
    rw [List.foldl_cons, fold_prefix ds (step acc d) k (by simp [step]; omega)]
    simp [step, List.getElem?_append_left h]

private theorem fold_get : ∀ (ds : Program) (acc : List Fn) (j : Nat) (d : String × Function),
    ds[j]? = some d → ∃ fs, (ds.foldl step acc)[acc.length + j]? =
      some (fun args => eval fs args.reverse d.2.body)
  | [], _, _, _, h => by simp at h
  | d' :: ds, acc, 0, d, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨acc, ?_⟩
    rw [List.foldl_cons, Nat.add_zero, fold_prefix ds (step acc d') acc.length (by simp [step])]
    simp [step]
  | d' :: ds, acc, j+1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨fs, e⟩ := fold_get ds (step acc d') j d h
    refine ⟨fs, ?_⟩
    rw [List.foldl_cons]
    have len : (step acc d').length = acc.length + 1 := by simp [step]
    rw [len] at e
    rw [show acc.length + (j + 1) = acc.length + 1 + j by omega]
    exact e

/-- The semantic function of a declaration evaluates its own body, with the
semantic functions of some earlier declarations. -/
theorem run_decl {src : ByteArray} {ds : Program} (h : read src = .ok ds) {j : Nat}
    {d : String × Function} (hd : ds[j]? = some d) :
    ∃ fs, ∀ xs, run src j xs = eval fs xs.reverse d.2.body := by
  obtain ⟨fs, e⟩ := fold_get ds [] j d hd
  refine ⟨fs, fun xs => ?_⟩
  simp only [List.length_nil, Nat.zero_add] at e
  simp only [run, h, Program.fns]
  change (match (ds.foldl step [])[j]? with | some g => g xs | none => none) = _
  rw [e]

/-- The range pointer flag of a declaration. -/
theorem ranged_decl {src : ByteArray} {ds : Program} (h : read src = .ok ds) {j : Nat}
    {d : String × Function} (hd : ds[j]? = some d) : ranged src j = d.2.ranged := by
  simp [ranged, h, hd]

end HairyCairoSpec.Source.Core.Int
