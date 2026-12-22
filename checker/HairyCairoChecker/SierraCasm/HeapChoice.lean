import HairyCairoChecker.SierraCasm.ArrayContents
import HairyCairoChecker.SierraCasm.Semantic

/-! # Exactness and programs that read memory

`Semantic.Exactness` has two labels. Both fix one outcome before the context:
in **every** heap the function returns that outcome and nothing else. The Sierra
relation of `array_append` relates pointers only, and `unbox` returns whatever
the heap holds. So a function whose result comes out of an array returns
different values in different heaps, and neither label can hold for it.

* `refutes` runs one declared function in two heaps with the relations of
  `strictMeaning`. If the two returns are not renderings of one outcome,
  `refutes_sound` disproves both claims for that function and those arguments.
  `tools/check_heap_choice.lean` applies it to compiled programs.
* `blocked` finds a function that cannot return in the heap of zeros, because
  every path creates a dictionary first. The arena record that `dictNew` reads
  holds a count and its successor. `blocked_sound` disproves both claims for such
  a function, at all arguments.
* `Selects` is what array contents can give instead: in each admitted context
  every return renders the outcome, and nothing is ill-typed. It does not say
  that a return exists. `Selects.machine` is its meaning for accepted artifacts.
* `echo` shows that the difference is not a matter of premises. With its store
  recorded and memory indexed by field elements it has `Selects`, but no outcome
  is returned in all such heaps (`echo_not_exact`). Without either premise it
  does not have `Selects` (`echo_unrecorded`, `echo_needs_field`).

No label, receipt or gate uses `Selects`.
-/

namespace HairyCairoChecker.V1.HeapChoice

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow

/-! ## Two returns that no outcome explains -/

/-- A return with the address of a final allocation taken out. The last value
keeps the distance of its last two cells, and the cells before them. -/
def shape (ys : List Refine.Value) : List Refine.Value :=
  match ys.reverse with
  | [] => []
  | v :: rest => (match v.reverse with
    | b :: a :: w => (b - a) :: w
    | w => w) :: rest

private theorem felt_gap (x d : Felt) : x + d - x = d := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add]
  have := x.isLt; have := d.isLt
  generalize x.val = X at *
  generalize d.val = D at *
  simp only [PRIME_eq] at *
  omega

/-- All renderings of an outcome have one shape. -/
theorem shape_render (o : Outcome) (x y : Felt) : shape (o.render x) = shape (o.render y) := by
  cases o with
  | success vs => rfl
  | payload => simp [shape, Outcome.render, felt_gap]
  | failure rc n => simp [shape, Outcome.render, felt_gap]
  | panic vs pad size => cases pad <;> simp [shape, Outcome.render, errorCells, felt_gap]

variable {p : Sierra} {md : Meta} {f : SFunc} {args : List Sierra.Value}

/-- **Two heaps, two outcomes.** If a function returns values of different shapes
in two contexts, neither exactness claim holds for it. -/
theorem no_exactness {H K : HairyCairoSpec.Sierra.RunContext} {ys zs : List Refine.Value}
    (left : Returns (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) ys)
    (right : Returns (strictMeaning p md) K f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) zs)
    (apart : shape ys ≠ shape zs) (e : Semantic.Exactness) : ¬e.Claim p md f args := by
  cases e with
  | deterministic =>
    rintro ⟨vs, claim⟩
    exact apart (by rw [((claim H).2 _).mp left, ((claim K).2 _).mp right])
  | exactUpToAllocation =>
    rintro ⟨o, -, claim⟩
    obtain ⟨x, rfl⟩ := ((claim H).2 _).mp left
    obtain ⟨y, rfl⟩ := ((claim K).2 _).mp right
    exact apart (shape_render o x y)

/-! ## Running a function in a given heap -/

/-- One permitted result of an implementation. -/
private abbrev Result (op : Impl) (H : HairyCairoSpec.Sierra.RunContext) (vals : List Refine.Value) :=
  {r : Nat × List Refine.Value // (op.sem H).pre vals ∧ (op.sem H).rel r.1 vals r.2}

private def match2 (n a b : Nat) : (vals : List Refine.Value) →
    Option {r : Nat × List Refine.Value // (Sierra.enumMatch2 n a b).pre vals ∧ (Sierra.enumMatch2 n a b).rel r.1 vals r.2}
  | [sel :: inner] =>
    if len : inner.length = n then
      if h : sel = 0 then some ⟨(0, [inner.drop (n - a)]), ⟨sel, inner, rfl, len, .inl h⟩, sel, inner, rfl, .inl ⟨rfl, h, rfl⟩⟩
      else if h : sel = 1 then
        some ⟨(1, [inner.drop (n - b)]), ⟨sel, inner, rfl, len, .inr h⟩, sel, inner, rfl, .inr ⟨rfl, h, rfl⟩⟩
      else none
    else none
  | _ => none

private def matchN (n : Nat) (sizes : List Nat) : (vals : List Refine.Value) →
    Option {r : Nat × List Refine.Value // (Sierra.enumMatchN n sizes).pre vals ∧ (Sierra.enumMatchN n sizes).rel r.1 vals r.2}
  | [sel :: inner] =>
    if len : inner.length = n then
      let k := (List.range sizes.length).findIdx fun k => sel == Felt.ofInt (Sierra.longSelector sizes.length k)
      if h : k < sizes.length ∧ sel = Felt.ofInt (Sierra.longSelector sizes.length k) then
        some ⟨(k, [inner.drop (n - sizes.getD k 0)]), ⟨sel, inner, rfl, len, k, h⟩, sel, inner, rfl, h.1, h.2, rfl⟩
      else none
    else none
  | _ => none

/-- A box of `v`, if the heap has it at the address of its first cell, that is
`v`'s own first value, or at address one. -/
private def boxed (n : Nat) (H : HairyCairoSpec.Sierra.RunContext) (v : Refine.Value) :
    Option {r : Nat × List Refine.Value // (Sierra.intoBox n H.heap).pre [v] ∧ (Sierra.intoBox n H.heap).rel r.1 [v] r.2} :=
  let try' := fun p : Felt =>
    if h : v.length = n ∧ H.heap.read p n = some v ∧ (n = 0 → p = 1) then
      some ⟨(0, [[p]]), ⟨v, rfl, h.1⟩, rfl, v, p, rfl, rfl, h.2⟩
    else none
  (try' 1).orElse fun _ => try' (v.headD 1)

/-- The operations on arrays, boxes and whole values. New arrays start at zero. -/
private def perform (op : Impl) (H : HairyCairoSpec.Sierra.RunContext) (vals : List Refine.Value) :
    Option (Result op H vals) :=
  match op, vals with
  | .arrayNew, [] => some ⟨(0, [[0, 0]]), rfl, rfl, rfl, 0, rfl⟩
  | .arrayAppend, [[a, b], v] =>
    some ⟨(0, [[a, b + Felt.ofNat' v.length]]), ⟨a, b, v, rfl⟩, rfl, a, b, v, rfl, rfl⟩
  | .arrayPopFront n consume, [[a, b]] =>
    if h : a = b then some ⟨(1, if consume then [] else [[a, b]]), ⟨a, b, rfl⟩, a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩
    else some ⟨(0, [[a + Felt.ofNat' n, b], [a]]), ⟨a, b, rfl⟩, a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩
  | .arrayPopBack n, [[a, b]] =>
    if h : a = b then some ⟨(1, [[a, b]]), ⟨a, b, rfl⟩, a, b, rfl, .inr ⟨rfl, h, rfl⟩⟩
    else some ⟨(0, [[a, b - Felt.ofNat' n], [b - Felt.ofNat' n]]), ⟨a, b, rfl⟩, a, b, rfl, .inl ⟨rfl, h, rfl⟩⟩
  | .arrayGet n, [[rc], [a, b], [i]] =>
    if small : i.val < 2 ^ 32 then
      if h : (b - a - (i * Felt.ofNat' n + 1)).val < 2 ^ 128 then
        some ⟨(0, [[rc + 1], [a + i * Felt.ofNat' n]]), ⟨rc, a, b, i, rfl, small⟩, rc, a, b, i, rfl, .inl ⟨rfl, h, rfl⟩⟩
      else if h : (i * Felt.ofNat' n - (b - a)).val < 2 ^ 128 then
        some ⟨(1, [[rc + 1]]), ⟨rc, a, b, i, rfl, small⟩, rc, a, b, i, rfl, .inr ⟨rfl, h, rfl⟩⟩
      else none
    else none
  | .arraySlice n, [[rc], [a, b], [i], [k]] =>
    if small : i.val < 2 ^ 32 ∧ k.val < 2 ^ 32 then
      if h : (b - a - (i + k) * Felt.ofNat' n).val < 2 ^ 128 then
        some ⟨(0, [[rc + 1], [a + i * Felt.ofNat' n, a + (i + k) * Felt.ofNat' n]]),
          ⟨rc, a, b, i, k, rfl, small⟩, rc, a, b, i, k, rfl, .inl ⟨rfl, h, rfl⟩⟩
      else if h : ((i + k) * Felt.ofNat' n - (b - a + 1)).val < 2 ^ 128 then
        some ⟨(1, [[rc + 1]]), ⟨rc, a, b, i, k, rfl, small⟩, rc, a, b, i, k, rfl, .inr ⟨rfl, h, rfl⟩⟩
      else none
    else none
  | .arrayLen n, [[a, b]] =>
    if one : n = 1 then some ⟨(0, [[b - a]]), by
      subst one
      exact ⟨⟨a, b, rfl⟩, rfl, a, b, rfl, rfl⟩⟩
    else if h : Felt.ofNat' ((b - a).val / n) * Felt.ofNat' n = b - a then
      some ⟨(0, [[Felt.ofNat' ((b - a).val / n)]]), by
        show (Sierra.arrayLength n).pre _ ∧ (Sierra.arrayLength n).rel _ _ _
        unfold Sierra.arrayLength
        rw [ite_eq_right one]
        exact ⟨⟨a, b, rfl⟩, rfl, a, b, _, rfl, rfl, h⟩⟩
    else none
  | .spanFromTuple n, [[a]] => some ⟨(0, [[a, a + Felt.ofNat' n]]), ⟨a, rfl⟩, rfl, a, rfl, rfl⟩
  | .unbox n, [[a]] =>
    match h : H.heap.read a n with
    | some v => some ⟨(0, [v]), ⟨a, rfl⟩, rfl, a, v, rfl, h, rfl⟩
    | none => none
  | .intoBox n, [v] | .localBox _ n, [v] => boxed n H v
  | .rename, [v] | .storeTemp, [v] => some ⟨(0, [v]), ⟨v, rfl⟩, rfl, v, rfl, rfl⟩
  | .dup, [v] => some ⟨(0, [v, v]), ⟨v, rfl⟩, rfl, v, rfl, rfl⟩
  | .drop, [v] => some ⟨(0, []), ⟨v, rfl⟩, rfl, ⟨v, rfl⟩, rfl⟩
  | .passthrough, vs | .revokeAp, vs => some ⟨(0, vs), trivial, rfl, rfl⟩
  | .structConstruct, vs => some ⟨(0, [vs.flatten]), trivial, rfl, rfl⟩
  | .structDeconstruct sizes, [v] =>
    if h : v.length = sizes.sum then some ⟨(0, Sierra.splitBy sizes v), ⟨v, rfl, h⟩, rfl, v, rfl, rfl⟩ else none
  | .enumInit sel pad, [v] =>
    some ⟨(0, [Felt.ofInt sel :: (List.replicate pad 0 ++ v)]), ⟨v, rfl⟩, rfl, v, rfl, rfl⟩
  | .enumMatch n a b, vs => match2 n a b vs
  | .enumMatchN n sizes _, vs => matchN n sizes vs
  | .enumV2 false [a] _, [sel :: xs] =>
    if h : sel = 0 ∧ xs.length = a then some ⟨(0, [xs]), by
      obtain ⟨rfl, len⟩ := h
      exact ⟨⟨xs, rfl, len⟩, rfl, xs, rfl, len, rfl⟩⟩
    else none
  | .enumV2 false [a, b] _, vs => match2 (max a b) a b vs
  | .enumV2 false (a :: b :: c :: sizes) _, vs => matchN ((a :: b :: c :: sizes).foldl max 0) (a :: b :: c :: sizes) vs
  | .allocLocal _ n, [] => some ⟨(0, [List.replicate n 0]), rfl, rfl, rfl, _, rfl, List.length_replicate⟩
  | .finalizeLocals _, [] => some ⟨(0, []), rfl, rfl, rfl, rfl⟩
  | .feltIsZero, [[x]] =>
    if h : x = 0 then some ⟨(0, []), ⟨x, rfl⟩, x, rfl, .inl ⟨rfl, h, rfl⟩⟩
    else some ⟨(1, [[x]]), ⟨x, rfl⟩, x, rfl, .inr ⟨rfl, h, rfl⟩⟩
  | .storeLocal, [u, v] =>
    if h : u.length = v.length then some ⟨(0, [v]), ⟨u, v, rfl, h⟩, rfl, u, v, rfl, rfl⟩ else none
  | .withdrawGas k, [[rc], [g]] =>
    if h : g.val < 2 ^ 128 ∧ k ≤ g.val then
      some ⟨(0, [[rc + 1], [⟨g.val - k, Nat.lt_of_le_of_lt (Nat.sub_le ..) g.isLt⟩]]),
        ⟨rc, g, rfl, h.1⟩, rc, g, _, rfl, rfl, .inl ⟨rfl, h.2, rfl⟩⟩
    else none
  | .redepositGas k, [[g]] => some ⟨(0, [[g + Felt.ofNat' k]]), ⟨_, rfl⟩, rfl, g, rfl, rfl⟩
  | _, _ => none

/-- A return of the strict meaning from this statement. -/
abbrev Return (p : Sierra) (md : Meta) (H : HairyCairoSpec.Sierra.RunContext) (i : Nat)
    (V : Refine.Env Refine.Value) := {ys : List Refine.Value // Returns (strictMeaning p md) H i V ys}

private abbrev Go (p : Sierra) (md : Meta) (H : HairyCairoSpec.Sierra.RunContext) :=
  (i : Nat) → (V : Refine.Env Refine.Value) → Option (Return p md H i V)

private def resume {H : HairyCairoSpec.Sierra.RunContext} (go : Go p md H) {i : Nat}
    {V : Refine.Env Refine.Value} {sem : HairyCairoSpec.Sierra.ExecSem} {actual : List Nat} {brs : List (Nat × List Nat)}
    {vals : List Refine.Value} (code : strictMeaning p md i = some (.invoke sem actual brs))
    (get : V.get actual = some vals) (r : Nat × List Refine.Value)
    (ok : (sem H).pre vals ∧ (sem H).rel r.1 vals r.2) : Option (Return p md H i V) :=
  match hb : brs[r.1]? with
  | some (t, xs) =>
    if len : r.2.length = xs.length then
      (go t ((V.drop actual).setAll xs r.2)).map fun tail =>
        ⟨tail.1, .invoke code get ok.1 ok.2 hb len tail.2⟩
    else none
  | none => none

/-- Follow the program. Operations on whole values are above. Every other one
uses the checked rule of the deterministic analysis. -/
private def step {H : HairyCairoSpec.Sierra.RunContext} (go : Go p md H) : Go p md H := fun i V =>
  match hs : p.stmts[i]? with
  | some (.ret xs) =>
    match get : V.get xs with
    | some ys => some ⟨ys, .ret (strictRet hs) get⟩
    | none => none
  | some (.invoke lf _ _) =>
    match hsrc : sourceAt p md i with
    | some (op, actual, targets) =>
      match get : V.get actual with
      | none => none
      | some vals =>
        let ruled := fun (_ : Unit) => do
          let d ← p.libfuncs.lookup lf
          (Automatic.applyStep (α := Option (Return p md H i V)) d hsrc fun s code =>
            .ok (if typed : Typed s.inputs vals then resume go code get (s.eval vals) (by
                obtain ⟨_, _, _, ok⟩ := s.valid vals typed
                exact ⟨(ok H).1, (ok H).2.1⟩)
              else none)).toOption.join
        if plain : deferredAt p md i = none ∧ op ≠ .inverse then
          match perform op H vals with
          | some r => resume go (Automatic.ordinary hsrc plain.1 plain.2) get r.1 r.2
          | none => ruled ()
        else ruled ()
    | none =>
      match call : directCallAt p md i with
      | some (g, actual, xs) =>
        match get : V.get actual with
        | none => none
        | some vals => do
          let callee ← go g.entry (Refine.Env.ofList (g.params.map (·.1)) vals)
          if len : callee.1.length = xs.length then
            let tail ← go (i + 1) ((V.drop actual).setAll xs callee.1)
            return ⟨tail.1, .call (Automatic.direct hsrc call) get callee.2 len tail.2⟩
          else none
      | none => none
  | none => none

private def follow (p : Sierra) (md : Meta) (H : HairyCairoSpec.Sierra.RunContext) : Nat → Go p md H
  | 0 => fun _ _ => none
  | fuel + 1 => step (follow p md H fuel)

/-- One return of a declared function in the heap `H`, if the search finds one. -/
def returned (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value)
    (H : HairyCairoSpec.Sierra.RunContext) (fuel : Nat) :
    Option (Return p md H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args)) := follow p md H fuel _ _

/-- The function returns differently shaped values in the two contexts. -/
def refutes (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value)
    (H K : HairyCairoSpec.Sierra.RunContext) (fuel : Nat) : Bool :=
  match returned p md f args H fuel, returned p md f args K fuel with
  | some ys, some zs => shape ys.1 != shape zs.1
  | _, _ => false

/-- **A positive answer disproves both claims.** -/
theorem refutes_sound {H K : HairyCairoSpec.Sierra.RunContext} {fuel : Nat}
    (h : refutes p md f args H K fuel = true) (e : Semantic.Exactness) : ¬e.Claim p md f args := by
  unfold refutes at h
  split at h
  · next ys zs _ _ => exact no_exactness ys.2 zs.2 (bne_iff_ne.mp h) e
  · cases h

/-- So the whole program has neither label, if its parameters admit the arguments. -/
theorem refutes_program {H K : HairyCairoSpec.Sierra.RunContext} {fuel : Nat}
    (h : refutes p md f args H K fuel = true) (member : f ∈ p.funcs) (admissible : Automatic.Admissible p f args)
    (e : Semantic.Exactness) : ¬e.Certified p md := fun all =>
  refutes_sound h e ((all f member).2 args admissible)

/-! ## Programs that create a dictionary -/

/-- A heap with one value in every cell. -/
def constant (c : Felt) : HairyCairoSpec.Sierra.RunContext := ⟨fun _ => some c, 0⟩

/-- No dictionary can be created there: the arena would hold a count equal to its successor. -/
theorem no_dictionary (c : Felt) (b : Nat) (vals outs : List Refine.Value) :
    ¬(Impl.dictNew.sem (constant c)).rel b vals outs := by
  rintro ⟨-, p, a, info, count, finalized, start, -, -, ⟨-, -, old, -, -, new, -⟩, -⟩
  have eq : count = count + Felt.ofInt 1 := (Option.some.inj old).symm.trans (Option.some.inj new)
  have h := congrArg Fin.val eq
  rw [Felt.val_add, show (Felt.ofInt 1).val = 1 from rfl] at h
  have := count.isLt
  generalize count.val = A at *
  simp only [PRIME_eq] at *
  omega

/-- Every path from the statement creates a dictionary before it returns. -/
def blocked (p : Sierra) (md : Meta) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    match sourceAt p md i, deferredAt p md i with
    | some (.dictNew, _, _), none => true
    | _, _ =>
      match strictMeaning p md i with
      | some (.invoke _ _ brs) => brs.all fun x => blocked p md fuel x.1
      | some (.call entry _ _ _) => blocked p md fuel entry || blocked p md fuel (i + 1)
      | _ => false

/-- So there is no return from it in a constant heap. -/
theorem blocked_no_return {fuel i : Nat} (h : blocked p md fuel i = true) (c : Felt)
    (V : Refine.Env Refine.Value) (ys : List Refine.Value) :
    ¬Returns (strictMeaning p md) (constant c) i V ys := by
  induction fuel generalizing i V ys with
  | zero => cases h
  | succ fuel ih =>
    intro run
    unfold blocked at h
    split at h
    · next src free =>
      have code := Automatic.ordinary src free (by simp)
      cases run with
      | ret hp => cases code.symm.trans hp
      | call hp => cases code.symm.trans hp
      | invoke hp _ _ rel =>
        cases code.symm.trans hp
        exact no_dictionary c _ _ _ rel
    · split at h
      · next code =>
        cases run with
        | ret hp => cases code.symm.trans hp
        | call hp => cases code.symm.trans hp
        | invoke hp _ _ _ target _ rest =>
          cases code.symm.trans hp
          exact ih (List.all_eq_true.mp h _ (List.mem_of_getElem? target)) _ _ rest
      · next code =>
        cases run with
        | ret hp => cases code.symm.trans hp
        | invoke hp => cases code.symm.trans hp
        | call hp _ callee _ resume =>
          cases code.symm.trans hp
          rcases Bool.or_eq_true _ _ ▸ h with h | h
          · exact ih h _ _ callee
          · exact ih h _ _ resume
      · cases h

/-- Both claims promise a return in every heap. -/
theorem no_return {H : HairyCairoSpec.Sierra.RunContext} (none : ∀ ys, ¬Returns (strictMeaning p md) H f.entry
    (Refine.Env.ofList (f.params.map Prod.fst) args) ys) (e : Semantic.Exactness) : ¬e.Claim p md f args := by
  cases e with
  | deterministic =>
    rintro ⟨vs, claim⟩
    exact none vs (((claim H).2 _).mpr rfl)
  | exactUpToAllocation =>
    rintro ⟨o, -, claim⟩
    exact none _ (((claim H).2 _).mpr ⟨0, rfl⟩)

/-- **A blocked function has neither claim, at any arguments.** -/
theorem blocked_sound {fuel : Nat} (h : blocked p md fuel f.entry = true) (args : List Sierra.Value)
    (e : Semantic.Exactness) : ¬e.Claim p md f args :=
  no_return (fun ys => blocked_no_return h 0 _ ys) e

/-- So a program that declares one has neither label. Its parameters need no
domain here: `Certified` itself asks for one, and every domain is inhabited. -/
theorem blocked_program {fuel : Nat} (h : blocked p md fuel f.entry = true) (member : f ∈ p.funcs)
    (e : Semantic.Exactness) : ¬e.Certified p md := by
  intro all
  obtain ⟨⟨ins, params⟩, claims⟩ := all f member
  obtain ⟨args, typed⟩ := Typed.inhabited ins
  exact blocked_sound h args e (claims args ⟨ins, params, typed⟩)

/-! ## What array contents can give -/

/-- In every admitted context nothing is ill-typed, and every return renders `o`.
Nothing says that a return exists. -/
def Selects (P : Nat → Option PStmt) (i : Nat) (V : Refine.Env Refine.Value)
    (admitted : HairyCairoSpec.Sierra.RunContext → Prop) (o : Outcome) : Prop :=
  ∀ H, admitted H → ¬IllTyped P H i V ∧ ∀ ys, Returns P H i V ys → ∃ x, ys = o.render x

/-- An exact claim gives this one, with the stores recorded, for any contexts. -/
theorem Selects.of_exact {o : Outcome} (h : Semantic.Exact p md f args o)
    (admitted : HairyCairoSpec.Sierra.RunContext → Prop) :
    Selects (recordedStrict p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) admitted o :=
  fun H _ => ⟨fun bad => (h H).1 (recorded_strict.2 bad), fun _ ret => ((h H).2 _).mp (recorded_strict.1 _ ret)⟩

/-- **Its meaning for machine runs.** A qualifying run of an accepted artifact, in
an admitted memory, leaves a rendering of the outcome on the stack. -/
theorem Selects.machine {c : Casm} {cert : Cert} {r : Report} {admitted : HairyCairoSpec.Sierra.RunContext → Prop}
    {o : Outcome} {mem : Memory} {base : Nat} {s t : Registers}
    (h : Selects (recordedStrict p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) admitted o)
    (accepted : checkComplete p c cert md = .ok r)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (run : Automatic.Run p c cert md r f args mem base s t)
    (ok : admitted ⟨mem, base + c.bytecode.toList.length⟩) :
    ∃ x, (stackRef (o.render x).flatten.length).eval mem t = some (o.render x).flatten ∧ t.fp = s.fp := by
  obtain ⟨checked, complete⟩ := checkComplete_ok accepted
  obtain ⟨e, hfe, pc⟩ := run.entry
  obtain ⟨enabled, N, hr, ap, rc⟩ := run.trace
  rcases check_sound_recorded p c cert md r checked complete f e hfe args sizes mem base s t N run.loaded run.bound
    run.total pc run.frame run.params enabled hr run.ret run.fp ap rc with ⟨vs, ret, stack, fp⟩ | bad
  · obtain ⟨x, rfl⟩ := (h _ ok).2 vs ret
    exact ⟨x, stack, fp⟩
  · exact absurd bad (h _ ok).1

/-! ## The premises do not close the gap -/

/-- Put `x` into a new array, take it out and return it. With `store` the append
records its element. Variables 0 and 1 are the arguments. -/
def echo (store : Bool) (i : Nat) : Option PStmt :=
  match i with
  | 0 => some (.invoke (fun _ => Sierra.arrayNew) [] [(1, [2])])
  | 1 => some (.invoke (if store then recordSem fun _ => Sierra.arrayAppend else fun _ => Sierra.arrayAppend) [2, 0] [(2, [3])])
  | 2 => some (.invoke (fun _ => Sierra.arrayPopFront 1 true) [3] [(3, [4, 5]), (5, [])])
  | 3 => some (.invoke (fun H => Sierra.unbox 1 H.heap) [5] [(4, [6])])
  | 4 => some (.ret [6])
  | 5 => some (.ret [1])
  | _ => none

/-- Total memory indexed by field elements. -/
def Field (H : HairyCairoSpec.Sierra.RunContext) : Prop := (∀ a, (H.heap a).isSome) ∧ FieldMemory H.heap

private theorem next_ne (a : Felt) : a ≠ a + 1 := by
  intro h
  have h := congrArg Fin.val h
  rw [Felt.val_add, show (1 : Felt).val = 1 from rfl] at h
  have := a.isLt
  generalize a.val = A at *
  simp only [PRIME_eq] at *
  omega

private theorem invoked {P : Nat → Option PStmt} {H : HairyCairoSpec.Sierra.RunContext} {i : Nat}
    {V : Refine.Env Refine.Value} {ys : List Refine.Value} {sem : HairyCairoSpec.Sierra.ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} (hp : P i = some (.invoke sem args brs)) (run : Returns P H i V ys) :
    ∃ b vals outs t xs, V.get args = some vals ∧ (sem H).rel b vals outs ∧ brs[b]? = some (t, xs) ∧
      Returns P H t ((V.drop args).setAll xs outs) ys := by
  cases run with
  | ret h => cases hp.symm.trans h
  | invoke h hv _ rel hb _ rest => cases hp.symm.trans h; exact ⟨_, _, _, _, _, hv, rel, hb, rest⟩
  | call h => cases hp.symm.trans h

/-- What an execution of `echo` returns: some cell of the heap, and the recorded
append says which. The empty branch is never taken. -/
theorem echo_returns {store : Bool} {H : HairyCairoSpec.Sierra.RunContext} {x y : Felt} {ys : List Refine.Value}
    (run : Returns (echo store) H 0 [(0, [x]), (1, [y])] ys) :
    ∃ a v, H.heap.read a 1 = some v ∧ ys = [v] ∧ (store = true → AppendStored H.heap [[a, a], [x]]) := by
  obtain ⟨_, _, _, _, _, hv, ⟨rfl, rfl, a, rfl⟩, hb, run⟩ := invoked rfl run
  cases hb; cases hv
  obtain ⟨b, _, outs, _, _, hv, rel, hb, run⟩ := invoked rfl run
  cases hv
  have both : Sierra.arrayAppend.rel b [[a, a], [x]] outs ∧ (store = true → AppendStored H.heap [[a, a], [x]]) := by
    cases store
    · exact ⟨rel, fun h => by cases h⟩
    · exact ⟨rel.1, fun _ => rel.2⟩
  obtain ⟨⟨rfl, _, _, _, ⟨⟩, rfl⟩, stored⟩ := both
  cases hb
  obtain ⟨_, _, _, _, _, hv, ⟨_, _, rfl, ⟨rfl, -, rfl⟩ | ⟨rfl, same, rfl⟩⟩, hb, run⟩ := invoked rfl run
  · cases hb; cases hv
    obtain ⟨_, _, _, _, _, hv, ⟨rfl, _, v, rfl, read, rfl⟩, hb, run⟩ := invoked rfl run
    cases hb; cases hv
    cases run with
    | invoke h => cases h
    | call h => cases h
    | ret h hv => cases h; cases hv; exact ⟨_, v, read, rfl, stored⟩
  · cases hv
    exact absurd same (next_ne a)

private theorem not_ill {P : Nat → Option PStmt} {H : HairyCairoSpec.Sierra.RunContext} {i : Nat}
    {V : Refine.Env Refine.Value} {sem : HairyCairoSpec.Sierra.ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} {vals : List Refine.Value} (hp : P i = some (.invoke sem args brs))
    (hv : V.get args = some vals) (pre : (sem H).pre vals)
    (rest : ∀ b outs t xs, (sem H).rel b vals outs → brs[b]? = some (t, xs) →
      ¬IllTyped P H t ((V.drop args).setAll xs outs)) : ¬IllTyped P H i V := by
  intro bad
  cases bad with
  | here h hv' no => cases hp.symm.trans h; cases hv.symm.trans hv'; exact no pre
  | invoke h hv' _ rel hb _ bad => cases hp.symm.trans h; cases hv.symm.trans hv'; exact rest _ _ _ _ rel hb bad
  | callIn h => cases hp.symm.trans h
  | callRet h => cases hp.symm.trans h

private theorem ret_not_ill {P : Nat → Option PStmt} {H : HairyCairoSpec.Sierra.RunContext} {i : Nat}
    {V : Refine.Env Refine.Value} {args : List Nat} (hp : P i = some (.ret args)) : ¬IllTyped P H i V := by
  intro bad
  cases bad with
  | here h => cases hp.symm.trans h
  | invoke h => cases hp.symm.trans h
  | callIn h => cases hp.symm.trans h
  | callRet h => cases hp.symm.trans h

/-- **With both premises `echo` selects its argument.** No allocator is assumed honest. -/
theorem echo_selects (x y : Felt) : Selects (echo true) 0 [(0, [x]), (1, [y])] Field (.success [[x]]) := by
  intro H field
  constructor
  · refine not_ill rfl rfl rfl ?_
    rintro _ _ _ _ ⟨rfl, -, a, rfl⟩ hb
    cases hb
    refine not_ill rfl rfl ⟨_, _, _, rfl⟩ ?_
    rintro _ _ _ _ ⟨⟨rfl, _, _, _, eq, rfl⟩, -⟩ hb
    cases hb; cases eq
    refine not_ill rfl rfl ⟨_, _, rfl⟩ ?_
    rintro _ _ _ _ ⟨_, _, eq, ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩⟩ hb <;> cases hb <;> cases eq
    · refine not_ill rfl rfl ⟨_, rfl⟩ ?_
      rintro _ _ _ _ ⟨rfl, _, _, _, _, rfl⟩ hb
      cases hb
      exact ret_not_ill rfl
    · exact ret_not_ill rfl
  · intro ys run
    obtain ⟨a, v, read, rfl, stored⟩ := echo_returns run
    have := (stored rfl _ _ _ rfl).read field.2
    cases this.symm.trans read
    exact ⟨0, rfl⟩

/-- Such a heap meets both premises. -/
theorem constant_field (c : Felt) : Field (constant c) := ⟨fun _ => rfl, fun _ => rfl⟩

private theorem echo_run {store : Bool} {x y : Felt} {H : HairyCairoSpec.Sierra.RunContext} {v : Refine.Value}
    (read : H.heap.read 64 1 = some v) (stored : store = true → AppendStored H.heap [[64, 64], [x]]) :
    Returns (echo store) H 0 [(0, [x]), (1, [y])] [v] := by
  refine .invoke (b := 0) (outs := [[64, 64]]) rfl rfl rfl ⟨rfl, rfl, _, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (vals := [[64, 64], [x]]) (outs := [[64, 65]]) rfl rfl ?_ ?_ rfl rfl ?_
  · cases store <;> exact ⟨_, _, _, rfl⟩
  · have rel : Sierra.arrayAppend.rel 0 [[64, 64], [x]] [[64, 65]] := ⟨rfl, _, _, _, rfl, by rfl⟩
    cases store
    · exact rel
    · exact ⟨rel, stored rfl⟩
  refine .invoke (b := 0) (outs := [[65, 65], [64]]) rfl rfl ⟨_, _, rfl⟩
    ⟨_, _, rfl, .inl ⟨rfl, by decide, by rfl⟩⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [v]) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, _, rfl, read, rfl⟩ rfl rfl ?_
  exact .ret rfl rfl

/-- **No outcome is exact for `echo`, even with both premises.** In a heap that
does not hold the argument the recorded program returns nothing at all. -/
theorem echo_not_exact (y : Felt) (o : Outcome) :
    ¬∀ H, Field H → ∀ ys, Returns (echo true) H 0 [(0, [1]), (1, [y])] ys ↔ ∃ x, ys = o.render x := by
  intro all
  obtain ⟨a, v, read, -, stored⟩ := echo_returns (((all (constant 0) (constant_field 0)) _).mpr ⟨0, rfl⟩)
  have := (stored rfl _ _ _ rfl).read (constant_field 0).2
  have none : (constant 0).heap.read a 1 = some [0] := rfl
  exact absurd (none.symm.trans this) (by decide)

/-- The premise is not empty: in a heap of ones the same program returns. -/
theorem echo_possible (y : Felt) : Returns (echo true) (constant 1) 0 [(0, [1]), (1, [y])] [[1]] :=
  echo_run rfl fun _ _ _ _ h => by
    cases h
    exact ⟨64, ⟨rfl, by decide⟩, rfl, trivial⟩

/-- Without the recorded store `echo` selects nothing. -/
theorem echo_unrecorded (x y : Felt) (o : Outcome) : ¬Selects (echo false) 0 [(0, [x]), (1, [y])] Field o := by
  intro h
  obtain ⟨a, ha⟩ := (h (constant 0) (constant_field 0)).2 _ (echo_run (v := [0]) rfl fun h => by cases h)
  obtain ⟨b, hb⟩ := (h (constant 1) (constant_field 1)).2 _ (echo_run (v := [1]) rfl fun h => by cases h)
  have := shape_render o a b
  rw [← ha, ← hb] at this
  exact absurd this (by decide)

/-- A memory where one field element names two cells. -/
def doubled : HairyCairoSpec.Sierra.RunContext := ⟨fun a => some (if a = 64 then 0 else 1), 0⟩

/-- Without field addresses `echo` can store its argument in one cell and read another. -/
theorem echo_needs_field (y : Felt) : (∀ a, (doubled.heap a).isSome) ∧
    Returns (echo true) doubled 0 [(0, [1]), (1, [y])] [[0]] :=
  ⟨fun _ => rfl, echo_run rfl fun _ _ _ _ h => by
    cases h
    exact ⟨64 + PRIME, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, trivial⟩⟩

end HairyCairoChecker.V1.HeapChoice
