import HairyCairoSpec.Improve.Carry
import HairyCairoChecker.Improve.Account
import HairyCairoChecker.Improve.Infer
import HairyCairoChecker.SierraCasm.Performed

/-! # The join without a premise about types

`Joined` has two weak points. It assumes that every result of the run is a value of its type
(`Honest.typed`), and it has the alternative that the program applies an operation to operands outside its
precondition (`IllTyped`). `JoinedTyped` removes both for the operations that `Infer.infer` and
`Infer.ready` know: their results have the declared types, and the types of the operands imply the
precondition. The gas counter after a refund is a number of its type because refunds return only what was
withdrawn or was there at the start (`Join.banked`). What is left is in `Supplied`, statement by statement,
and speaks only of what the CASM run performs. `Join.settled`, `Join.counted` and `Join.prepared` say for which
results and which operations nothing is left.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1 (Sierra Meta SFunc valueArg typeArg)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (Heap RunContext ExecSem)
open HairyCairoSpec.Trust (AirFns)

/-! ## Declared types -/

private def bits : List (String × Nat) :=
  [("u8", 8), ("u16", 16), ("u32", 32), ("u64", 64), ("u128", 128)]

private def signedBits : List (String × Nat) :=
  [("i8", 7), ("i16", 15), ("i32", 31), ("i64", 63), ("i128", 127)]

/-- What a declared type says about its cells, whose parts say `known`. A type that this file does not know
is any cells of its size. -/
def tyOf (p : Sierra) (known : Std.HashMap Nat Ty) (t : Nat) (d : V1.Decl) : Option Ty := do
  let size ← p.typeSize t
  let inner : Option Ty := d.args.head? >>= typeArg >>= (known[·]?)
  let parts : Option (List Ty) := d.args.tail.mapM fun a => do known[← typeArg a]?
  if let some b := bits.lookup d.generic then return Infer.below (2 ^ b)
  if let some b := signedBits.lookup d.generic then return .int (-2 ^ b) (2 ^ b - 1)
  match d.generic with
  | "BoundedInt" => match d.args.map valueArg with
    | [some lo, some hi] => return .int lo hi
    | _ => none
  | "GasBuiltin" => return Infer.limb
  | "BuiltinCosts" => return .prices
  | "U128MulGuarantee" => return Infer.product
  | "NonZero" => return .nonzero (← inner)
  | "Nullable" => return .nullable (← inner)
  | "Snapshot" => inner
  | "Array" => return .array (← inner)
  | "Box" => return .box (← inner)
  | "Struct" => return .struct (← parts)
  | "Enum" => return .enum (← parts)
  | "EcPoint" => return .point
  | "EcState" => return .curve
  | "IntRange" => match ← inner with
    | .int lo hi => return .span lo hi
    | _ => return .any size
  | _ => return .any size

/-- The declared types whose parts are known, added to `known`, for as long as there are more. An array or a
box can stand before the type of its elements, so one pass over the declarations is not enough. A type that
contains itself behind a pointer stays unknown. -/
private def tyPasses (p : Sierra) : Nat → Std.HashMap Nat Ty → Std.HashMap Nat Ty
  | 0, known => known
  | n + 1, known =>
    let more := p.types.foldl (init := known) fun known (t, d) =>
      if known.contains t then known else match tyOf p known t d with
        | some s => known.insert t s
        | none => known
    if more.size == known.size then known else tyPasses p n more

/-- The declared types. -/
def tyTable (p : Sierra) : Std.HashMap Nat Ty := tyPasses p p.types.length {}

/-- Cells that fit the shape are good values of the type, whatever its pointers lead to. -/
def simple : Ty → Shape → Bool
  | .int lo hi, .word (some n) => lo ≤ 0 && n ≤ hi + 1
  | .int lo hi, .gas => lo ≤ 0 && 2 ^ 128 ≤ hi + 1
  | t, s => t.free && t.size == s.size

/-- A pointer to prices is typed as such. -/
private def tabled : Shape → Ty → Bool
  | .prices, .prices => true
  | .prices, _ => false
  | _, _ => true

namespace Join

variable (J : Join) (D : Std.HashMap Nat Ty)

/-- A declared type, if its values can be read as contents (`Ty.fits`). A pointer to prices has to be the one
that the runner gave. -/
def ty (t : Nat) : Option Ty := do
  let ty ← D[t]?
  let s ← J.shapes[t]?
  if ty.fits s && ty.size == s.size && tabled s ty then some ty else none

/-- The same for several types. -/
def tys (ts : List Nat) : Option (List Ty) := ts.mapM (J.ty D)

/-- What the types of the operands say about the results on each branch. -/
def answers (lib site : Nat) : Option (List (List Ty)) := do
  let i ← J.impl lib site
  let g ← J.signature[lib]?
  Infer.infer ((J.code.libfuncs.lookup lib).any (·.generic == "array_append")) i (← J.tys D g.params)

/-- **Result `k` on branch `b` is of its declared type**, by the rules. A branch without an answer cannot be
taken. -/
def settled (lib site b k : Nat) : Bool :=
  match J.answers D lib site, J.signature[lib]? >>= (·.results[b]?) >>= J.tys D with
  | some tss, some ts => match tss[b]? with
    | some us => match us[k]?, ts[k]? with
      | some u, some t => u.le t
      | _, _ => false
    | none => true
  | _, _ => false

/-- Result `k` on branch `b` is a gas counter, and its type holds every number below `2^128`. -/
def counted (lib b k : Nat) : Bool :=
  match J.signature[lib]? >>= (·.results[b]?) >>= (·[k]?) with
  | some t => match J.shapes[t]?, J.ty D t with
    | some .gas, some ty => simple ty .gas
    | _, _ => false
  | none => false

/-- **The operands satisfy the precondition**, by their types. -/
def prepared (lib site : Nat) : Bool :=
  match J.impl lib site, J.signature[lib]? >>= (J.tys D ·.params) with
  | some i, some ss => Infer.ready i ss
  | _, _ => false

/-- Every type that a function or a reachable statement uses is known. -/
def typable : Bool :=
  let T := J.typing
  (J.code.funcs.all fun f => (J.tys D (f.params.map (·.2))).isSome && (J.tys D f.rets).isSome) &&
    (List.range J.pair.new.listing.rows.size).all fun i => match T[i]?, J.pair.new.listing.rows[i]? with
      | some (some _), some (.op lib _ _ _) => match J.signature[lib]? with
        | some g => (J.tys D g.params).isSome && g.results.all fun ts => (J.tys D ts).isSome
        | none => false
      | _, _ => true

/-! ## The premises that are left -/

/-- **What the CASM run has to supply.** `arrived` and `performed` are the statements of the new program that
the run reaches and performs, with operands and results (`V1.Arrived`, `V1.Performed`). -/
structure Supplied (R : RunContext) (F : AirFns) (arrived : Nat → List Value → Prop)
    (performed : Nat → Nat → List Value → List Value → Prop) : Prop where
  /-- A result that no rule settles is a value of its type, with what its pointers lead to. These are the
  length of an array, typed data of the host, and the results of operations without a rule. The gas counter
  belongs to them only if the program squashes dictionaries (`banked`). -/
  results : ∀ i b ins outs lib us ts k t w, performed i b ins outs → J.libAt i = some lib →
    J.signature[lib]? >>= (·.results[b]?) = some us → J.tys D us = some ts → ts[k]? = some t → outs[k]? = some w →
    J.settled D lib i b k = false → (J.banked = true → J.counted D lib b k = false) → t.Good R w
  /-- A system call gives back at most the gas that it got (`starknet_os.syscall_gas`). -/
  replies : ∀ i b ins outs lib ss ts, performed i b ins outs → J.libAt i = some lib → (J.call lib).isSome = true →
    J.takes lib = some ss → J.gives lib b = some ts → gasIn ts outs ≤ gasIn ss ins
  /-- An operation whose types do not imply its precondition gets operands that satisfy it. -/
  operands : ∀ i ins lib sem, arrived i ins → J.libAt i = some lib → J.raw lib i = some sem →
    J.prepared D lib i = false → (sem R).pre ins
  /-- The records of the builtins that the run used are right (`air.pedersen`, `air.poseidon`,
  `air.bitwise`, `air.ec_op` and the others). -/
  builtins : ∀ i b ins outs lib op, performed i b ins outs → J.libAt i = some lib → J.impl lib i = some op →
    V1.Provenance.Post op F R.heap b ins outs
  /-- The builtin for the curve gives points of the curve (`air.ec_op`). It says nothing about a program
  without that builtin: then `F` can be chosen so. -/
  curve : Infer.Curved F
  /-- The runner gave a table of small prices (`runtime.builtin_costs`). -/
  costs : HairyCairoSpec.Trust.BuiltinCosts R

end Join

/-- **No type is left to a premise.** Every result has its type by the rules or by the gas account, and the types
of the operands imply every precondition. -/
def Join.closed (J : Join) (D : Std.HashMap Nat Ty) : Bool :=
  J.banked && (List.range J.pair.new.listing.rows.size).all fun i => match J.libAt i with
    | some lib => J.prepared D lib i && ((J.signature[lib]?).map (·.results)).all fun tss =>
        tss.zipIdx.all fun (us, b) => (List.range us.length).all fun k => J.settled D lib i b k || J.counted D lib b k
    | none => true

/-- For such a program only the premises about system calls, builtins and prices remain. -/
theorem supplied_of_closed {J : Join} {D : Std.HashMap Nat Ty} {R : RunContext} {F : AirFns}
    {arrived : Nat → List Value → Prop} {performed : Nat → Nat → List Value → List Value → Prop}
    (closed : J.closed D = true)
    (replies : ∀ i b ins outs lib ss ts, performed i b ins outs → J.libAt i = some lib → (J.call lib).isSome = true →
      J.takes lib = some ss → J.gives lib b = some ts → gasIn ts outs ≤ gasIn ss ins)
    (builtins : ∀ i b ins outs lib op, performed i b ins outs → J.libAt i = some lib → J.impl lib i = some op →
      V1.Provenance.Post op F R.heap b ins outs)
    (curve : Infer.Curved F) (costs : HairyCairoSpec.Trust.BuiltinCosts R) : J.Supplied D R F arrived performed := by
  simp only [Join.closed, Bool.and_eq_true] at closed
  have here {i lib : Nat} (named : J.libAt i = some lib) := by
    have lt : i < J.pair.new.listing.rows.size := by
      simp only [Join.libAt] at named
      split at named
      · rename_i row; exact (Array.getElem?_eq_some_iff.mp row).1
      · cases named
    have := List.all_eq_true.mp closed.2 i (List.mem_range.mpr lt)
    simp only [named, Bool.and_eq_true] at this
    exact this
  refine ⟨fun i b ins outs lib us ts k t w _ named branch known at_ _ settled counted => ?_, replies,
    fun i ins lib sem _ named _ no => ?_, builtins, curve, costs⟩
  · obtain ⟨g, sig, branch⟩ := Option.bind_eq_some_iff.mp branch
    have all := (here named).2
    simp only [sig, Option.map_some, Option.all_some, List.all_eq_true] at all
    have := all (us, b) (List.mem_zipIdx_iff_getElem?.mpr branch) k (List.mem_range.mpr (by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rwa [HairyCairoSpec.Refine.mapM_length known] at lt))
    simp [settled, counted closed.1] at this
  · simp [(here named).1] at no

/-! ## Values of declared types -/

variable {J : Join} {D : Std.HashMap Nat Ty} {R : RunContext}

private theorem ty_fits {t : Nat} {ty : Ty} (h : J.ty D t = some ty) :
    ∃ s, J.shapes[t]? = some s ∧ ty.fits s = true ∧ (s = .prices → ty = .prices) := by
  simp only [Join.ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, -, s, shape, h⟩ := h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    refine ⟨s, shape, ok.1.1, ?_⟩
    rintro rfl
    have := ok.2
    cases ty <;> first | rfl | (simp [tabled] at this)
  · cases h

private theorem tys_cons {t : Nat} {ts : List Nat} {ss : List Ty} (h : J.tys D (t :: ts) = some ss) :
    ∃ s rest, J.ty D t = some s ∧ J.tys D ts = some rest ∧ ss = s :: rest := by
  simp only [Join.tys, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨s, a, rest, b, rfl⟩ := h
  exact ⟨s, rest, a, b, rfl⟩

private theorem tys_of {t : Nat} {ts : List Nat} {s : Ty} {ss : List Ty} (h : J.ty D t = some s)
    (rest : J.tys D ts = some ss) : J.tys D (t :: ts) = some (s :: ss) := by
  simp only [Join.tys] at rest ⊢
  simp [h, rest]

/-- Good values fit the shapes of their types. -/
theorem goods_fit : ∀ {ts : List Nat} {us : List Ty} {ss : List Shape} {ws : List Value}, J.tys D ts = some us →
    J.shapesOf ts = some ss → Ty.Goods R us ws → AllFit ss ws
  | [], us, ss, ws, a, b, good => by
    cases (show us = [] by simpa [Join.tys] using a.symm)
    cases (show ss = [] by simpa [Join.shapesOf] using b.symm)
    match ws, good with
    | [], _ => exact ⟨rfl, by simp⟩
  | t :: ts, us, ss, ws, a, b, good => by
    obtain ⟨u, us, one, more, rfl⟩ := tys_cons a
    simp only [Join.shapesOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at b
    obtain ⟨s, shape, ss, shapes, rfl⟩ := b
    obtain ⟨s', shape', fits, -⟩ := ty_fits one
    cases shape.symm.trans shape'
    match ws, good with
    | w :: ws, good =>
      have rest := goods_fit more shapes good.2
      refine ⟨by simp [rest.1], fun p mem => ?_⟩
      rcases List.mem_cons.mp (by simpa using mem) with rfl | mem
      · exact Ty.fits_sound fits good.1
      · exact rest.2 p mem

theorem goods_length : ∀ {us : List Ty} {ws : List Value}, Ty.Goods R us ws → ws.length = us.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [goods_length h.2]

/-- Values are good if each is. -/
private theorem goods_each : ∀ {us : List Ty} {ws : List Value}, ws.length = us.length →
    (∀ (k : Nat) (u : Ty) (w : Value), us[k]? = some u → ws[k]? = some w → u.Good R w) → Ty.Goods R us ws
  | [], [], _, _ => trivial
  | u :: us, w :: ws, len, h => ⟨h 0 u w rfl rfl, goods_each (by simpa using len) fun k u w a b =>
      h (k + 1) u w (by simpa using a) (by simpa using b)⟩
  | [], _ :: _, len, _ | _ :: _, [], len, _ => by cases len

private theorem goods_at : ∀ {us : List Ty} {ws : List Value} {k : Nat} {u : Ty} {w : Value}, Ty.Goods R us ws →
    us[k]? = some u → ws[k]? = some w → u.Good R w
  | _ :: _, _ :: _, 0, _, _, h, a, b => by cases a; cases b; exact h.1
  | _ :: _, _ :: _, k + 1, _, _, h, a, b => goods_at (k := k) h.2 (by simpa using a) (by simpa using b)

private theorem simple_sound (whole : Infer.Whole R) {t : Ty} {s : Shape} {v : Value} (h : simple t s = true)
    (fit : s.Fits v) : t.Good R v := by
  unfold simple at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, rfl, lt⟩ := fit
    exact Infer.good_between (by omega) (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, rfl, lt⟩ := fit
    exact Infer.good_between (by omega) (by omega)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Ty.free_sound whole.total h.1 ((fits_size fit).trans h.2.symm)

variable (J D R) in
/-- Every live variable holds a value of its type, with what its pointers lead to. -/
def Join.Kept (live : Refine.Env Nat) (V : Refine.Env Value) : Prop :=
  ∀ v t, live.find? v = some t → ∃ w u, V.find? v = some w ∧ J.ty D t = some u ∧ u.Good R w

private theorem kept_get {live : Refine.Env Nat} {V : Refine.Env Value} (h : J.Kept D R live V) :
    ∀ {args ts : List Nat}, live.get args = some ts →
      ∃ ws us, V.get args = some ws ∧ J.tys D ts = some us ∧ Ty.Goods R us ws
  | [], ts, eq => by
    cases (show ts = [] by simpa [Refine.Env.get] using eq.symm)
    exact ⟨[], [], rfl, rfl, trivial⟩
  | a :: args, ts, eq => by
    obtain ⟨t, rest, one, more, rfl⟩ := get_cons eq
    obtain ⟨w, u, a1, a2, good⟩ := h a t one
    obtain ⟨ws, us, b1, b2, goods⟩ := kept_get h more
    exact ⟨w :: ws, u :: us, get_of a1 b1, tys_of a2 b2, good, goods⟩

private theorem kept_set : ∀ {xs ts : List Nat} {ws : List Value} {us : List Ty} {live : Refine.Env Nat}
    {V : Refine.Env Value}, J.Kept D R live V → J.tys D ts = some us → Ty.Goods R us ws → xs.length = ts.length →
    J.Kept D R (live.setAll xs ts) (V.setAll xs ws)
  | [], [], ws, us, _, _, h, e, good, _ => by
    cases (show us = [] by simpa [Join.tys] using e.symm)
    match ws, good with
    | [], _ => exact h
  | x :: xs, t :: ts, ws, us, live, V, h, e, good, len => by
    obtain ⟨u, us, one, more, rfl⟩ := tys_cons e
    match ws, good with
    | w :: ws, good =>
      refine kept_set (xs := xs) ?_ more good.2 (by simpa using len)
      intro v t' look
      simp only [Refine.Env.find?_set] at look ⊢
      split at look
      · rename_i e; cases look; exact ⟨w, u, by simp [e], one, good.1⟩
      · rename_i e; simp only [e, ite_false]; exact h v t' look
  | [], _ :: _, _, _, _, _, _, _, _, len | _ :: _, [], _, _, _, _, _, _, _, len => by cases len

private theorem kept_sub {live have_ : Refine.Env Nat} {V : Refine.Env Value} (h : J.Kept D R have_ V)
    (sub : (live.all fun (v, t) => have_.find? v == some t) = true) : J.Kept D R live V := fun v t look => by
  have := List.all_eq_true.mp sub (v, t) (Refine.Env.mem_of_find? look)
  exact h v t (by simpa using this)

private theorem kept_drop {live : Refine.Env Nat} {V : Refine.Env Value} {args : List Nat} (h : J.Kept D R live V) :
    J.Kept D R (live.drop args) (V.drop args) := by
  intro v t look
  rw [Refine.Env.find?_drop] at look
  split at look
  · cases look
  · rename_i out
    obtain ⟨w, u, a, b⟩ := h v t look
    exact ⟨w, u, by simp only [Refine.Env.find?_drop, out]; exact a, b⟩

/-! ## The gas counter -/

variable (J) in
/-- Every live gas counter is a value of `Q`. -/
def Join.Metering (Q : Value → Prop) (live : Refine.Env Nat) (V : Refine.Env Value) : Prop :=
  ∀ v, J.Metered live v → ∃ w, V.find? v = some w ∧ Q w

variable (J) in
/-- The gas counters among these results are values of `Q`. -/
private def Cells (Q : Value → Prop) (ts : List Nat) (ws : List Value) : Prop :=
  ∀ (n t : Nat) (w : Value), ts[n]? = some t → J.shapes[t]? = some .gas → ws[n]? = some w → Q w

/-- The counter holds `g`, and with the amount of statement `i` that is at most `B`. -/
private def Within (R : RunContext) (φ : Array Owed) (B i g : Nat) (w : Value) : Prop :=
  ∃ c, w = [c] ∧ c.val = g ∧ g + Join.due R φ i ≤ B

private theorem metering_get {Q : Value → Prop} {live : Refine.Env Nat} {V : Refine.Env Value} (h : J.Metering Q live V) :
    ∀ {args ts : List Nat} {ws : List Value}, live.get args = some ts → V.get args = some ws → Cells J Q ts ws
  | [], ts, _, a, _ => by
    cases (show ts = [] by simpa [Refine.Env.get] using a.symm)
    intro n t w at_; simp at at_
  | x :: args, ts, ws, a, b => by
    obtain ⟨t, rest, one, more, rfl⟩ := get_cons a
    obtain ⟨w, others, two, last, rfl⟩ := get_cons b
    intro n t' w' at_ gas value
    cases n with
    | zero =>
      cases at_; cases value
      obtain ⟨w', look, q⟩ := h x ⟨t, one, gas⟩
      cases two.symm.trans look
      exact q
    | succ n => exact metering_get h more last n t' w' (by simpa using at_) gas (by simpa using value)

private theorem metering_set {Q : Value → Prop} : ∀ {xs ts : List Nat} {ws : List Value} {live : Refine.Env Nat}
    {V : Refine.Env Value}, J.Metering Q live V → Cells J Q ts ws → xs.length = ts.length → ws.length = ts.length →
    J.Metering Q (live.setAll xs ts) (V.setAll xs ws)
  | [], [], [], _, _, h, _, _, _ => h
  | x :: xs, t :: ts, w :: ws, live, V, h, cells, a, b => by
    refine metering_set (xs := xs) ?_ (fun n t w x y z => cells (n + 1) t w (by simpa using x) y (by simpa using z))
      (by simpa using a) (by simpa using b)
    rintro v ⟨t', look, gas⟩
    simp only [Refine.Env.find?_set] at look ⊢
    split at look
    · rename_i e; cases look; exact ⟨w, by simp [e], cells 0 t w rfl gas rfl⟩
    · rename_i e; simp only [e, ite_false]; exact h v ⟨t', look, gas⟩
  | [], _ :: _, _, _, _, _, _, len, _ | _ :: _, [], _, _, _, _, _, len, _ | _ :: _, _ :: _, [], _, _, _, _, _, len
  | [], [], _ :: _, _, _, _, _, _, len => by cases len

private theorem metering_sub {Q : Value → Prop} {live have_ : Refine.Env Nat} {V : Refine.Env Value}
    (h : J.Metering Q have_ V) (sub : (live.all fun (v, t) => have_.find? v == some t) = true) : J.Metering Q live V :=
  fun v met => h v (metered_sub sub met)

private theorem metering_drop {Q : Value → Prop} {live : Refine.Env Nat} {V : Refine.Env Value} {args : List Nat}
    (h : J.Metering Q live V) : J.Metering Q (live.drop args) (V.drop args) := by
  intro v met
  obtain ⟨w, look, q⟩ := h v (metered_drop met)
  obtain ⟨t, there, -⟩ := met
  rw [Refine.Env.find?_drop] at there
  split at there
  · cases there
  · rename_i out
    exact ⟨w, by simp only [Refine.Env.find?_drop, out]; exact look, q⟩

/-- An operation that takes the only counter leaves none among the other variables. -/
private theorem metering_none {Q : Value → Prop} {live : Refine.Env Nat} {V : Refine.Env Value} {args : List Nat}
    (one : J.counters (List.map (·.2) live) ≤ 1) (some_ : ∃ a ∈ args, J.Metered live a) :
    J.Metering Q (live.drop args) V := by
  intro v met
  obtain ⟨a, mem, is⟩ := some_
  have ne : a ≠ v := by
    rintro rfl
    obtain ⟨t, look, -⟩ := met
    rw [Refine.Env.find?_drop] at look
    split at look
    · cases look
    · rename_i out; exact out (by simpa using mem)
  have := count_two ne is (metered_drop met)
  omega

/-- The operands hold the pointer to the prices and the counter, if they take them. -/
private theorem carries_of {live : Refine.Env Nat} {V : Refine.Env Value} {g : Nat} (kept : J.Kept D R live V) :
    ∀ {args ts : List Nat} {ss : List Shape} {ws : List Value}, live.get args = some ts → V.get args = some ws →
      J.shapesOf ts = some ss → Cells J (fun w => ∃ c, w = [c] ∧ c.val = g) ts ws → Carries R g ss ws
  | [], ts, ss, _, a, _, c, _ => by
    cases (show ts = [] by simpa [Refine.Env.get] using a.symm)
    cases (show ss = [] by simpa [Join.shapesOf] using c.symm)
    trivial
  | x :: args, ts, ss, ws, a, b, c, cells => by
    obtain ⟨t, rest, one, more, rfl⟩ := get_cons a
    obtain ⟨w, others, two, last, rfl⟩ := get_cons b
    obtain ⟨s, ss, shape, shapes, rfl⟩ := shapesOf_cons c
    refine ⟨⟨?_, ?_⟩, carries_of kept more last shapes fun n t w x y z =>
      cells (n + 1) t w (by simpa using x) y (by simpa using z)⟩
    · rintro rfl
      obtain ⟨w', u, look, known, good⟩ := kept x t one
      cases two.symm.trans look
      obtain ⟨s', shape', -, table⟩ := ty_fits known
      cases shape.symm.trans shape'
      cases table rfl
      exact good
    · rintro rfl
      exact cells 0 t w rfl shape rfl

private theorem banked_covers (banked : J.banked = true) {i : Nat} {x : Join.Typing} (at_ : J.typing[i]? = some (some x))
    (lt : i < J.pair.new.listing.rows.size) : J.covers J.reserve i = true := by
  simp only [Join.banked, Bool.and_eq_true] at banked
  have := List.all_eq_true.mp banked.2 i (List.mem_range.mpr lt)
  simpa only [at_] using this

/-! ## One operation -/

variable {F : AirFns} {arrived : Nat → List Value → Prop} {performed : Nat → Nat → List Value → List Value → Prop}

/-- The recorded fact of an append, from the raw relation. -/
private theorem raw_stored {lib site b : Nat} {sem : ExecSem} {ins outs : List Value}
    (raw : J.raw lib site = some sem) (rel : (sem R).rel b ins outs)
    (append : (J.code.libfuncs.lookup lib).any (·.generic == "array_append") = true) : AppendStored R.heap ins := by
  simp only [Join.raw, append, ite_true, Option.map_eq_some_iff] at raw
  obtain ⟨_, -, rfl⟩ := raw
  exact rel.2

/-- **Good operands satisfy the precondition.** -/
private theorem operands_ok (left : J.Supplied D R F arrived performed) {i lib : Nat} {sem : ExecSem} {g : Signature}
    {ss : List Ty} {ins : List Value} (named : J.libAt i = some lib) (raw : J.raw lib i = some sem)
    (sig : J.signature[lib]? = some g) (known : J.tys D g.params = some ss) (good : Ty.Goods R ss ins)
    (at_ : arrived i ins) : (sem R).pre ins := by
  cases ready : J.prepared D lib i with
  | false => exact left.operands i ins lib sem at_ named raw ready
  | true =>
    simp only [Join.prepared, sig, Option.bind_eq_bind, Option.bind_some, known] at ready
    split at ready
    · rename_i k ss' impl same
      cases same
      have split : k ≠ .wordWitness := by rintro rfl; simp [Infer.ready, Infer.readyRare] at ready
      exact (raw_strict (R := R) (b := 0) (outs := []) raw impl split).1.mpr (Infer.ready_sound ready good left.costs)
    · cases ready

/-- **The results of an operation on good operands are good.** -/
private theorem results_ok (whole : Infer.Whole R) (left : J.Supplied D R F arrived performed) {i lib b : Nat}
    {sem : ExecSem} {g : Signature} {us : List Nat} {ss ts : List Ty} {ins outs : List Value}
    (named : J.libAt i = some lib) (raw : J.raw lib i = some sem) (sig : J.signature[lib]? = some g)
    (known : J.tys D g.params = some ss) (branch : g.results[b]? = some us) (declared : J.tys D us = some ts)
    (len : outs.length = ts.length) (good : Ty.Goods R ss ins) (pre : (sem R).pre ins) (rel : (sem R).rel b ins outs)
    (did : performed i b ins outs)
    (counter : J.banked = true → Cells J (fun w => ∃ c, w = [c] ∧ c.val < 2 ^ 128) us outs) : Ty.Goods R ts outs := by
  have result : J.signature[lib]? >>= (·.results[b]?) = some us := by simp [sig, branch]
  refine goods_each len fun k t w type value => ?_
  cases settled : J.settled D lib i b k with
  | false =>
    cases banked : J.banked && J.counted D lib b k with
    | false =>
      refine left.results i b ins outs lib us ts k t w did named result declared type value settled fun h => ?_
      simpa [h] using banked
    | true =>
      simp only [Bool.and_eq_true] at banked
      have is := banked.2
      simp only [Join.counted, result, Option.bind_eq_bind, Option.bind_some] at is
      split at is
      · rename_i u name
        split at is
        · rename_i ty shape known
          cases (mapM_at declared k name).symm.trans type |>.symm.trans known
          exact simple_sound whole is (counter banked.1 k u w name shape value)
        · cases is
      · cases is
  | true =>
    simp only [Join.settled, result, Option.bind_eq_bind, Option.bind_some, declared] at settled
    split at settled
    · rename_i tss ts' answer same
      cases same
      simp only [Join.answers, sig, known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_left'] at answer
      obtain ⟨op, impl, answer⟩ := answer
      have split : op ≠ .wordWitness := by rintro rfl; simp [Infer.infer, Infer.inferRare] at answer
      have strict := raw_strict (R := R) (b := b) (ins := ins) (outs := outs) raw impl split
      obtain ⟨vs, at_, fine⟩ := Infer.infer_sound (F := F) whole answer good (strict.1.mp pre) (strict.2 rel)
        (raw_stored raw rel) (left.builtins i b ins outs lib op did named impl) left.curve
      rw [at_] at settled
      dsimp only at settled
      split at settled
      · rename_i u t' inferred type'
        cases type.symm.trans type'
        exact Ty.le_sound whole.total settled (goods_at fine inferred value)
      · cases settled
    · cases settled

/-! ## A run -/

variable (J D) in
/-- What the check of the declarations gives for a statement of the run. -/
private theorem typable_op (known : J.typable D = true) {i lib site : Nat} {args : List Nat}
    {brs : List (Nat × List Nat)} {g : Signature} {x : Join.Typing} (at_ : J.typing[i]? = some (some x))
    (row : J.pair.new.listing.rows[i]? = some (.op lib site args brs)) (sig : J.signature[lib]? = some g) :
    (∃ ss, J.tys D g.params = some ss) ∧ ∀ us ∈ g.results, ∃ ts, J.tys D us = some ts := by
  simp only [Join.typable, Bool.and_eq_true] at known
  have := List.all_eq_true.mp known.2 i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp row).1)
  simp only [at_, row, sig, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at this
  exact this

private theorem typable_func (known : J.typable D = true) {f : SFunc} (mem : f ∈ J.code.funcs) :
    (∃ ss, J.tys D (f.params.map (·.2)) = some ss) ∧ ∃ ts, J.tys D f.rets = some ts := by
  simp only [Join.typable, Bool.and_eq_true] at known
  simpa only [Bool.and_eq_true, Option.isSome_iff_exists] using List.all_eq_true.mp known.1 f mem

/-- The variables of a function at its entry. -/
private theorem kept_entry (ok : Checked J J.typing) {f : SFunc} {k : Nat} (inside : J.code.funcs[k]? = some f)
    {ss : List Ty} {args : List Value} (known : J.tys D (f.params.map (·.2)) = some ss) (good : Ty.Goods R ss args) :
    ∃ live, J.typing[f.entry]? = some (some (k, live)) ∧
      J.Kept D R live (Refine.Env.ofList (f.params.map (·.1)) args) ∧ J.counters (List.map (·.2) live) ≤ 1 ∧
      ∀ {Q : Value → Prop}, Cells J Q (f.params.map (·.2)) args →
        J.Metering Q live (Refine.Env.ofList (f.params.map (·.1)) args) := by
  have begins := ok.starts
  simp only [Join.starts, Bool.and_eq_true] at begins
  have begins := List.all_eq_true.mp begins.2 (f, k) (List.mem_zipIdx_iff_getElem?.mpr inside)
  simp only [Bool.and_eq_true] at begins
  obtain ⟨live, at_, sub, one⟩ := lands_to begins.1.1.1
  have nil : J.Kept D R [] [] := fun v ty look => by cases look
  have len : args.length = (f.params.map (·.2)).length :=
    (goods_length good).trans (HairyCairoSpec.Refine.mapM_length known)
  refine ⟨live, at_, kept_sub (kept_set nil known good (by simp)) sub, one, fun {Q} cells => ?_⟩
  have none : J.Metering Q [] [] := fun v ⟨_, look, _⟩ => by cases look
  exact metering_sub (metering_set none cells (by simp) len) sub

/-- A function without a gas counter among its parameters returns none. -/
private theorem unmetered (ok : Checked J J.typing) {f : SFunc} {k : Nat} (inside : J.code.funcs[k]? = some f)
    (no : ¬ ∃ t ∈ f.params.map (·.2), J.shapes[t]? = some .gas) : ¬ ∃ t ∈ f.rets, J.shapes[t]? = some .gas := by
  have begins := ok.starts
  simp only [Join.starts, Bool.and_eq_true] at begins
  have begins := List.all_eq_true.mp begins.2 (f, k) (List.mem_zipIdx_iff_getElem?.mpr inside)
  simp only [Bool.and_eq_true, beq_iff_eq] at begins
  exact counters_zero.mp (begins.2 ▸ counters_zero.mpr no)

/-- The counter during a call and after it. -/
private theorem call_account (banked : J.banked = true) {i fn : Nat} {live : Refine.Env Nat} {V : Refine.Env Value}
    {f : SFunc} {ps args xs : List Nat} {vals : List Value} {B g : Nat} (at_ : J.typing[i]? = some (some (fn, live)))
    (row : J.pair.new.listing.rows[i]? = some (.call f.entry ps args xs))
    (params : live.get args = some (f.params.map (·.2))) (get : V.get args = some vals)
    (one : J.counters (List.map (·.2) live) ≤ 1) (held : J.Metering (Within R J.reserve B i g) live V)
    (quiet : (¬ ∃ t ∈ f.params.map (·.2), J.shapes[t]? = some .gas) → ¬ ∃ t ∈ f.rets, J.shapes[t]? = some .gas) :
    Cells J (Within R J.reserve (B - Join.due R J.reserve (i + 1)) f.entry g) (f.params.map (·.2)) vals ∧
      ∀ {rets : List Value} {g' : Nat},
        Cells J (fun w => ∃ c, w = [c] ∧ c.val = g' ∧ g' ≤ B - Join.due R J.reserve (i + 1)) f.rets rets →
        ∃ c, J.Metering (Within R J.reserve B (i + 1) c) (live.drop args) (V.drop args) ∧
          Cells J (Within R J.reserve B (i + 1) c) f.rets rets := by
  have covers := banked_covers banked at_ (Array.getElem?_eq_some_iff.mp row).1
  simp only [Join.covers, row] at covers
  have le := Owed.worth_le (π := Join.pricesOf R) covers
  rw [Owed.worth_add] at le
  change Join.due R J.reserve f.entry + Join.due R J.reserve (i + 1) ≤ Join.due R J.reserve i at le
  refine ⟨fun n t w x y z => ?_, fun {rets g'} back => ?_⟩
  · obtain ⟨c, eq, is, most⟩ := metering_get held params get n t w x y z
    exact ⟨c, eq, is, by omega⟩
  · by_cases gas : ∃ t ∈ f.params.map (·.2), J.shapes[t]? = some .gas
    · have some_ := metered_get params gas
      have most : g + Join.due R J.reserve i ≤ B := by
        obtain ⟨a, -, met⟩ := some_
        obtain ⟨_, -, _, -, -, most⟩ := held a met
        exact most
      refine ⟨g', metering_none one some_, fun n t w x y z => ?_⟩
      obtain ⟨c, eq, is, low⟩ := back n t w x y z
      exact ⟨c, eq, is, by omega⟩
    · refine ⟨g, metering_drop fun v met => ?_, fun n t w x y _ => (quiet gas ⟨t, List.mem_of_getElem? x, y⟩).elim⟩
      obtain ⟨w, look, c, eq, is, most⟩ := held v met
      exact ⟨w, look, c, eq, is, by omega⟩

/-- A silent move leaves the counter alone. -/
private theorem skip_account (banked : J.banked = true) {i fn to B g : Nat} {live : Refine.Env Nat} {V : Refine.Env Value}
    (at_ : J.typing[i]? = some (some (fn, live))) (row : J.pair.new.listing.rows[i]? = some (.skip to))
    (held : J.Metering (Within R J.reserve B i g) live V) : J.Metering (Within R J.reserve B to g) live V := by
  have covers := banked_covers banked at_ (Array.getElem?_eq_some_iff.mp row).1
  simp only [Join.covers, row] at covers
  have le : Join.due R J.reserve to ≤ Join.due R J.reserve i := Owed.worth_le covers
  intro v met
  obtain ⟨w, look, c, eq, is, most⟩ := held v met
  exact ⟨w, look, c, eq, is, by omega⟩

/-- The function that a call enters. -/
private theorem callee_at {entry : Nat} {ps : List Nat} {f : SFunc}
    (found : J.code.funcs.find? (fun f => f.entry == entry && f.params.map (·.1) == ps) = some f) :
    f.entry = entry ∧ f.params.map (·.1) = ps ∧ ∃ k : Nat, J.code.funcs[k]? = some f := by
  have is := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at is
  exact ⟨is.1, is.2, List.getElem?_of_mem (List.mem_of_find?_eq_some found)⟩

variable (J performed) in
/-- An invocation of the run, with results of its declared types. -/
private def Fine (x : Join.Entry) : Prop :=
  performed x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
    ∀ lib ts, J.libAt x.1 = some lib → J.gives lib x.2.1 = some ts → AllFit ts x.2.2.2

/-- An operation of the run on good variables: it satisfies its precondition, and the variables stay good. -/
private theorem operation_kept (ok : Checked J J.typing) (known : J.typable D = true) (whole : Infer.Whole R)
    (left : J.Supplied D R F arrived performed) {i lib fn : Nat} {live : Refine.Env Nat} {V : Refine.Env Value}
    {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} {ins : List Value}
    (at_ : J.typing[i]? = some (some (fn, live))) (row : J.pair.new.listing.rows[i]? = some (.op lib i args brs))
    (raw : J.raw lib i = some sem) (kept : J.Kept D R live V) (get : V.get args = some ins) :
    (arrived i ins → (sem R).pre ins) ∧ ∀ {b t : Nat} {xs : List Nat} {outs : List Value} {B : Nat}, (sem R).pre ins →
      (sem R).rel b ins outs → performed i b ins outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      J.counters (List.map (·.2) live) ≤ 1 → B < 2 ^ 128 →
      (J.banked = true → ∃ g, J.Metering (Within R J.reserve B i g) live V) →
      Fine J performed (i, b, ins, outs) ∧ ∃ live', J.typing[t]? = some (some (fn, live')) ∧
        J.Kept D R live' ((V.drop args).setAll xs outs) ∧ J.counters (List.map (·.2) live') ≤ 1 ∧
        (J.banked = true → ∃ g, J.Metering (Within R J.reserve B t g) live' ((V.drop args).setAll xs outs)) := by
  have lt := (Array.getElem?_eq_some_iff.mp row).1
  have named : J.libAt i = some lib := by simp [Join.libAt, row]
  have typed := ok.types i lt
  simp only [Join.types, at_, row] at typed
  split at typed
  · rename_i g sig
    simp only [Bool.and_eq_true, beq_iff_eq] at typed
    obtain ⟨⟨⟨-, params⟩, width⟩, each⟩ := typed
    obtain ⟨⟨ss, takes⟩, all⟩ := typable_op J D known at_ row sig
    obtain ⟨ws, us, a1, a2, good⟩ := kept_get kept params
    cases a1.symm.trans get
    cases a2.symm.trans takes
    refine ⟨operands_ok left named raw sig takes good, fun {b t xs outs B} pre rel did target len one small meter => ?_⟩
    have bound : b < g.results.length := by
      have := (List.getElem?_eq_some_iff.mp target).1
      omega
    have branch := List.getElem?_eq_getElem bound
    obtain ⟨ts, gives⟩ := all _ (List.getElem_mem bound)
    have edge := List.all_eq_true.mp each ((t, xs), g.results[b]) (List.mem_of_getElem? (i := b) (by
      simp [List.getElem?_zip_eq_some, target, branch]))
    simp only [Bool.and_eq_true, beq_iff_eq] at edge
    have size : outs.length = ts.length := by
      rw [len, edge.1]; exact (HairyCairoSpec.Refine.mapM_length gives).symm
    obtain ⟨live', at', sub, one'⟩ := lands_to edge.2
    -- What happens to the counter.
    have joins := ok.joins i lt
    simp only [Join.joins, at_, row, Option.isNone_iff_eq_none] at joins
    obtain ⟨d, k, shapes, g', tss, decl, impl, takesS, sig', allS, join⟩ := refusal_none joins
    cases sig.symm.trans sig'
    have takesS' : J.shapesOf g.params = some shapes := by simpa [Join.takes, sig] using takesS
    obtain ⟨tsS, shaped, atS⟩ := mapM_some allS branch
    have givesS : J.gives lib b = some tsS := by simp [Join.gives, sig, branch, shaped]
    have fit := goods_fit takes takesS' good
    have account (banked : J.banked = true) : ∃ c, J.Metering (Within R J.reserve B t c) (live.drop args) (V.drop args) ∧
        Cells J (Within R J.reserve B t c) g.results[b] outs := by
      obtain ⟨c, held⟩ := meter banked
      have cells := metering_get held params get
      have carry := carries_of kept params get takesS' fun n t w x y z =>
        let ⟨e, eq, is, _⟩ := cells n t w x y z
        ⟨e, eq, is⟩
      obtain ⟨c', made, source, le, quiet⟩ := gas_step row (banked_covers banked at_ lt) target decl join atS
        (fun split => (raw_strict raw impl split).2 rel) fit carry left.costs
        fun call => left.replies i b ins outs lib shapes tsS did named call takesS givesS
      by_cases gas : .gas ∈ shapes
      · have some_ := metered_get params ((gas_types takesS').mp gas)
        have most : c + Join.due R J.reserve i ≤ B := by
          obtain ⟨a, -, met⟩ := some_
          obtain ⟨_, -, _, -, -, most⟩ := held a met
          exact most
        refine ⟨c', metering_none one some_, fun n t' w x y z => ?_⟩
        obtain ⟨e, eq, is⟩ := made ((mapM_at shaped n x).trans y) z
        exact ⟨e, eq, is, by omega⟩
      · refine ⟨c, metering_drop fun v met => ?_, fun n t' w x y _ =>
          (gas (source (List.mem_of_getElem? ((mapM_at shaped n x).trans y)))).elim⟩
        obtain ⟨w, look, e, eq, is, most⟩ := held v met
        exact ⟨w, look, e, eq, is, by have := quiet gas; omega⟩
    have goods := results_ok whole left named raw sig takes branch gives size good pre rel did fun banked => by
      obtain ⟨_, -, cells⟩ := account banked
      intro n t w a b c
      obtain ⟨c, eq, is, le⟩ := cells n t w a b c
      exact ⟨c, eq, by omega⟩
    refine ⟨⟨did, fun lib' shapes named' shaped => ?_⟩, live', at',
      kept_sub (kept_set (kept_drop kept) gives goods edge.1) sub, one', fun banked => ?_⟩
    · cases named.symm.trans named'
      simp only [Join.gives, sig, Option.bind_eq_bind, Option.bind_some] at shaped
      rw [branch] at shaped
      exact goods_fit gives shaped goods
    · obtain ⟨c, rest, cells⟩ := account banked
      exact ⟨c, metering_sub (metering_set rest cells edge.1 (len.trans edge.1)) sub⟩
  · cases typed

/-- **Along a run every result has its declared type, and so do the values that come back.** The last part says
that the counter that comes back is at most `B`, if the counter and the amount at the start are. -/
private theorem run_fine (ok : Checked J J.typing) (known : J.typable D = true) (whole : Infer.Whole R)
    (left : J.Supplied D R F arrived performed) (brought : Brought arrived performed) {i : Nat}
    {V : Refine.Env Value} {vs : List Value} {L : List Join.Entry}
    (run : V1.Host.Traced (watched arrived performed J.program) Join.all R i V vs L) :
    ∀ {fn : Nat} {live : Refine.Env Nat} {f : SFunc} {B : Nat}, J.typing[i]? = some (some (fn, live)) →
      J.code.funcs[fn]? = some f → J.Kept D R live V → J.counters (List.map (·.2) live) ≤ 1 → B < 2 ^ 128 →
      (J.banked = true → ∃ g, J.Metering (Within R J.reserve B i g) live V) →
      (∀ x ∈ L, Fine J performed x) ∧ (∃ ts, J.tys D f.rets = some ts ∧ Ty.Goods R ts vs) ∧
        (J.banked = true → ∃ g, Cells J (fun w => ∃ c, w = [c] ∧ c.val = g ∧ g ≤ B) f.rets vs) := by
  induction run with
  | @ret i V args vs stmt get =>
    intro fn live f B at_ fun_ kept one small meter
    have row := program_ret ok.rows (watched_ret stmt)
    have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
    simp only [Join.types, at_, row, fun_, Option.any_some, beq_iff_eq] at typed
    obtain ⟨ws, us, a, b, good⟩ := kept_get kept typed
    cases a.symm.trans get
    refine ⟨by simp, ⟨us, b, good⟩, fun banked => ?_⟩
    obtain ⟨g, held⟩ := meter banked
    refine ⟨g, fun n t w x y z => ?_⟩
    obtain ⟨c, eq, is, most⟩ := metering_get held typed get n t w x y z
    exact ⟨c, eq, is, by omega⟩
  | @invoke i V sem args brs b vals outs t xs vs L stmt get pre rel target len tail ih =>
    intro fn live f B at_ fun_ kept one small meter
    obtain ⟨sem, inner, rfl⟩ := watched_invoke stmt
    have pre := brought.pre pre rel
    rcases program_invoke (R := R) ok.rows inner with ⟨lib, row, raw⟩ | ⟨to, row, rfl, rfl, silent, -⟩
    · obtain ⟨fine, live', at', kept', one', meter'⟩ :=
        (operation_kept ok known whole left at_ row raw kept get).2 pre rel.1 rel.2 target len one small meter
      obtain ⟨rest, out⟩ := ih at' fun_ kept' one' small meter'
      refine ⟨fun x mem => ?_, out⟩
      simp only [Join.all, Option.isSome_some, ite_true, List.singleton_append, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact fine
      · exact rest x mem
    · obtain ⟨rfl, rfl⟩ := silent _ _ _ rel.1
      cases target
      have still : (V.drop []).setAll [] [] = V := by simp [Refine.Env.drop, Refine.Env.setAll]
      have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
      simp only [Join.types, at_, row] at typed
      obtain ⟨live', at', sub, one'⟩ := lands_to typed
      obtain ⟨rest, out⟩ := ih at' fun_ (kept_sub (still.symm ▸ kept) sub) one' small fun banked =>
        let ⟨g, held⟩ := meter banked
        ⟨g, still.symm ▸ metering_sub (skip_account banked at_ row held) sub⟩
      refine ⟨fun x mem => ?_, out⟩
      simp only [Join.all, Option.isSome_some, ite_true, List.singleton_append, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨rel.2, fun lib ts named => by simp [Join.libAt, row] at named⟩
      · exact rest x mem
  | @call i V entry ps args xs vals rets vs L₁ L₂ stmt get first len rest ih₁ ih₂ =>
    intro fn live f B at_ fun_ kept one small meter
    have row := program_call ok.rows (watched_call stmt)
    have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
    simp only [Join.types, at_, row] at typed
    split at typed
    · rename_i callee found
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨params, width⟩, next⟩ := typed
      obtain ⟨rfl, rfl, k, inside⟩ := callee_at found
      obtain ⟨ws, us, a1, a2, good⟩ := kept_get kept params
      cases a1.symm.trans get
      obtain ⟨live₁, at₁, kept₁, one₁, enter⟩ := kept_entry ok inside a2 good
      obtain ⟨fine₁, ⟨ts, known₁, good₁⟩, back⟩ := ih₁ (B := B - Join.due R J.reserve (i + 1)) at₁ inside kept₁ one₁
        (by omega) fun banked =>
          let ⟨g, held⟩ := meter banked
          ⟨g, enter (call_account banked at_ row params get one held (unmetered ok inside)).1⟩
      obtain ⟨live₂, at₂, sub₂, one₂⟩ := lands_to next
      obtain ⟨fine₂, out⟩ := ih₂ at₂ fun_ (kept_sub (kept_set (kept_drop kept) known₁ good₁ width) sub₂) one₂ small
        fun banked => by
          obtain ⟨g, held⟩ := meter banked
          obtain ⟨g', cells⟩ := back banked
          obtain ⟨c, others, results⟩ := (call_account banked at_ row params get one held (unmetered ok inside)).2 cells
          exact ⟨c, metering_sub (metering_set others results width (len.trans width)) sub₂⟩
      exact ⟨fun x mem => (List.mem_append.mp mem).elim (fine₁ x) (fine₂ x), out⟩
    · cases typed

/-- **No operation of the run breaks its precondition.** -/
private theorem never_broken (ok : Checked J J.typing) (known : J.typable D = true) (whole : Infer.Whole R)
    (left : J.Supplied D R F arrived performed) (brought : Brought arrived performed) {i : Nat}
    {V : Refine.Env Value} (bad : IllTyped (watched arrived performed J.program) R i V) :
    ∀ {fn : Nat} {live : Refine.Env Nat} {B : Nat}, J.typing[i]? = some (some (fn, live)) → J.Kept D R live V →
      J.counters (List.map (·.2) live) ≤ 1 → B < 2 ^ 128 →
      (J.banked = true → ∃ g, J.Metering (Within R J.reserve B i g) live V) → False := by
  induction bad with
  | @here i V sem args brs vals stmt get no =>
    intro fn live B at_ kept _ _ _
    obtain ⟨sem, inner, rfl⟩ := watched_invoke stmt
    have reached : arrived i vals := Classical.byContradiction fun h => no (.inr h)
    refine no (.inl ?_)
    rcases program_invoke (R := R) ok.rows inner with ⟨lib, row, raw⟩ | ⟨to, row, rfl, rfl, -, fine⟩
    · exact (operation_kept ok known whole left at_ row raw kept get).1 reached
    · cases (show vals = [] by simpa [Refine.Env.get] using get.symm)
      exact fine
  | @invoke i V sem args brs b vals outs t xs stmt get pre rel target len tail ih =>
    intro fn live B at_ kept one small meter
    obtain ⟨sem, inner, rfl⟩ := watched_invoke stmt
    have pre := brought.pre pre rel
    rcases program_invoke (R := R) ok.rows inner with ⟨lib, row, raw⟩ | ⟨to, row, rfl, rfl, silent, -⟩
    · obtain ⟨-, live', at', kept', one', meter'⟩ :=
        (operation_kept ok known whole left at_ row raw kept get).2 pre rel.1 rel.2 target len one small meter
      exact ih at' kept' one' small meter'
    · obtain ⟨rfl, rfl⟩ := silent _ _ _ rel.1
      cases target
      have still : (V.drop []).setAll [] [] = V := by simp [Refine.Env.drop, Refine.Env.setAll]
      have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
      simp only [Join.types, at_, row] at typed
      obtain ⟨live', at', sub, one'⟩ := lands_to typed
      exact ih at' (kept_sub (still.symm ▸ kept) sub) one' small fun banked =>
        let ⟨g, held⟩ := meter banked
        ⟨g, still.symm ▸ metering_sub (skip_account banked at_ row held) sub⟩
  | @callIn i V entry ps args xs vals stmt get inner ih =>
    intro fn live B at_ kept one small meter
    have row := program_call ok.rows (watched_call stmt)
    have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
    simp only [Join.types, at_, row] at typed
    split at typed
    · rename_i callee found
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨rfl, rfl, k, inside⟩ := callee_at found
      have params := typed.1.1
      obtain ⟨ws, us, a1, a2, good⟩ := kept_get kept params
      cases a1.symm.trans get
      obtain ⟨live₁, at₁, kept₁, one₁, enter⟩ := kept_entry ok inside a2 good
      exact ih (B := B - Join.due R J.reserve (i + 1)) at₁ kept₁ one₁ (by omega) fun banked =>
        let ⟨g, held⟩ := meter banked
        ⟨g, enter (call_account banked at_ row params get one held (unmetered ok inside)).1⟩
    · cases typed
  | @callRet i V entry ps args xs vals rets stmt get first len rest ih =>
    intro fn live B at_ kept one small meter
    have row := program_call ok.rows (watched_call stmt)
    have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
    simp only [Join.types, at_, row] at typed
    split at typed
    · rename_i callee found
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨params, width⟩, next⟩ := typed
      obtain ⟨rfl, rfl, k, inside⟩ := callee_at found
      obtain ⟨ws, us, a1, a2, good⟩ := kept_get kept params
      cases a1.symm.trans get
      obtain ⟨live₁, at₁, kept₁, one₁, enter⟩ := kept_entry ok inside a2 good
      obtain ⟨L, traced⟩ := V1.Host.traced_of_returns (g := Join.all) first
      obtain ⟨-, ⟨ts, known₁, good₁⟩, back⟩ := run_fine ok known whole left brought traced
        (B := B - Join.due R J.reserve (i + 1)) at₁ inside kept₁ one₁ (by omega) fun banked =>
          let ⟨g, held⟩ := meter banked
          ⟨g, enter (call_account banked at_ row params get one held (unmetered ok inside)).1⟩
      obtain ⟨live₂, at₂, sub₂, one₂⟩ := lands_to next
      refine ih at₂ (kept_sub (kept_set (kept_drop kept) known₁ good₁ width) sub₂) one₂ small fun banked => ?_
      obtain ⟨g, held⟩ := meter banked
      obtain ⟨g', cells⟩ := back banked
      obtain ⟨c, others, results⟩ := (call_account banked at_ row params get one held (unmetered ok inside)).2 cells
      exact ⟨c, metering_sub (metering_set others results width (len.trans width)) sub₂⟩
    · cases typed

/-- The log of a run without the places where it is performed. -/
private theorem traced_plain (brought : Brought arrived performed) {P : Nat → Option PStmt} {i : Nat}
    {V : Refine.Env Value} {vs : List Value} {L : List Join.Entry}
    (run : V1.Host.Traced (watched arrived performed P) Join.all R i V vs L) :
    V1.Host.Traced P Join.all R i V vs L := by
  induction run with
  | ret stmt get => exact .ret (watched_ret stmt) get
  | invoke stmt get pre rel target len _ ih =>
    obtain ⟨sem, inner, rfl⟩ := watched_invoke stmt
    exact .invoke inner get (brought.pre pre rel) rel.1 target len ih
  | call stmt get _ len _ ih₁ ih₂ => exact .call (watched_call stmt) get ih₁ len ih₂

/-! ## The statement -/

open V1 (Casm Cert Arrived Performed)
open HairyCairoSpec.Casm (Memory Registers Loaded RunS)

/-- What the join needs to know about the host and about dictionaries, for the invocations `L` of a run. -/
structure Join.Hosted (J : Join) (R : RunContext) (refund : Nat → List Val → Nat)
    (e : EndToEnd.Env Request Reply) (L : List Join.Entry) : Prop where
  /-- What a squash pays back depends on its operands alone (`Join.Honest.refunds`). -/
  refunds : ∀ x ∈ L, ∀ lib ss ts, J.libAt x.1 = some lib → J.pair.decl lib = some .squash →
    J.takes lib = some ss → J.gives lib x.2.1 = some ts →
    gasIn ts x.2.2.2 = gasIn ss x.2.2.1 + refund lib (readings ss x.2.2.1)
  /-- The records of the system calls hold the replies of the host `e`, in the order of the run
  (`starknet_os.syscall_io`, `starknet_os.syscall_gas`). -/
  host : EndToEnd.Follows e [] (asks (J.marks R.heap L))

/-- What a run of one entry point can show, for a meaning `F` of the hash builtins, the memory `R` of the run, what
squashes pay back, how results are read, and the call. -/
abbrev Join.Showing := AirFns → RunContext → (Nat → List Val → Nat) → (List Val → Ending) → Input Val → Shown → Prop

/-- **Every accepted run of the CASM `c` from an entry point shows something in `Q`.** The premises are those of
`JoinedTyped` about one run. What it shows are the raw invocations `L` that it performs, read as `Join.marks`, and
the cells that it returns. -/
def Join.EveryRun (J : Join) (D : Std.HashMap Nat Ty) (c : Casm) (cert : Cert) (k : V1.Report) (Q : Join.Showing) : Prop :=
  ∀ (f : SFunc) (entry j : Nat) (ss ts : List Shape) (us : List Ty) (args : List Value),
    (f, some entry) ∈ J.code.funcs.zip cert.entries →
    J.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)) →
    J.shapesOf (f.params.map (·.2)) = some ss → J.shapesOf f.rets = some ts →
    J.tys D (f.params.map (·.2)) = some us →
    J.code.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
  ∀ (mem : Memory) (base : Nat) (s t : Registers) (N : Nat) (enabled : Bool),
    let live := (V1.annotOf J.code c cert J.md k.envs).Live mem enabled base s.fp
    let R : RunContext := ⟨mem, base + c.bytecode.toList.length⟩
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    Ty.Goods R us args → gasIn ss args < 2 ^ 127 →
    Loaded mem base c.bytecode.toList → base + c.bytecode.size + 2 ^ 32 < 2 ^ 64 →
    (∀ a, (mem a).isSome) → FieldMemory R.heap →
    s.pc = base + entry → s.ap = s.fp →
    RefExpr.eval mem s (paramCells args.flatten.length) = some args.flatten →
    RunS mem live N s t → (V1.annotOf J.code c cert J.md k.envs).RetPc base t.pc → t.fp = s.fp →
    (∀ m u, RunS mem live m s u → u.ap < 2 ^ 64) →
    Ranged J.code c cert J.md k f mem base enabled s t N →
  ∀ (F : AirFns), J.Supplied D R F (Arrived J.code c cert J.md k mem enabled base s)
      (Performed J.code c cert J.md k mem enabled base s) →
    ∃ vs L, V1.Host.Traced J.program Join.all R f.entry V vs L ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧
      (∀ x ∈ L, Performed J.code c cert J.md k mem enabled base s x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      ∀ (refund : Nat → List Val → Nat) (e : EndToEnd.Env Request Reply) (decode : List Val → Ending),
        J.Hosted R refund e L →
        Q F R refund decode (Join.input ss j args e) (J.marks R.heap L, ⟨decode (readings ts vs), gasIn ts vs⟩)

theorem Join.EveryRun.mono {J : Join} {D : Std.HashMap Nat Ty} {c : Casm} {cert : Cert} {k : V1.Report}
    {Q Q' : Join.Showing} (h : J.EveryRun D c cert k Q)
    (sub : ∀ F R refund decode i y, Q F R refund decode i y → Q' F R refund decode i y) : J.EveryRun D c cert k Q' := by
  intro f entry j ss ts us args a b c' d e g mem base s t N enabled live R V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 F h15
  obtain ⟨vs, L, traced, out, done, all⟩ :=
    h f entry j ss ts us args a b c' d e g mem base s t N enabled h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 F h15
  exact ⟨vs, L, traced, out, done, fun refund e decode hosted => sub _ _ _ _ _ _ (all refund e decode hosted)⟩

/-- The old program on contents, in the memory `R` of a run. -/
abbrev Join.original (J : Join) (F : AirFns) (R : RunContext) (refund : Nat → List Val → Nat)
    (decode : List Val → Ending) : Level HairyCairoSpec.Simulation.Listing {i // Join.Every i} :=
  level (model (J.others F R refund) J.pair.decl) decode Join.Every (J.pair.old.tariff.price (Join.pricesOf R))

/-- The new program on contents, in the memory `R` of a run. -/
abbrev Join.optimized (J : Join) (F : AirFns) (R : RunContext) (refund : Nat → List Val → Nat)
    (decode : List Val → Ending) : Level HairyCairoSpec.Simulation.Listing {i // Join.Every i} :=
  level (model (J.others F R refund) J.pair.decl) decode Join.Every (J.pair.new.tariff.price (Join.pricesOf R))

/-- **The CASM `c` does what the old Sierra program does, for no more gas**, in every accepted run from an entry
point, up to where the old program lacks gas. This is the conclusion of `JoinedTyped` for one pair of programs. -/
def Join.Replaces (J : Join) (D : Std.HashMap Nat Ty) (c : Casm) (cert : Cert) (k : V1.Report) : Prop :=
  J.EveryRun D c cert k fun F R refund decode i y => ∀ σ : Starved, Lossless σ i.host →
    ∃ x, (J.original F R refund decode).runs J.pair.old.listing ⟨i, trivial⟩ x ∧ Upto σ x (y.1, some y.2)

/-- What a run brings with it: memory is total and indexed by field elements, the curve builtin gives points of the curve,
and the runner gave a table of small prices. -/
structure Sane (F : AirFns) (R : RunContext) : Prop where
  /-- Memory. -/
  whole : Infer.Whole R
  /-- The curve builtin. -/
  curve : Infer.Curved F
  /-- The prices. -/
  costs : HairyCairoSpec.Trust.BuiltinCosts R

/-- **`Joined` without the alternative of an ill-typed run and without a premise about all types.**

The premises about the programs and the run are those of `Joined`, with these changes. The table `D` has the
declared types that the program uses (`Join.typable`; `tyTable` computes one). The arguments are values of
their types with what their pointers lead to (`Ty.Good`, which `goods_of_fit` gives for an entry point whose
arguments are numbers and arrays of field elements), and the caller gives less than `2^127` gas. For the
operations that the rules of `Improve/Infer.lean` do not cover, the run has to supply the types
(`Join.Supplied`). -/
def JoinedTyped : Prop :=
  ∀ (J : Join) (D : Std.HashMap Nat Ty) (r : Summary) (c : Casm) (cert : Cert) (k : V1.Report),
    improves J.pair = .ok r → J.ok = true → J.shapes = shapeTable J.code → J.typable D = true →
    V1.check J.code c cert J.md = .ok k → cert.complete = true →
    J.Replaces D c cert k

/-- Arguments, results and replies have the form that the declarations promise. A run on contents alone need not have
it, and each accepted run of the CASM has. -/
structure Join.Genuine (J : Join) (decode : List Val → Ending) (i : Input Val) (y : Shown) : Prop where
  /-- The arguments and the results fit the types of the function that was called. -/
  typed : ∃ f ∈ J.code.funcs, J.pair.new.listing.funcs[i.entry]? = some (f.entry, f.params.map (·.1)) ∧
    ∃ ss ts args vs, J.shapesOf (f.params.map (·.2)) = some ss ∧ J.shapesOf f.rets = some ts ∧ AllFit ss args ∧
      AllFit ts vs ∧ i.args = readings ss args ∧ y.2.ending = decode (readings ts vs)
  /-- Each reply is one of the libfunc whose selector the request has, and its results fit the declared types. -/
  replied : ∀ e ∈ asks y.1, ∃ H lib op b ts outs, J.call lib = some op ∧ e.request.selector = Felt.ofInt op.selector ∧
    J.gives lib b = some ts ∧ AllFit (ts.drop 2) outs ∧ e.response.answer = Join.answer H (ts.drop 2) b (readings (ts.drop 2) outs)

theorem Join.marks_replied {J : Join} {H : Heap} {L : List Join.Entry}
    (typed : ∀ x ∈ L, ∀ lib ts, J.libAt x.1 = some lib → J.gives lib x.2.1 = some ts → AllFit ts x.2.2.2) :
    ∀ e ∈ asks (J.marks H L), ∃ H lib op b ts outs, J.call lib = some op ∧ e.request.selector = Felt.ofInt op.selector ∧
      J.gives lib b = some ts ∧ AllFit (ts.drop 2) outs ∧
      e.response.answer = Join.answer H (ts.drop 2) b (readings (ts.drop 2) outs) := by
  rintro ⟨q, r⟩ mem
  obtain ⟨x, here, inside⟩ := List.mem_flatMap.mp (mem_asks.mp mem)
  unfold Join.shown at inside
  simp only [Option.bind_eq_bind] at inside
  cases found : J.libAt x.1 with
  | none => simp [found] at inside
  | some lib =>
    cases decl : J.pair.decl lib with
    | none => simp [found, decl] at inside
    | some d =>
      cases d with
      | syscall w =>
        cases a : J.takes lib with
        | none => simp [found, decl, a] at inside
        | some ss =>
          cases b : J.gives lib x.2.1 with
          | none => simp [found, decl, a, b] at inside
          | some ts =>
            cases c : J.request H lib (readings ss x.2.2.1) with
            | none => simp [found, decl, a, b, c] at inside
            | some p =>
              simp only [found, decl, a, b, c, Option.bind_some, Option.pure_def, Option.getD_some, List.mem_singleton,
                Mark.ask.injEq] at inside
              obtain ⟨rfl, rfl⟩ := inside
              have fit := typed x here lib ts found b
              cases name : J.call lib with
              | none => simp [Join.request, name] at c
              | some op =>
                have selector : p.1 = Felt.ofInt op.selector := by
                  simp only [Join.request, name, a, Option.bind_eq_bind, Option.bind_some] at c
                  split at c
                  · cases c; rfl
                  · cases c
                refine ⟨H, lib, op, x.2.1, ts, x.2.2.2.drop 2, name, selector, b, ⟨by simp [fit.1], fun q mem => fit.2 q ?_⟩, ?_⟩
                · rw [List.zip, ← List.drop_zipWith] at mem; exact List.mem_of_mem_drop mem
                · simp only [readings, List.drop_zipWith]
      | known op => cases op <;> simp [found, decl] at inside <;> split at inside <;> simp at inside
      | _ => simp [found, decl] at inside

/-- `joined_run`, and what the run shows is `Genuine`. -/
theorem joined_run_genuine {J : Join} {D : Std.HashMap Nat Ty} {c : Casm} {cert : Cert} {k : V1.Report} (ok : J.ok = true)
    (known : J.typable D = true) (checked_ : V1.check J.code c cert J.md = .ok k)
    (complete : cert.complete = true) : J.EveryRun D c cert k fun F R refund decode i y => (Sane F R ∧
      (J.optimized F R refund decode).real.possible J.pair.new.listing ⟨i, trivial⟩ y) ∧ J.Genuine decode i y := by
  intro f entry j ss ts us args member named
    takes gives types sizes mem base s t N enabled live R V good given loaded small total field pc ap params run
    final fp bound ranged F left
  have rc := ranged.elim (fun ⟨segment, steps, air, tail⟩ => V1.check_rc checked_ complete segment member loaded
    small total pc ap run final fp bound steps air tail) id
  have whole : Infer.Whole R := ⟨total, field⟩
  have well := checked ok
  have mem_ := (List.of_mem_zip member).1
  obtain ⟨n, inside⟩ := List.getElem?_of_mem mem_
  obtain ⟨vars, at_, kept, one, enter⟩ := kept_entry well inside types good
  have fit := goods_fit types takes good
  have meter (banked : J.banked = true) :
      ∃ g, J.Metering (Within R J.reserve (2 ^ 128 - 1) f.entry g) vars V := by
    refine ⟨gasIn ss args, enter fun n t w x y z => ?_⟩
    have at_ := (mapM_at takes n x).trans y
    obtain ⟨c, eq, is⟩ := carries_cell (carry_self (R := R) fit (entry_prices well mem_ named takes)
      (counters_shapes takes ▸ entry_counters well inside)) at_ z
    simp only [Join.banked, Bool.and_eq_true] at banked
    have := Owed.worth_small (R := R) (List.all_eq_true.mp banked.1 f mem_) left.costs
    exact ⟨c, eq, is, by simp only [Join.due]; omega⟩
  rcases V1.check_sound_performed checked_ complete member sizes loaded (by omega) total pc ap params run final fp
      bound rc with ⟨vs, ret, out, -⟩ | bad
  · obtain ⟨L, traced⟩ := V1.Host.traced_of_returns (g := Join.all) ret
    obtain ⟨fine, ⟨us', known', results⟩, -⟩ := run_fine well known whole left V1.brought traced at_ inside kept one
      (B := 2 ^ 128 - 1) (by decide) meter
    have plain := traced_plain V1.brought traced
    refine ⟨vs, L, plain, out, fun x mem => (fine x mem).1, fun refund e decode hosted => ?_⟩
    have honest : J.Honest R F refund e L :=
      ⟨fun x mem => (fine x mem).2, fun x mem lib op named impl =>
        left.builtins _ _ _ _ lib op (fine x mem).1 named impl, left.costs, hosted.refunds, hosted.host⟩
    have new := J.lifts ok R F refund e f j ss ts args vs L decode mem_ named takes gives
      fit field plain honest
    exact ⟨⟨⟨whole, left.curve, left.costs⟩, (Level.finished _).mpr new⟩,
      ⟨f, mem_, named, ss, ts, args, vs, takes, gives, fit, goods_fit known' gives results, rfl, rfl⟩,
      Join.marks_replied honest.typed⟩
  · exact (never_broken well known whole left V1.brought bad at_ kept one (B := 2 ^ 128 - 1) (by decide) meter).elim

/-- **Every accepted run of the CASM is a run of the new program on contents**, and it never applies an operation to
operands outside its precondition. -/
theorem joined_run {J : Join} {D : Std.HashMap Nat Ty} {c : Casm} {cert : Cert} {k : V1.Report} (ok : J.ok = true)
    (known : J.typable D = true) (checked_ : V1.check J.code c cert J.md = .ok k)
    (complete : cert.complete = true) : J.EveryRun D c cert k fun F R refund decode i y => Sane F R ∧
      (J.optimized F R refund decode).real.possible J.pair.new.listing ⟨i, trivial⟩ y :=
  (joined_run_genuine ok known checked_ complete).mono fun _ _ _ _ _ _ both => both.1

/-- **The CASM of an accepted new program does what the old Sierra program does, for no more gas.** -/
theorem joined_typed : JoinedTyped := by
  intro J D r c cert k improved ok _ known checked complete
  refine (joined_run ok known checked complete).mono fun F R refund decode i y new σ lossless => ?_
  exact (improves_sound improved (J.others_shaped F R refund) (Join.pricesOf R) decode Join.Every
    σ).1.reflect ⟨i, trivial⟩ lossless _ ((Level.finished _).mp new.2)

/-! ## Arguments of an entry point -/

/-- **Arguments of simple types that fit are good**, so `JoinedTyped` asks no more of them than `Joined`. -/
theorem goods_of_fit (whole : Infer.Whole R) : ∀ {us : List Ty} {ss : List Shape} {args : List Value},
    us.length = ss.length → (us.zip ss).all (fun x => simple x.1 x.2) = true → AllFit ss args → Ty.Goods R us args
  | [], [], [], _, _, _ => trivial
  | u :: us, s :: ss, v :: vs, len, h, fit => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact ⟨simple_sound whole h.1 (fit.2 (s, v) (by simp)),
      goods_of_fit whole (by simpa using len) h.2 ⟨by simpa using fit.1, fun p mem => fit.2 p (by simp [mem])⟩⟩
  | [], _ :: _, _, len, _, _ | _ :: _, [], _, len, _, _ => by cases len
  | [], [], _ :: _, _, _, fit | _ :: _, _ :: _, [], _, _, fit => by cases fit.1

end HairyCairoChecker.Improve
