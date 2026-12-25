import HairyCairoChecker.SourceSierra.Entry
import HairyCairoChecker.SourceSierra.Stops

/-!
# The source-to-Sierra check

`check` takes the bytes of a Cairo file and a Sierra program. It reads the source with the reader of
the reference semantics, checks every shape of every entry, and returns a proof of `Validated`. So
an accepted program needs no trust in the search, in the cut points or in the roles of the
Sierra functions. A refusal says what was missing, and proves nothing about the program.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra
open HairyCairoChecker.V1.Target (isGas Input)

variable {cx : Context} {mode : Semantic.Mode} {f : SFunc} {d : Cairo.Decl} {e : Nat}

/-- A shape that passed. -/
def ShapeRight (cx : Context) (mode : Semantic.Mode) (f : SFunc) (d : Cairo.Decl) (e : Nat)
    (s : Shape) : Prop := ∃ args alts, ShapeCheck cx mode f d e s args alts

/-- Bounds for the search: steps on one path, and rounds for one shape. -/
structure Limits where
  /-- Steps on one path. -/
  steps : Nat := 20000
  /-- Rounds of the search for the cut points of one shape. -/
  points : Nat := 400

/-- The refusal at a result. A wrong compilation gives it, and also a right one that the search cannot
follow, so it does not claim a difference. -/
def unproved : String := "not proved that the Sierra result is the one of the source"

/-- Checks one shape. The flag of this check and of the next ones says that an ending is a panic. It proves
nothing, and only tells `acceptAt` that the exact policy cannot hold. -/
def checkShape (cx : Context) (mode : Semantic.Mode) (f : SFunc) (d : Cairo.Decl) (e : Nat)
    (lim : Limits) (T : Table cx) (s : Shape) :
    Except String { _T : Table cx × Bool // ShapeRight cx mode f d e s } :=
  match placed : fill cx.p [.var s.ints] [.var (s.ints + 1)] (f.params.map Prod.snd) (shapeArgs d s.vals) with
  | none => .error "the parameters do not match the source arguments"
  | some args =>
    if typed : ((Automatic.inputDomains cx.p f).any fun ts => argsOk (shapeFacts s) ts args) = true then
      match solve guess cx lim.steps lim.points T
          { ints := s.ints + 2, facts := shapeFacts s, pc := f.entry, names := f.params.map Prod.fst,
            params := args, fn := some (.fn e, s.vals), alts := [], purse := gasAt cx f } with
      | .error e => .error e
      | .ok r =>
        if ends : (r.alts.all fun a => (finish cx.P a.facts (resumeAt (outer d e s.vals) a.ending
            (some (.fn e, s.vals)))).any fun x => endingOk cx.p mode cx.metered cx.price f d a x) = true then
          .ok ⟨(r.table, r.alts.any fun a => a.ending.focus matches .stop _), args, r.alts,
            ⟨placed, typed, r.right, ends⟩⟩
        else .error unproved
    else .error "the arguments do not have the declared Sierra types"

/-- Checks several shapes. -/
def checkShapes (cx : Context) (mode : Semantic.Mode) (f : SFunc) (d : Cairo.Decl) (e : Nat)
    (lim : Limits) : Table cx → (ss : List Shape) →
    Except String { _T : Table cx × Bool // ∀ s ∈ ss, ShapeRight cx mode f d e s }
  | T, [] => .ok ⟨(T, false), nofun⟩
  | T, s :: ss => match checkShape cx mode f d e lim T s with
    | .error e => .error e
    | .ok r => match checkShapes cx mode f d e lim r.1.1 ss with
      | .error e => .error e
      | .ok q => .ok ⟨(q.1.1, r.1.2 || q.1.2), fun x m => (List.mem_cons.mp m).elim (fun h => h ▸ r.2) (q.2 x)⟩

/-- What the check of one entry gives. -/
structure EntryRight (cx : Context) (mode : Semantic.Mode) (table : List (Nat × Nat))
    (d : Cairo.Decl) (e : Nat) (f : SFunc) : Prop where
  /-- The Sierra function comes from the table. -/
  linked : ∃ k, table.lookup e = some k ∧ cx.p.funcs[k]? = some f
  /-- Its return type can be read. -/
  readable : readable cx.p mode f = true
  /-- Only a program with a gas counter has one in its signature. -/
  plain : cx.metered = true ∨
    ((f.rets ++ f.params.map Prod.snd).all fun t => !isGas cx.p t) = true
  /-- Every call is right. -/
  calls : ∀ i : Cairo.Invocation, i.entry = e → i.gas < 2 ^ 64 →
    Cairo.Ty.hasAll d.args i.args = true →
    Cairo.Ty.hasAll d.refs i.refs = true → ∀ rc, CallRight cx mode f d i rc

theorem hasAll_join {ts us : List Cairo.Ty} {vs ws : List Cairo.Val}
    (a : Cairo.Ty.hasAll ts vs = true) (b : Cairo.Ty.hasAll us ws = true) :
    Cairo.Ty.hasAll (ts ++ us) (vs ++ ws) = true := by rw [Cairo.Ty.hasAll_append a]; exact b

/-- The refusal of a result type that the policy cannot read. -/
def unreadable : String := "a result type that cannot be read"

/-- The refusal of a panic result whose value has an unknown type. -/
def undecoded : String := "a panic result with a value of a type that the typing gate does not read"

/-- The refusal of a type with the form of a panic result that is not one of the corelib. -/
def imitated : String := "a type with the form of a panic result, but not with its name"

/-- The result types without a reader. -/
def unreadableBy (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) : String :=
  if f.rets.any fun t => panicForm p t && !panics p t then imitated
  else if f.rets.any fun t => panics p t && (valueSize p mode f t).isNone then undecoded
  else unreadable

/-- Checks one entry. The reader keeps the values before the `ref` parameters and not the order in
the file, so an entry with both is refused. -/
def checkEntry (cx : Context) (mode : Semantic.Mode) (table : List (Nat × Nat)) (lim : Limits)
    (d : Cairo.Decl) (e : Nat) (known : cx.P[e]? = some d) (T : Table cx) :
    Except String { _T : Table cx × Bool // ∃ f, EntryRight cx mode table d e f } :=
  match l : table.lookup e with
  | none => .error "no Sierra function in the table"
  | some k => match g : cx.p.funcs[k]? with
    | none => .error "the table names an unknown Sierra function"
    | some f =>
      if ok : readable cx.p mode f = true ∧
          (cx.metered = true ∨
            ((f.rets ++ f.params.map Prod.snd).all fun t => !isGas cx.p t) = true) ∧
          Cairo.Ty.allFlat (d.args ++ d.refs) = true ∧
          (d.args.isEmpty || d.refs.isEmpty) = true then
        match checkShapes cx mode f d e lim T (shapesAll (d.args ++ d.refs) 0) with
        | .error e => .error e
        | .ok r => .ok ⟨r.1, f, ⟨k, l, g⟩, ok.1, ok.2.1, fun i h low ta tr rc => by
            subst h
            obtain ⟨s, m, _, vals, scope, w, _, holds, same⟩ := shapesAll_cover (d.args ++ d.refs) 0
              (fun _ => 0) (i.args ++ i.refs) ok.2.2.1 (hasAll_join ta tr)
            obtain ⟨args, alts, c⟩ := r.2 s m
            exact c.sound known low ta tr scope vals holds same rc⟩
      else .error (if readable cx.p mode f = false then unreadableBy cx.p mode f
        else if !(cx.metered ||
          (f.rets ++ f.params.map Prod.snd).all fun t => !isGas cx.p t) then "an entry with a gas counter"
        else if !Cairo.Ty.allFlat (d.args ++ d.refs) then "an array argument"
        else "value and `ref` parameters together, whose written order the reader does not keep")

/-- Checks the entries from position `e` on. -/
def checkEntries (cx : Context) (mode : Semantic.Mode) (table : List (Nat × Nat)) (lim : Limits) :
    Table cx → (ds : List (Cairo.Decl × Nat)) → (∀ x ∈ ds, cx.P[x.2]? = some x.1) →
    Except String { _b : Bool // ∀ x ∈ ds, x.1.entry = true → ∃ f, EntryRight cx mode table x.1 x.2 f }
  | _, [], _ => .ok ⟨false, nofun⟩
  | T, (d, e) :: ds, known =>
    if entry : d.entry = true then
      match checkEntry cx mode table lim d e (known _ (.head _)) T with
      | .error why => .error s!"function {e}: {why}"
      | .ok r => match checkEntries cx mode table lim r.1.1 ds fun x m => known x (.tail _ m) with
        | .error e => .error e
        | .ok ⟨b, q⟩ => .ok ⟨r.1.2 || b, fun x m h => (List.mem_cons.mp m).elim (fun h => h ▸ r.2) (q x · h)⟩
    else match checkEntries cx mode table lim T ds fun x m => known x (.tail _ m) with
      | .error e => .error e
      | .ok ⟨b, q⟩ => .ok ⟨b, fun x m h =>
          (List.mem_cons.mp m).elim (fun g => absurd (by rw [g] at h; exact h) entry) (q x · h)⟩

/-- An entry with sample arguments, and without gas. -/
def sampleCall (P : Cairo.Program) (mode : Cairo.Mode := .unmetered) : Option Cairo.Invocation :=
  P.zipIdx.findSome? fun x => match samples x.1.args, samples x.1.refs with
    | some args, some refs =>
      let i : Cairo.Invocation := { entry := x.2, args, refs }
      if P.admits mode i then some i else none
    | _, _ => none

/-- The metered domain. -/
theorem admits_metered {P : Cairo.Program} {i : Cairo.Invocation} (h : P.admits .metered i = true) :
    ∃ d, P[i.entry]? = some d ∧ d.entry = true ∧ Cairo.Ty.hasAll d.args i.args = true ∧
      Cairo.Ty.hasAll d.refs i.refs = true ∧ i.gas < 2 ^ 64 := by
  unfold Cairo.Program.admits at h
  split at h
  · next d known =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨d, known, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The unmetered domain. -/
theorem admits_iff {P : Cairo.Program} {i : Cairo.Invocation} :
    P.admits .unmetered i = true ↔ ∃ d, P[i.entry]? = some d ∧ d.entry = true ∧
      Cairo.Ty.hasAll d.args i.args = true ∧ Cairo.Ty.hasAll d.refs i.refs = true ∧ i.gas = 0 := by
  unfold Cairo.Program.admits
  split
  · next d h => simp only [h, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]; simp [and_assoc]
  · next h => simp only [h, Bool.false_eq_true, reduceCtorEq, false_and, exists_false]

/-- Without a gas counter it does not matter whether one would be left out. -/
theorem filter_plain {p : V1.Sierra} {l : List (Nat × List Felt)} (h : ∀ x ∈ l, isGas p x.1 = false) :
    l.filterMap (fun x => if Target.isRc p x.1 then none else some x.2) =
      l.filterMap (fun x => if Target.isRc p x.1 || isGas p x.1 then none else some x.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (.head _), Bool.or_false, ih fun x m => h x (.tail _ m)]

/-- What was checked for this program holds for the source in the claim. -/
theorem stops_straight {p : V1.Sierra} {md : Meta} {src : ByteArray} {table : List (Nat × Nat)}
    {P : Cairo.Program} {i : Input p} {e : Nat} (r : Cairo.read src = .ok P)
    (short : P.halts .unmetered = true → ∃ w, stops p md table w = true) (straight : Straight src)
    (linked : ∃ k, table.lookup e = some k ∧ p.funcs[k]? = some i.f) : Stops p md i := by
  obtain ⟨Q, q, halts⟩ := straight
  rw [r] at q; cases q
  obtain ⟨w, ok⟩ := short halts
  obtain ⟨k, look, found⟩ := linked
  exact stops_sound ok look found

/-- Decides the bound. It is not needed for a source with a loop or recursion. -/
def checkStops (p : V1.Sierra) (md : Meta) (table : List (Nat × Nat)) (P : Cairo.Program) :
    Except String (PLift (P.halts .unmetered = true → ∃ w, stops p md table w = true)) :=
  if halts : P.halts .unmetered = true then
    let w := costs p md
    if ok : stops p md table w = true then .ok ⟨fun _ => ⟨w, ok⟩⟩ else .error endless
  else .ok ⟨fun yes => absurd yes halts⟩

/-- From the entries to the claim. -/
theorem validated {p : V1.Sierra} {md : Meta} {src : ByteArray} {table : List (Nat × Nat)}
    {P : Cairo.Program} {roles : List (Nat × Role)} {cycles : List (Nat × Nat)} (r : Cairo.read src = .ok P)
    {i : Cairo.Invocation} (sampled : P.admits .unmetered i = true)
    (all : ∀ x ∈ P.zipIdx, x.1.entry = true →
      ∃ f, EntryRight ⟨p, md, P, roles, cycles, false, 0⟩ mode table x.1 x.2 f)
    (short : P.halts .unmetered = true → ∃ w, stops p md table w = true) :
    Validated p md mode src table := by
  refine ⟨⟨⟨⟨i, P, r, sampled⟩, 0, by decide⟩⟩, ?_⟩
  -- The Sierra call of each source call.
  have one : ∀ j : Call src, ∃ I : Input p, I.rc = j.2.1 ∧
      (∃ k, table.lookup j.1.1.entry = some k ∧ p.funcs[k]? = some I.f) ∧
      ((I.f.params.map Prod.snd).zip I.args).filterMap
        (fun x => if Target.isRc p x.1 then none else some x.2) =
          userArgs (declOf src j.1.1) j.1.1 ∧
      readable p mode I.f = true ∧
      ∀ (full : Prop) (H : Sierra.RunContext) (vs : List Sierra.Value),
        Refine.Returns (recorded full p md) H I.f.entry
          (Refine.Env.ofList (I.f.params.map Prod.fst) I.args) vs →
        vs.map List.length = Target.widths p I.f ∧
        ∃ o, (source src).possible src j o ∧ Reads full p mode I.f H.heap vs o := by
    rintro ⟨⟨i, Q, q, adm⟩, rc, small⟩
    rw [r] at q; cases q
    obtain ⟨d, known, entry, ta, tr, none⟩ := admits_iff.mp adm
    obtain ⟨f, linked, read, plain, calls⟩ := all (d, i.entry) (by
      rw [List.mem_zipIdx_iff_getElem?]; exact known) entry
    obtain ⟨args, placed, typed, runs⟩ := calls i rfl (by rw [none]; decide) ta tr rc
    have plain := plain.resolve_left nofun
    simp only [List.all_append, Bool.and_eq_true] at plain
    have decl : declOf src i = d := by simp only [declOf, r, known, Option.getD_some]
    obtain ⟨k, look, found⟩ := linked
    refine ⟨⟨f, List.mem_of_getElem? found, args, typed, rc, small,
        fun k t h => (fill_implicit placed k t h).1⟩, rfl,
      ⟨k, look, found⟩, ?_, read, fun full H vs run => ?_⟩
    · rw [decl]
      refine (filter_plain fun x m => ?_).trans (fill_user placed)
      have := List.all_eq_true.mp plain.2 x.1 (List.of_mem_zip m).1
      simpa using this
    · obtain ⟨sizes, x, g, behaves, none', reads⟩ := runs full H vs run
      obtain rfl := none' plain.1
      refine ⟨sizes, _, ⟨⟨x, 0⟩, ⟨rfl, P, r, rfl, behaves⟩, rfl⟩, ?_⟩
      dsimp only
      rw [decl]; exact reads
  exact ⟨⟨fun j => (one j).choose, fun j => (one j).choose_spec.2.1,
    fun j => (one j).choose_spec.1, fun j => (one j).choose_spec.2.2.1⟩,
    fun full j => (one j).choose_spec.2.2.2.2 full, fun j => (one j).choose_spec.2.2.2.1,
    fun straight j => stops_straight r short straight (one j).choose_spec.2.1⟩

/-- **The validator.** `table` is part of the claim. `roles` says for Sierra functions, by position,
what they stand for in the source, and is not trusted. The flag says that the program can panic, and
is not trusted either. -/
def check (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) (src : ByteArray)
    (table : List (Nat × Nat)) (roles : List (Nat × Role)) (lim : Limits := {}) :
    Except String { _b : Bool // Validated p md mode src table } :=
  match r : Cairo.read src with
  | .error _ => .error "the source reader refuses the file"
  | .ok P => match sampleCall P with
    | none => .error "no entry with a typed call"
    | some i =>
      if sampled : P.admits .unmetered i = true then
        let starts := roles.filterMap fun x => (p.funcs[x.1]?).map fun f => (f.entry, x.2)
        match checkEntries ⟨p, md, P, starts, cyclesOf p md, false, 0⟩ mode table lim ⟨[], nofun⟩
            P.zipIdx
            (fun x m => by rwa [List.mem_zipIdx_iff_getElem?] at m) with
        | .error e => .error e
        | .ok ⟨b, all⟩ => (checkStops p md table P).map fun ⟨short⟩ => ⟨b, validated r sampled all short⟩
      else .error "no entry with a typed call"

/-! ## With a gas counter -/

/-- **The gas that one gas site takes at most**: the greatest amount of a `withdraw_gas` statement, and at
least 1. -/
def priceOf (p : V1.Sierra) (md : Meta) : Nat :=
  (List.range p.stmts.size).foldl (init := 1) fun n i => match sourceAt p md i with
    | some (.withdrawGas k, _, _) => max n k
    | _ => n

/-- `validated` for a program with a gas counter. -/
theorem validated_metered {p : V1.Sierra} {md : Meta} {src : ByteArray} {table : List (Nat × Nat)}
    {price : Nat}
    {P : Cairo.Program} {roles : List (Nat × Role)} {cycles : List (Nat × Nat)}
    (r : Cairo.read src = .ok P) {i : Cairo.Invocation} (sampled : P.admits .metered i = true)
    (empty : i.gas = 0) (all : ∀ x ∈ P.zipIdx, x.1.entry = true →
      ∃ f, EntryRight ⟨p, md, P, roles, cycles, true, price⟩ .family table x.1 x.2 f)
    (short : P.halts .unmetered = true → ∃ w, stops p md table w = true) :
    ValidatedMetered p md src price table := by
  refine ⟨⟨⟨⟨i, P, r, sampled⟩, 0, by decide⟩, empty⟩, ?_⟩
  have one : ∀ j : MeteredCall src, ∃ I : Input p, I.rc = j.2.1 ∧
      (∃ k, table.lookup j.1.1.entry = some k ∧ p.funcs[k]? = some I.f) ∧
      (∀ (k t : Nat), (I.f.params.map Prod.snd)[k]? = some t → Target.isRc p t = false →
        isGas p t = true → I.args[k]? = some [Felt.ofNat' j.1.1.gas]) ∧
      ((I.f.params.map Prod.snd).zip I.args).filterMap
        (fun x => if Target.isRc p x.1 || isGas p x.1 then none else some x.2) =
          userArgs (declOf src j.1.1) j.1.1 ∧
      readable p .family I.f = true ∧
      ∀ (full : Prop) (H : Sierra.RunContext) (vs : List Sierra.Value),
        Refine.Returns (recorded full p md) H I.f.entry
          (Refine.Env.ofList (I.f.params.map Prod.fst) I.args) vs →
        vs.map List.length = Target.widths p I.f ∧
        ∃ o, (sourceMetered src price).possible src j o ∧ Reads full p .family I.f H.heap vs o := by
    rintro ⟨⟨i, Q, q, adm⟩, rc, small⟩
    rw [r] at q; cases q
    obtain ⟨d, known, entry, ta, tr, low⟩ := admits_metered adm
    obtain ⟨f, linked, read, _, calls⟩ := all (d, i.entry) (by
      rw [List.mem_zipIdx_iff_getElem?]; exact known) entry
    obtain ⟨args, placed, typed, runs⟩ := calls i rfl low ta tr rc
    have decl : declOf src i = d := by simp only [declOf, r, known, Option.getD_some]
    obtain ⟨k, look, found⟩ := linked
    refine ⟨⟨f, List.mem_of_getElem? found, args, typed, rc, small,
      fun k t h => (fill_implicit placed k t h).1⟩, rfl, ⟨k, look, found⟩,
      fun k t h => (fill_implicit placed k t h).2, ?_, read, fun full H vs run => ?_⟩
    · rw [decl]; exact fill_user placed
    · obtain ⟨sizes, x, g, ends, _, reads⟩ := runs full H vs run
      refine ⟨sizes, _, ⟨rfl, P, r, x, g, ends, rfl⟩, ?_⟩
      dsimp only
      rw [decl]; exact reads
  exact ⟨⟨fun j => (one j).choose, fun j => (one j).choose_spec.2.1,
    fun j => (one j).choose_spec.1, fun j => (one j).choose_spec.2.2.1,
    fun j => (one j).choose_spec.2.2.2.1⟩, fun full j => (one j).choose_spec.2.2.2.2.2 full,
    fun j => (one j).choose_spec.2.2.2.2.1,
    fun straight j => stops_straight r short straight (one j).choose_spec.2.1⟩

/-- `check` for a program with a gas counter. -/
def checkMetered (p : V1.Sierra) (md : Meta) (src : ByteArray) (table : List (Nat × Nat))
    (roles : List (Nat × Role)) (lim : Limits := {}) :
    Except String (PLift (ValidatedMetered p md src (priceOf p md) table)) :=
  match r : Cairo.read src with
  | .error _ => .error "the source reader refuses the file"
  | .ok P => match sampleCall P .metered with
    | none => .error "no entry with a typed call"
    | some i =>
      if sampled : P.admits .metered i = true ∧ i.gas = 0 then
        let starts := roles.filterMap fun x => (p.funcs[x.1]?).map fun f => (f.entry, x.2)
        match checkEntries ⟨p, md, P, starts, cyclesOf p md, true, priceOf p md⟩ .family table lim ⟨[], nofun⟩
            P.zipIdx (fun x m => by rwa [List.mem_zipIdx_iff_getElem?] at m) with
        | .error e => .error e
        | .ok ⟨_, all⟩ => (checkStops p md table P).map fun ⟨short⟩ =>
            ⟨validated_metered r sampled.1 sampled.2 all short⟩
      else .error "no entry with a typed call"

/-- **An accepted check proves the claim about the bytes.** -/
theorem check_sound {p : V1.Sierra} {md : Meta} {mode : Semantic.Mode} {src : ByteArray}
    {table : List (Nat × Nat)} {roles : List (Nat × Role)} {lim : Limits}
    (h : (check p md mode src table roles lim).isOk = true) : Validated p md mode src table :=
  match check p md mode src table roles lim, h with
  | .ok ⟨_, v⟩, _ => v

end HairyCairoChecker.V1.SourceSierra
