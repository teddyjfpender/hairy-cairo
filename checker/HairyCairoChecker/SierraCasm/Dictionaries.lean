import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoSpec.Refine.DictRun
import HairyCairoSpec.Refine.Sized

/-! # Dictionaries of a certified program

`verify` runs the check of `HairyCairoSpec.Refine.DictFlow` on a certified
artifact. It starts at the functions that take one segment arena, return one,
and have no dictionary among their arguments and results (`entries`), and
follows branches and calls from there. Each `felt252_dict_new`,
`felt252_dict_entry_get`, `felt252_dict_entry_finalize` and
`felt252_dict_squash` of the program must be on the way (`sites`).

`run_sound` is what it gives. Take any halting machine run of such a function
from the backend theorem. It is a Sierra execution with some list of
invocations. Every such list, whoever picks it, has one arena argument `a` and
one arena result `q`. If the arena condition `Trust.ArenaCondition` holds of
the list, every read of every dictionary returned the last value the run wrote
to that key in that dictionary, or zero. `traced_sound` is the second half
alone, for any execution of the program in any memory.

`DictionaryRun.lean` decides the arena condition, and every other premise, on a
recorded run of the machine.

What it does not say.

* `ArenaCondition` is a premise. A run that breaks it exists (`Adversary.dict_read`).
* The other outcome is an execution in which some libfunc received inputs that
  its Sierra type rules out, as in `V1.check_sound`.
* It speaks of runs that start at `entries`. A caller that enters another
  function with a dictionary of its own gets nothing.
-/

namespace HairyCairoChecker.V1.Dictionaries

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.DictFlow
open HairyCairoSpec.Trust (ArenaCondition)

/-! ## The operation of a statement -/

/-- Selector and padding of each variant of an enum with these payload sizes. -/
def variants (sizes : List Nat) : List (Felt × Nat) :=
  let pad := fun n => sizes.foldl max 0 - n
  match sizes with
  | [] => []
  | [_] => [(0, 0)]
  | [a, b] => [(0, max a b - a), (1, max a b - b)]
  | _ => (List.range sizes.length).map fun k =>
      (Felt.ofInt (Sierra.longSelector sizes.length k), pad (sizes.getD k 0))

/-- The operation of a registry implementation. `shape` is the shape of the enum it builds, if any. -/
def opOf (shape : Shape) : Impl → Op
  | .dictNew => .new
  | .dictGet => .get
  | .dictFinalize => .finalize
  | .dictSquash => .squash
  | .storeTemp | .rename | .passthrough | .revokeAp => .move .keep
  | .storeLocal => .move .store
  | .structConstruct => .move .join
  | .structDeconstruct sizes => .move (.cut sizes)
  | .enumInit sel pad => .move (.inject (Felt.ofInt sel) pad shape)
  | .enumMatchOne _ => .move (.select [(0, 0)])
  | .enumMatch n a b => .move (.select [(0, n - a), (1, n - b)])
  | .enumMatchN n sizes _ => .move (.select ((List.range sizes.length).map fun k =>
      (Felt.ofInt (Sierra.longSelector sizes.length k), n - sizes.getD k 0)))
  | .enumV2 false sizes _ => .move (.select (variants sizes))
  | _ => .move .other

private theorem one_sound {n b : Nat} {vals outs : List Refine.Value}
    (h : (Sierra.enumMatchOne n).rel b vals outs) : (Move.select [(0, 0)]).Meaning b vals outs := by
  obtain ⟨rfl, xs, rfl, -, rfl⟩ := h
  exact ⟨0, 0, xs, rfl, rfl, by simp⟩

private theorem two_sound {n a c b : Nat} {vals outs : List Refine.Value}
    (h : (Sierra.enumMatch2 n a c).rel b vals outs) :
    (Move.select [(0, n - a), (1, n - c)]).Meaning b vals outs := by
  obtain ⟨sel, inner, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨0, _, inner, rfl, rfl, rfl⟩
  · exact ⟨1, _, inner, rfl, rfl, rfl⟩

private theorem many_sound {n b : Nat} {sizes : List Nat} {vals outs : List Refine.Value}
    (h : (Sierra.enumMatchN n sizes).rel b vals outs) :
    (Move.select ((List.range sizes.length).map fun k =>
      (Felt.ofInt (Sierra.longSelector sizes.length k), n - sizes.getD k 0))).Meaning b vals outs := by
  obtain ⟨sel, inner, rfl, lt, rfl, rfl⟩ := h
  exact ⟨_, _, inner, by simp [List.getElem?_range lt], rfl, rfl⟩

/-- The relation of every implementation means what its operation says. -/
theorem opOf_sound {shape : Shape} {impl : Impl} {ctx : Sierra.RunContext} {b : Nat} {vals outs : List Refine.Value}
    (h : (impl.sem ctx).rel b vals outs) : (opOf shape impl).Meaning ctx.heap b vals outs := by
  unfold opOf
  split
  · exact h
  · exact h
  · exact h
  · exact h
  · obtain ⟨-, v, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, v, rfl, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨-, rest⟩ := h; exact rest
  · obtain ⟨-, rest⟩ := h; exact rest
  · obtain ⟨-, rest⟩ := h; exact rest
  · obtain ⟨-, rest⟩ := h; exact rest
  · exact one_sound h
  · exact two_sound h
  · exact many_sound h
  · next sizes _ =>
    match sizes, h with
    | [], h => exact h.elim
    | [a], h => exact one_sound h
    | [a, c], h => exact two_sound h
    | a :: c :: d :: rest, h => exact many_sound h
  · trivial

/-! ## A proposed analysis -/

/-- The shapes of the types that hold tokens, from the declarations. Types are declared before use. -/
def shapes (p : Sierra) : List (Nat × Shape) :=
  p.types.foldl (init := []) fun known (id, d) =>
    let of := fun ty => (known.lookup ty).getD .plain
    let fields := (d.args.drop 1).filterMap typeArg
    let shape : Shape := match d.generic with
      | "SegmentArena" => .cell .arena
      | "Felt252Dict" => .cell .dict
      | "Felt252DictEntry" => .cell .entry
      | "Struct" => joinShape (fields.map fun ty => ((p.typeSize ty).getD 0, of ty))
      | "Enum" =>
        if fields.all fun ty => of ty == .plain then .plain else
          let sizes := fields.map fun ty => (p.typeSize ty).getD 0
          (fields.zip (variants sizes)).foldr (fun (ty, sel, pad) rest => .variant sel pad (of ty) rest) .plain
      | _ => .plain
    if shape == .plain then known else (id, shape) :: known

/-- The slots of a list of types. -/
def slotsOf (p : Sierra) (known : List (Nat × Shape)) (tys : List Nat) : List Slot :=
  tys.map fun ty => ((p.typeSize ty).getD 0, (known.lookup ty).getD .plain)

/-- The shape of the enum an `enum_init` builds. -/
def enumShape (p : Sierra) (known : List (Nat × Shape)) (i : Nat) : Shape :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) =>
    match (p.libfuncs.lookup lf).bind fun d => d.args.head? >>= typeArg with
    | some ty => (known.lookup ty).getD .plain
    | none => .plain
  | _ => .plain

/-- The operation of statement `i`. -/
def opAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (known : List (Nat × Shape)) (i : Nat) : Option Op :=
  (instAt p c cert md i).map fun (impl, _, _) => opOf (enumShape p known i) impl

/-- The Sierra program with the widths its code gives the outputs. -/
def program (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Nat → Option PStmt :=
  sizedProgram (meaning p md) (compAt p c cert md envs)

/-- Live slots and return slots per statement. -/
abbrev Claims := Array (Option (Refine.Env Slot × List Slot))

/-- The analysis that a table of claims stands for. -/
def flowOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (known : List (Nat × Shape)) (claims : Claims) : Plan where
  op := opAt p c cert md known
  widths := fun i => widthsOf (compAt p c cert md envs i)
  ctx := fun i => (claims[i]?.bind id).map (·.1)
  ret := fun i => ((claims[i]?.bind id).map (·.2)).getD []

/-- The claims that statement `i` makes about others, from the claim about it. -/
def successors (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (known : List (Nat × Shape)) (i : Nat) (live : Refine.Env Slot) (ret : List Slot) :
    List (Nat × Refine.Env Slot × List Slot) :=
  match program p c cert md envs i with
  | some (.invoke _ args brs) => Option.getD (do
      let ins ← Refine.Env.get live args
      let op ← opAt p c cert md known i
      let outs ← op.outs ins (widthsOf (compAt p c cert md envs i))
      return (outs.zip brs).map fun (sl, t, xs) => (t, Refine.Env.drop live args ++ xs.zip sl, ret)) []
  | some (.call entry ps args xs) => Option.getD (do
      let ins ← Refine.Env.get live args
      let f ← p.funcs.find? fun f => f.entry == entry
      let rets := slotsOf p known f.rets
      return [(entry, ps.zip ins, rets), (i + 1, Refine.Env.drop live args ++ xs.zip rets, ret)]) []
  | _ => []

/-- Follow the program from the pending claims. The first claim about a statement stays. -/
def follow (next : Nat → Refine.Env Slot → List Slot → List (Nat × Refine.Env Slot × List Slot)) :
    Nat → List (Nat × Refine.Env Slot × List Slot) → Claims → Claims
  | 0, _, claims => claims
  | _, [], claims => claims
  | fuel + 1, (i, live, ret) :: rest, claims =>
    if (claims[i]?.bind id).isSome || claims.size ≤ i then follow next fuel rest claims
    else follow next fuel (next i live ret ++ rest) (claims.setIfInBounds i (some (live, ret)))

/-- A function that takes one arena pointer and returns one, and no dictionary. -/
def entryOk (p : Sierra) (known : List (Nat × Shape)) (f : SFunc) : Bool :=
  arenaOnly (slotsOf p known (f.params.map (·.2))) && arenaOnly (slotsOf p known f.rets) &&
    match p.sizesOf (f.params.map (·.2)) with
    | .ok sizes => sizes == (slotsOf p known (f.params.map (·.2))).map Prod.fst
    | .error _ => false

/-- The functions a run may start from. -/
def entries (p : Sierra) : List SFunc := p.funcs.filter (entryOk p (shapes p))

/-- The analysis of an artifact, from its `entries`. -/
def propose (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Plan :=
  let known := shapes p
  let start := (entries p).map fun f =>
    (f.entry, (f.params.map (·.1)).zip (slotsOf p known (f.params.map (·.2))), slotsOf p known f.rets)
  flowOf p c cert md envs known
    (follow (successors p c cert md envs known) (8 * p.stmts.size + p.funcs.length + 1) start
      (Array.replicate p.stmts.size none))

/-- The dictionary statements, by their Sierra declarations. -/
def sites (p : Sierra) (md : Meta) : List Nat :=
  (List.range p.stmts.size).filter fun i =>
    match sourceAt p md i with
    | some (impl, _, _) => match opOf .plain impl with
      | .move _ => false
      | _ => true
    | none => false

/-- The checks on a proposed analysis. -/
def verifyFlow (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (F : Plan) : Bool :=
  ((List.range p.stmts.size).all fun i =>
    match F.ctx i, program p c cert md envs i with
    | some live, some st => F.stmtOk i live st
    | _, _ => true) &&
  ((entries p).all fun f =>
    F.lands ((f.params.map (·.1)).zip (slotsOf p (shapes p) (f.params.map (·.2)))) f.entry (F.ret f.entry) &&
      arenaOnly (F.ret f.entry)) &&
  (sites p md).all fun i => (F.ctx i).isSome

/-- **The check.** The program has dictionary statements, every one of them is
on a path from `entries`, and the analysis holds at every statement of those paths. -/
def verify (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  !(sites p md).isEmpty && cert.complete && verifyFlow p c cert md envs (propose p c cert md envs)

/-! ## Soundness -/

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}

theorem program_invoke {i : Nat} {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : program p c cert md envs i = some (.invoke sem args brs)) :
    ∃ sem', meaning p md i = some (.invoke sem' args brs) ∧
      sem = sizedSem (widthsOf (compAt p c cert md envs i)) sem' := by
  obtain ⟨st, hs, eq⟩ := Option.map_eq_some_iff.mp h
  cases st <;> cases eq
  exact ⟨_, hs, rfl⟩

private theorem flow_sound (known : List (Nat × Shape)) (claims : Claims) (H : Sierra.RunContext) :
    (flowOf p c cert md envs known claims).Sound (program p c cert md envs) H := by
  intro i sem args brs op hp hop b vals outs rel
  obtain ⟨sem', hm, rfl⟩ := program_invoke hp
  obtain ⟨⟨impl, as, bs⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hop
  cases hm.symm.trans (meaning_of_instAt hi)
  exact ⟨opOf_sound rel.1, rel.2⟩

private theorem program_bound {i : Nat} {st : PStmt} (h : program p c cert md envs i = some st) :
    i < p.stmts.size := by
  obtain ⟨st, hs, -⟩ := Option.map_eq_some_iff.mp h
  refine Nat.lt_of_not_le fun out => ?_
  simp [meaning, Array.getElem?_eq_none out] at hs

/-- The operation of each statement in the ledger of a run. -/
def ops (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Nat → Option Op := opAt p c cert md (shapes p)

/-- The annotated program behind a machine run, with the widths its code gives the outputs. -/
def annot (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Annot :=
  (annotOfF p c cert md envs (frmsOf p c cert md envs)).sized

theorem annot_live : (annot p c cert md envs).Live = (annotOf p c cert md envs).Live := Annot.sized_live _

theorem annot_retPc : (annot p c cert md envs).RetPc = (annotOf p c cert md envs).RetPc := Annot.sized_retPc _

/-- **What a machine run is.** A halting run of an accepted artifact is an execution of the program
in which each invocation says at which states of the run its arguments and results are read
(`Annot.seen`), or such an execution that breaks at an ill-typed invocation. -/
theorem run_seen {r : Report} {f : SFunc} {args : List Refine.Value} {mem : Memory} {base : Nat} {s₀ t : Registers}
    (accepted : check p c cert md = .ok r) (complete : cert.complete = true)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ enabled, (∃ vs, Returns ((annot p c cert md r.envs).seen mem enabled base s₀)
        ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten) ∨
      IllTyped ((annot p c cert md r.envs).seen mem enabled base s₀) ⟨mem, base + c.bytecode.toList.length⟩
        f.entry (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨e, hfe, hpc⟩ := run.entry
  obtain ⟨enabled, N, hrun, hap, hrc⟩ := run.trace
  obtain ⟨hk, hent⟩ := check_kernelC accepted complete
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc
  have hv := kernelC_valid hk
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) hf sizes run.params
  obtain ⟨fe, hfe', hoff⟩ := entry_frame hlen hentries hf
  refine ⟨enabled, ?_⟩
  rcases Annot.soundSeen (A := annot p c cert md r.envs) hv.sized
    run.loaded (by simpa [annot, Annot.sized, annotOfF, annotOf] using run.bound) run.total hentry hpc run.frame
    ⟨E, hE, hag⟩ hfe' hoff (by rw [annot_live]; exact hrun) (by rw [annot_retPc]; exact run.ret) run.fp
    (by rw [annot_live]; exact hap) (by rw [annot_live]; exact hrc) with ⟨vs, ret, stack, -⟩ | bad
  · exact .inl ⟨vs, ret, stack⟩
  · exact .inr bad

/-- **Every execution of a checked program, whoever found it.** `es` is any list of invocations with
which the program returns `vs`, in any memory. No machine run is a premise. The execution takes one
arena pointer `a` and returns one, `q`, and if the arena condition holds of `es`, every read of
every dictionary returned the last value `es` wrote to that key in that dictionary, or zero. -/
theorem traced_sound {f : SFunc} {args : List Refine.Value} {H : HairyCairoSpec.Sierra.RunContext}
    {vs : List Refine.Value} {es : List Call} (ok : verify p c cert md envs = true) (entry : f ∈ entries p)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (run : Traced (program p c cert md envs) H f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs es) :
    ∃ a q, toks (slotsOf p (shapes p) (f.params.map (·.2))) args = [(.arena, a)] ∧
      toks ((propose p c cert md envs).ret f.entry) vs = [(.arena, q)] ∧
      Fits ((propose p c cert md envs).ret f.entry) vs ∧
      (ArenaCondition (ops p c cert md) H.heap es a q → Consistent (ops p c cert md) H.heap es a q) := by
  simp only [verify, verifyFlow, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  obtain ⟨-, ⟨rows, starts⟩, -⟩ := ok
  obtain ⟨start, gives⟩ := starts f entry
  have good : (propose p c cert md envs).Ok (program p c cert md envs) := fun i live st hc hs => by
    have := rows i (program_bound hs)
    rw [hc, hs] at this
    exact this
  have shape : entryOk p (shapes p) f = true := (List.mem_filter.mp entry).2
  simp only [entryOk, Bool.and_eq_true] at shape
  obtain ⟨⟨takes, -⟩, widths⟩ := shape
  rw [sizes] at widths
  have fit : Fits (slotsOf p (shapes p) (f.params.map (·.2))) args :=
    fits_of_widths (Eq.symm (by simpa using widths))
  exact (propose p c cert md envs).consistent good (flow_sound _ _ _) run start (by simp [slotsOf]) fit takes gives

/-- **Every read of every dictionary of an accepted run.** The premises are those of the backend
theorem, and `ArenaCondition` for the last conclusion only. The run is an execution with some list
of invocations, or an ill-typed one. The conclusion holds for every list with which the program
returns in this memory, not only for one that the proof picks. -/
theorem run_sound {r : Report} {f : SFunc} {args : List Refine.Value} {mem : Memory} {base : Nat} {s₀ t : Registers}
    (accepted : check p c cert md = .ok r) (ok : verify p c cert md r.envs = true) (entry : f ∈ entries p)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ((∃ vs es, Traced (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) vs es ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten) ∨
      IllTyped (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args)) ∧
    ∀ vs es, Traced (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) vs es →
      ∃ a q, toks (slotsOf p (shapes p) (f.params.map (·.2))) args = [(.arena, a)] ∧
        toks ((propose p c cert md r.envs).ret f.entry) vs = [(.arena, q)] ∧
        (ArenaCondition (ops p c cert md) mem es a q → Consistent (ops p c cert md) mem es a q) := by
  have complete : cert.complete = true := by
    simp only [verify, Bool.and_eq_true] at ok
    exact ok.1.2
  refine ⟨?_, fun vs es traced => ?_⟩
  · obtain ⟨enabled, ⟨vs, ret, stack⟩ | bad⟩ := run_seen accepted complete sizes run
    · obtain ⟨es, traced⟩ := traced ret.unseen
      exact .inl ⟨vs, es, traced, stack⟩
    · exact .inr ((kernelC_strengthens (check_kernelC accepted complete).1).illTyped
        (IllTyped.unsized bad.unseen))
  · obtain ⟨a, q, ha, hq, -, all⟩ := traced_sound ok entry sizes traced
    exact ⟨a, q, ha, hq, all⟩

/-- The trust-policy contract that `run_sound` assumes (`tools/trust-policy.json`, default
off). It is a requirement on the caller. -/
inductive ArenaContractId where
  /-- The caller's arena check accepted the run, `HairyCairoSpec.Trust.ArenaCondition`. -/
  | validated
  deriving DecidableEq, Repr

/-- Public identifier of the contract, as `tools/trust-policy.json` declares it. -/
def ArenaContractId.label : ArenaContractId → String
  | .validated => "arena.validated"

end HairyCairoChecker.V1.Dictionaries
