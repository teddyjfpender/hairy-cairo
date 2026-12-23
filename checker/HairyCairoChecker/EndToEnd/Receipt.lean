import HairyCairoSpec.EndToEnd.Field
import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.SierraCasm.RcSound

/-!
# From an accepted artifact to the end-to-end claim

`Automatic.check` proves the results of runs that satisfy `Automatic.Run`. That predicate assumes
where a run goes, how far `ap` moves and that range checks hold at each use. Here these assumptions
are derived from an accepted run of the plain machine, at every placement:

* control flow and `ap` from `forward`, a check of the bytecode;
* range checks from `RangeRule`, the contract `air.range_check`, by `check_rc`;
* loaded cells, total memory and the frame from the public cells.

`Fit` lists the side conditions. The only one about an execution is `honest`: some accepted run
shows the expected cells. Every accepted run then shows the same cells.
-/

namespace HairyCairoChecker.EndToEnd

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd
open HairyCairoChecker HairyCairoChecker.V1

variable {I : Type} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- What the platform runs: the bytecode, and the entry points exactly as the compiler reports
them. A function without one is refused by the platform. -/
def artifact (c : V1.Casm) (cert : Cert) : Artifact :=
  ⟨c.bytecode.toList, cert.entries⟩

/-- How the verifier expects one invocation to use the checked program. The values may depend on
the range-check cursor. -/
structure Use where
  /-- The called function. -/
  function : SFunc
  /-- Its arguments in Sierra. -/
  args : Nat → List Sierra.Value
  /-- Its results in Sierra. -/
  result : Nat → List Sierra.Value
  /-- The control-flow table. -/
  bounds : Bounds
  /-- The bound on steps, with the last `ret`. -/
  fuel : Nat

/-- The conditions for one invocation of an accepted program. -/
structure Fit (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report) (e : Entry I)
    (i : I) (u : Use) : Prop where
  /-- The platform calls this function. -/
  paired : (u.function, some ((artifact c cert).offset (e.index i))) ∈ p.funcs.zip cert.entries
  /-- The arguments are in the domain of its signature. -/
  admitted : ∀ P, Automatic.Admissible p u.function (u.args P)
  /-- The platform passes the same cells. -/
  cells : ∀ P, (u.args P).flatten = (e.args i).map (Arg.cell P)
  /-- The results have the shape of the signature. -/
  shape : ∀ P, (Automatic.outputDomains p u.function).map (·.map (·.cells.length)) =
    some ((u.result P).map List.length)
  /-- The platform reads all of them. -/
  width : ∀ P, (u.result P).flatten.length = e.width i
  /-- The range-check pointer is where the signature puts it. -/
  pointer : e.pointer i = rcAbi p u.function
  /-- It never calls the word after its code, which the platform does not make public. -/
  tail : r.rcTail = false
  /-- The table covers the instructions of all statements, and no more than the code. -/
  size : u.bounds.size = pcOfCert cert p.stmts.size ∧ u.bounds.size ≤ c.bytecode.size
  /-- It lists exactly the certified returns. -/
  returns : ∀ o, o < u.bounds.size →
    Automatic.atReturn (annotOf p c cert md r.envs) (1 + o) = u.bounds.rets.contains o
  /-- The loader leaves enough stack. -/
  room : u.bounds.room ≤ e.room i
  /-- The control-flow check. -/
  flow : u.fuel < 2 ^ 64 ∧ forward u.bounds c.bytecode.toList u.fuel
    ((artifact c cert).offset (e.index i)) 0 = true
  /-- At every legal placement some accepted run shows the expected cells. -/
  honest : ∀ l : Placement, l.Legal c.bytecode.toList.length (e.args i).length (e.room i) →
    ∃ mem n t, Accepts (direct e) (artifact c cert) i l mem n t ∧
      (stackRef (e.width i)).eval mem t = some (u.result l.cursor).flatten

variable {e : Entry I} {i : I} {u : Use} {l : Placement} {mem : Memory} {n : Nat} {t : Registers}

private theorem live_iff (fit : Fit p c cert md r e i u) (x : Registers) :
    u.bounds.Inside l.base l.fp x ↔ (annotOf p c cert md r.envs).Live mem false l.base l.fp x := by
  have size : u.bounds.size =
      (annotOf p c cert md r.envs).pcOf (annotOf p c cert md r.envs).n := fit.size.1
  have marks : InRange l.base u.bounds.size x.pc →
      (x.pc - l.base ∈ u.bounds.rets ↔ (annotOf p c cert md r.envs).RetPc l.base x.pc) := by
    rintro ⟨lo, hi⟩
    have h := fit.returns (x.pc - l.base) (by omega)
    have moved : (annotOf p c cert md r.envs).RetPc 1 (1 + (x.pc - l.base)) ↔
        (annotOf p c cert md r.envs).RetPc l.base x.pc :=
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => by omega
    rw [← moved, ← Automatic.atReturn_iff, h, List.contains_iff_mem]
  constructor
  · rintro ⟨range, no⟩
    exact ⟨.inl (size ▸ range), fun h => no ⟨(marks range).mpr h.1, h.2⟩⟩
  · rintro ⟨range | ⟨off, -⟩, no⟩
    · have range : InRange l.base u.bounds.size x.pc := by rw [size]; exact range
      exact ⟨range, fun h => no ⟨(marks range).mp h.1, h.2⟩⟩
    · cases off

/-- **An accepted run satisfies the premises of the receipt.** The table of the certificate's
returns, `ap` and every range check follow from the public cells and `RangeRule`. -/
theorem backend (fit : Fit p c cert md r e i u) (accepted : Automatic.check p c cert md = .ok r)
    (segment : r.rcSegment = true) (small : c.bytecode.size < 2 ^ 32)
    (legal : l.Legal c.bytecode.toList.length (e.args i).length (e.room i))
    (acc : Accepts (direct e) (artifact c cert) i l mem n t) :
    n ≤ u.fuel ∧ ∃ s w, w.ap = t.ap ∧
      Automatic.Run p c cert md r u.function (u.args l.cursor) mem l.base s w := by
  have len : c.bytecode.toList.length = c.bytecode.size := Array.length_toList
  have long : u.bounds.size ≤ (artifact c cert).words.length := len ▸ fit.size.2
  obtain ⟨short, flow⟩ := fit.flow
  obtain ⟨k, o, x, rfl, lt, listed, inside, -, body, rfl⟩ :=
    acc.returns legal long fit.room flow
  obtain ⟨code, above, -, stack, -, -, cursor⟩ := legal
  have load : Loaded mem l.base c.bytecode.toList := acc.code
  have params := acc.args (s := e.start (artifact c cert) i l) rfl (by omega)
  rw [show e.cells i l = (u.args l.cursor).flatten from (fit.cells _).symm,
    show (e.args i).length = (u.args l.cursor).flatten.length by
      rw [fit.cells, List.length_map]] at params
  have big : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  have live := body.mono fun x h => (live_iff fit (mem := mem) x).mp h
  have ret : (annotOf p c cert md r.envs).RetPc l.base (l.base + o) := by
    have h := (Automatic.atReturn_iff _ _).mp
      ((fit.returns o inside).trans (List.contains_iff_mem.mpr listed))
    obtain ⟨j, hj, is, eq⟩ := h
    exact ⟨j, hj, is, by omega⟩
  have room := fit.room
  have ap : ∀ m v, RunS mem ((annotOf p c cert md r.envs).Live mem false l.base l.fp) m
      (e.start (artifact c cert) i l) v → v.ap < 2 ^ 64 := by
    intro m v run
    obtain ⟨_, _, x', -, rfl, h⟩ := forward_run (d := 0) load long (by omega) (by omega)
      (run.mono fun x h => (live_iff fit x).mpr h) rfl flow
    obtain ⟨_, _, _, le⟩ := forward_here h
    simp only
    omega
  obtain ⟨whole, full⟩ := checkComplete_ok (Automatic.complete accepted)
  have rc := check_rc (t := ⟨l.base + o, l.fp + x, l.fp⟩) (s₀ := e.start (artifact c cert) i l)
    whole full segment fit.paired load (by omega) acc.total rfl rfl live ret rfl ap (by omega) (by
      intro cell q abi
      exact acc.rules cell q (fit.pointer.trans abi))
    (fun need => absurd need (by simp [fit.tail]))
  exact ⟨lt, e.start (artifact c cert) i l, ⟨l.base + o, l.fp + x, l.fp⟩, rfl,
    ⟨_, fit.paired, rfl⟩, load, by omega, acc.total, rfl, params, ret, rfl, false, k, live, ap, rc⟩

/-- **Soundness on the plain machine.** Every accepted run ends with the expected cells, within the
bound on steps. -/
theorem shown (fit : Fit p c cert md r e i u) (accepted : Automatic.check p c cert md = .ok r)
    (segment : r.rcSegment = true) (small : c.bytecode.size < 2 ^ 32)
    (legal : l.Legal c.bytecode.toList.length (e.args i).length (e.room i))
    (acc : Accepts (direct e) (artifact c cert) i l mem n t) :
    n ≤ u.fuel ∧ (stackRef (e.width i)).eval mem t = some (u.result l.cursor).flatten := by
  obtain ⟨_, _, _, honest, cells⟩ := fit.honest l legal
  obtain ⟨-, _, _, ap, run⟩ := backend fit accepted segment small legal honest
  rw [stackRef_eval_ap ap.symm, ← fit.width l.cursor] at cells
  have value := (Automatic.evaluate_iff_stack accepted (fit.admitted _) run (fit.shape _)).mpr cells
  obtain ⟨le, _, _, ap', run'⟩ := backend fit accepted segment small legal acc
  refine ⟨le, ?_⟩
  rw [stackRef_eval_ap ap'.symm, ← fit.width l.cursor]
  exact (Automatic.check_evaluated_sound accepted value run').1

/-- **Inside the run of any caller.** Take a total memory with the public cells of the call, and any
trace that enters the function and is outside the code at its end. The call returned to its caller
at some `t`. If the range rule holds between the entry state and `t`, the caller finds the expected
cells there. -/
theorem part (fit : Fit p c cert md r e i u) (accepted : Automatic.check p c cert md = .ok r)
    (segment : r.rcSegment = true) (small : c.bytecode.size < 2 ^ 32)
    (legal : l.Legal c.bytecode.toList.length (e.args i).length (e.room i))
    (total : ∀ a, (mem a).isSome)
    (cells : ∀ x ∈ (direct e).cells (artifact c cert) i l, mem x.1 = some x.2) {v : Registers}
    (trace : Run mem n (e.start (artifact c cert) i l) v)
    (out : ¬ InRange l.base c.bytecode.toList.length v.pc) :
    ∃ k t, k ≤ n ∧ t.pc = l.halt ∧ t.fp = l.saved ∧
      RunS mem (fun x => x.pc ≠ l.halt) k (e.start (artifact c cert) i l) t ∧
      Run mem (n - k) t v ∧
      (RangeRule mem (e.pointer i) (e.start (artifact c cert) i l) t →
        k ≤ u.fuel ∧ (stackRef (e.width i)).eval mem t = some (u.result l.cursor).flatten) := by
  have len : c.bytecode.toList.length = c.bytecode.size := Array.length_toList
  obtain ⟨k, t, le, pc, fp, first, rest, acc⟩ := direct_part (b := artifact c cert) (f := u.bounds)
    legal (len ▸ fit.size.2) fit.room fit.flow.2 total cells trace out
  exact ⟨k, t, le, pc, fp, first, rest, fun rule =>
    shown fit accepted segment small legal (acc rule)⟩

/-- **An accepted artifact is an instance of the end-to-end claim.** `s` can be the meaning of the
source file or of an intermediate representation. -/
theorem receipt {P : Type} {s : Semantics P I Outcome} {a : P} {price : I → Usage Counter}
    (A : Interface I Request Reply) {u : I → Use}
    (fit : ∀ i, ((artifact c cert).entry (e.index i)).isSome → Fit p c cert md r e i (u i))
    (accepted : Automatic.check p c cert md = .ok r) (segment : r.rcSegment = true)
    (small : c.bytecode.size < 2 ^ 32) (room : ∀ i, (e.args i).length + e.room i < 2 ^ 62)
    (defined : Defined s a) (one : ∀ i v w, s.possible a i v → s.possible a i w → v = w)
    (settled : ∀ i o, s.possible a i o → o.Settled)
    (missing : ∀ i, (artifact c cert).entry (e.index i) = none →
      s.possible a i ⟨.refused [], 0⟩ ∧ price i .rangeChecks = 0)
    (steps : ∀ i, (u i).fuel ≤ price i .steps)
    (result : ∀ i P, ((artifact c cert).entry (e.index i)).isSome → P < 2 ^ 63 →
      s.possible a i (e.finish i ((u i).result P).flatten) ∧
        e.used i P ((u i).result P).flatten = price i .rangeChecks) :
    EndToEnd A (within allowance) Outcome.Settled (tariff s fun i _ => price i) (direct e) a
      (artifact c cert) := by
  refine Calls.receipt ⟨?_, room, defined, settled, missing, ?_, ?_⟩ A one
  · rwa [artifact, Array.length_toList]
  · intro i l mem n t known legal acc
    obtain ⟨le, cells⟩ := shown (fit i known) accepted segment small legal acc
    obtain ⟨p, checks⟩ := result i l.cursor known legal.small.2.2
    exact ⟨Nat.le_trans le (steps i), _, cells, p, checks⟩
  · intro i l known legal
    obtain ⟨mem, n, t, acc, -⟩ := (fit i known).honest l legal
    exact ⟨mem, n, t, acc⟩

/-- **The same claim over field elements.** It needs two more facts about the code, both decided: the
check of `Air/Code` accepts the bytecode, without pointers at negative offsets (`deep`) or extended
instructions (`plain`), and the control-flow table lists only pointers used at offset zero or below. The
premise that `Casm.Step` has every run of the machine is gone. What remains is that a deployed AIR allows
no more than `Air.Step`. -/
theorem field {P : Type} {s : Component P I Request Reply Outcome}
    {src : Meter s (Usage Counter)} {a : P} {A : Interface I Request Reply}
    {rel : I → Usage Counter → Usage Counter → Prop} {fine : Outcome → Prop} {u : I → Use}
    (h : Correct A rel fine src (direct e) a (artifact c cert))
    (fit : ∀ i, ((artifact c cert).entry (e.index i)).isSome → Fit p c cert md r e i (u i))
    {k : Air.Layout} (ok : k.check c.bytecode.toList = true) (shallow : k.deep = [])
    (plain : k.plain c.bytecode.toList = true)
    (starts : ∀ i, ((artifact c cert).entry (e.index i)).isSome →
      (artifact c cert).offset (e.index i) ∈ k.starts)
    (low : ∀ i, k.low ≤ c.bytecode.toList.length + (e.args i).length + 2 ∧
      (u i).bounds.low ≤ c.bytecode.toList.length + (e.args i).length + 2)
    (pointers : ∀ i, ∀ x ∈ (u i).bounds.pointers, x.2 ≤ 0)
    (cursor : ∀ i x q, e.pointer i = some (x, q) → x.offset ≤ 0) :
    FieldCorrect A rel fine src (direct e) a (artifact c cert) := by
  have known : ∀ {i}, (direct e).refuses (artifact c cert) i = none →
      ((artifact c cert).entry (e.index i)).isSome := by
    intro i no
    simp only [direct] at no
    split at no
    · assumption
    · cases no
  have size : ∀ {i}, ((artifact c cert).entry (e.index i)).isSome →
      (u i).bounds.size ≤ (artifact c cert).words.length := fun x => by
    simpa [artifact] using (fit _ x).size.2
  refine h.field ?_ ?_
  · intro i l mem n t run legal acc
    have x := known run
    exact acc.casm_forward legal ok plain (low i).1 (starts i x) (.nil shallow) (size x) (fit i x).room
      (fit i x).flow.1 (fit i x).flow.2
  · intro i l mem n t run legal acc
    have x := known run
    have := (low i).2
    have := Placement.Legal.above legal
    exact ⟨_, _, acc.field legal (size x) (fit i x).room
      (by simp only [artifact] at *; omega) (fit i x).flow.2 (pointers i) (cursor i)⟩

end HairyCairoChecker.EndToEnd
