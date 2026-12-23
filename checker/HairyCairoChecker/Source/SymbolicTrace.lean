import HairyCairoChecker.Source.ProgramProof
import HairyCairoSpec.Refine.SymbolicStep

/-! # Parametric replay with concrete range-check and return evidence

A template holds the expressions occupying the immutable memory of one
control-flow shape. The verifier decodes the loaded code and validates
every active range-check reference, even at shared PCs. Instantiating a
successful template with proofs of its explicit conditions supplies all
the machine evidence used by the ordinary concrete program checker.
-/

namespace HairyCairoChecker.Source.SymbolicTrace

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Refine.Symbolic HairyCairoChecker.V1
open V1.Automatic (Path atReturn atReturn_iff uniqueStep)

private def isSmall (m : Image) (x : Term) : Bool :=
  match x with
  | .lit v => decide (v.val < 2^128)
  | _ => decide (Fact.small x ∈ m.facts)

private theorem isSmall_sound {m : Image} {x : Term} (ok : isSmall m x)
    {e : Valuation} (good : Valid m.facts e) : (x.eval e).val < 2^128 := by
  cases x <;> simp [isSmall] at ok
  · exact ok
  all_goals exact good _ ok

private def cellsOk (m : Image) (rcStart : Nat) (s : Registers) (c : Compiled) : Bool :=
  match c.rcBase with
  | none => c.rcUses == 0
  | some (cell,k) =>
    let n := k + c.rcUses.upper
    match cell.addr s with
    | some a =>
      match m.cells[a]? with
      | some (.lit p) =>
        if 0 < a ∧ 0 < p.val ∧ rcStart ≤ p.val ∧ p.val + n ≤ m.cells.size then
          (List.range n).all fun j => m.cells[p.val + j]?.any (isSmall m)
        else false
      | _ => false
    | none => false

private def rangesOk (A : Annot) (m : Image) (rcStart : Nat) (s : Registers) : Bool :=
  s.ap ≤ rcStart && rcStart ≤ m.cells.size && (List.range A.n).all fun i =>
    if s.pc = 1 + A.pcOf i then (A.comp i).all (cellsOk m rcStart s) else true

private theorem rangesOk_sound {A : Annot} {m : Image} {rcStart : Nat} {s : Registers}
    (ok : rangesOk A m rcStart s) {e : Valuation} (good : Valid m.facts e)
    (i : Nat) (c : Compiled) (pc : s.pc = 1 + A.pcOf i) (hi : i < A.n)
    (hc : A.comp i = some c) : RcHyp (m.memory e) s c := by
  simp only [rangesOk, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  intro cell k base p hp j hj v hv
  simp only [ite_eq_left pc,hc,Option.all_some,cellsOk,base] at h
  split at h
  · rename_i a ha
    split at h
    · rename_i b hb
      have eq : b = p := by
        rw [CellRef.read,ha,Option.bind_some,m.read hb e] at hp
        exact Option.some.inj hp
      subst b
      split at h
      · have hit := List.all_eq_true.mp h j (List.mem_range.mpr
          (Nat.lt_of_lt_of_le hj (Nat.add_le_add_left (c.rcUses.eval_le_upper _ _) k)))
        cases hh : m.cells[p.val + j]? with
        | none => simp [hh] at hit
        | some x =>
          rw [m.read hh e] at hv
          rw [← Option.some.inj hv]
          exact isSmall_sound (by simpa [hh] using hit) good
      · contradiction
    · contradiction
  · contradiction

/-- One accepted path proves the entire pre-RET run and all range-check
obligations on *every* prefix for *every* admitted valuation. -/
def replay (A : Annot) (m : Image) (F rcStart : Nat) :
    (n : Nat) → (s : Registers) →
      Option {t // ∀ e, Valid m.facts e → Path A (m.memory e) F n s t}
  | 0, s =>
    if h : atReturn A s.pc ∧ s.fp = F ∧ s.ap < 2 ^ 64 ∧ rangesOk A m rcStart s then
      let ret := (atReturn_iff A _).mp h.1
      some ⟨s,fun _ good => ⟨.done s,ret,h.2.1,by
        intro n u r
        cases r with
        | done => exact ⟨h.2.2.1,rangesOk_sound h.2.2.2 good⟩
        | step live => exact False.elim (live.2 ⟨ret,h.2.1⟩)⟩⟩
    else none
  | n + 1, s => do
    if h : 1 ≤ s.pc ∧ s.pc < 1 + A.pcOf A.n ∧ ¬ (atReturn A s.pc ∧ s.fp = F) ∧
        s.ap < 2 ^ 64 ∧ rangesOk A m rcStart s then
      let ⟨u,step⟩ ← m.hop s
      let ⟨t,path⟩ ← replay A m F rcStart n u
      have live (e) : A.Live (m.memory e) false 1 F s :=
        ⟨.inl ⟨h.1,h.2.1⟩,fun ⟨hr,hf⟩ => h.2.2.1 ⟨(atReturn_iff _ _).mpr hr,hf⟩⟩
      return ⟨t,fun e good =>
        ⟨.step (live e) (step e good) (path e good).steps,(path e good).ret,(path e good).frame,by
          intro n v r
          cases r with
          | done => exact ⟨h.2.2.2.1,rangesOk_sound h.2.2.2.2 good⟩
          | step _ hs rest =>
            cases uniqueStep (step e good) hs
            exact (path e good).safe _ _ rest⟩⟩
    else none

/-- Verify a static block in the symbolic image at its actual load address. -/
def words (m : Image) (base : Nat) (ws : List Int) : Bool :=
  (List.range ws.length).all fun k => decide (m.cells[base+k]? = ws[k]?.map (Term.lit ∘ Felt.ofInt))

theorem words_loaded {m : Image} {base : Nat} {ws : List Int}
    (ok : words m base ws) (e : Valuation) : Loaded (m.memory e) base ws := by
  intro k hk
  have h := of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr hk))
  rw [List.getElem?_eq_getElem hk,Option.map_some] at h
  exact m.read h e

/-- Check exact ABI widths and each actual FP/AP cell of a parameter or return. -/
def checkRefs (m : Image) (s : Registers) :
    (rs : RefExpr) → (xs : List Term) →
      Option (PLift (∀ e, Valid m.facts e →
        rs.eval (m.memory e) s = some (xs.map (Term.eval e))))
  | [],[] => some ⟨fun _ _ => rfl⟩
  | (.deref c)::rs,x::xs => do
    let ⟨a,ha⟩ ← (c.addr s).attach
    let ⟨v,hv⟩ ← m.cells[a]?.attach
    let ⟨eq⟩ ← m.equal v x
    let ⟨tail⟩ ← checkRefs m s rs xs
    return ⟨fun e good => by
      have t := tail e good
      unfold RefExpr.eval at *
      simp [List.mapM_cons,CellExpr.eval,CellRef.read,ha,m.read hv e,eq e good,t]⟩
  | _,_ => none

/-- Interpret grouped Sierra values while retaining their exact cell widths. -/
def values (e : Valuation) (xs : List (List Term)) : List Sierra.Value :=
  xs.map (List.map (Term.eval e))

theorem values_flatten (e : Valuation) (xs : List (List Term)) :
    (values e xs).flatten = xs.flatten.map (Term.eval e) := by
  simp [values,List.map_flatten]

theorem values_width (e : Valuation) (xs : List (List Term)) :
    (values e xs).map List.length = xs.map List.length := by
  simp [values,Function.comp_def]

/-- One expression frame for one branch shape. Parameter cells, link
pointers, execution cells and the builtin region cannot overlap. -/
structure Plan where
  /-- One group per actual Sierra argument. -/
  args : List (List Term)
  /-- One group per actual Sierra return value. -/
  result : List (List Term)
  /-- Stack words occupied from the initial to the final AP. -/
  frame : List Term
  /-- Every required range-check column, including checked inactive prefixes. -/
  columns : List Term
  /-- Explicit arithmetic and branch side conditions. -/
  facts : List Fact
  /-- Exact entry offset, in machine words. -/
  offset : Nat
  /-- Exact instruction count preceding the outer return. -/
  steps : Nat
  /-- Zero cells between the final AP and the first range-check column. A
  positive gap places the builtin region at an address independent of the
  code size, so both producer routes can share one range cursor. -/
  gap : Nat := 0

/-- The first free stack cell after the links. -/
def Plan.start (q : Plan) (c : V1.Casm) : Registers :=
  let fp := c.bytecode.size + 3 + q.args.flatten.length
  ⟨1 + q.offset,fp,fp⟩

theorem Plan.start_eq (q : Plan) (c : V1.Casm) (e : Valuation) :
    Automatic.start c q.offset (values e q.args) = q.start c := by
  simp only [Automatic.start,start,values_flatten,List.length_map]

/-- Checked sentinel and first range-check cell. -/
def Plan.rcStart (q : Plan) (c : V1.Casm) : Nat := (q.start c).fp + q.frame.length

/-- Both link pointers must point to the end of the stack. The range
columns follow after `gap` zero cells. -/
def Plan.image (q : Plan) (c : V1.Casm) : Image :=
  let link := Term.lit (Felt.ofNat' (q.rcStart c))
  ⟨(.lit 0 :: (c.bytecode.toList.map (Term.lit ∘ Felt.ofInt) ++ q.args.flatten ++
    [link,link] ++ q.frame ++ List.replicate q.gap (.lit 0) ++ q.columns)).toArray,q.facts⟩

/-- Widths and parametric evaluation certified by the checker. An application
must prove the facts and discharge the exact semantic signature on all inputs. -/
structure Checked (q : Plan) (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (r : Report) (f : SFunc) : Prop where
  /-- No truncation, extension or regrouping of parameters. -/
  inputs : (Automatic.inputDomains p f).map (·.map (·.cells.length)) = some (q.args.map List.length)
  /-- No truncation, extension or regrouping of results. -/
  outputs : (Automatic.outputDomains p f).map (·.map (·.cells.length)) = some (q.result.map List.length)
  /-- Actual deterministic source entry execution, through the return instruction. -/
  run : ∀ e, Valid q.facts e → Automatic.Admissible p f (values e q.args) →
    ∃ t, Automatic.Execution p c cert md f (values e q.args) ((q.image c).render e)
      q.steps (values e q.result) r q.offset t

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}

/-- Verify one finite shape once for all valid valuations. The actual entry,
group widths, loaded instructions, prefixes, return stack, saved links and
exit step are checked from the submitted artifact. -/
def verify (q : Plan) (f : SFunc) (accepted : Automatic.check p c cert md = .ok r) :
    Except String (PLift (Checked q p c cert md r f)) := do
  let some ⟨o,entry⟩ := Automatic.entryOf p cert f | throw "symbolic entry"
  let ⟨offset⟩ ← ProgramProof.verify (o = q.offset) "symbolic entry offset"
  let ⟨inputs⟩ ← ProgramProof.verify
    ((Automatic.inputDomains p f).map (·.map (·.cells.length)) = some (q.args.map List.length))
    "symbolic input widths"
  let ⟨outputs⟩ ← ProgramProof.verify
    ((Automatic.outputDomains p f).map (·.map (·.cells.length)) = some (q.result.map List.length))
    "symbolic result widths"
  let m := q.image c
  let s := q.start c
  let ⟨load⟩ ← ProgramProof.verify (words m 1 c.bytecode.toList ∧ 1 + c.bytecode.size < 2^64)
    "symbolic code"
  let some ⟨params⟩ := checkRefs m s (paramCells q.args.flatten.length) q.args.flatten
    | throw "symbolic parameters"
  let A := annotOf p c cert md r.envs
  let some ⟨t,path⟩ := replay A m s.fp (q.rcStart c) q.steps s | throw "symbolic prefix"
  let some ⟨stack⟩ := checkRefs m t (stackRef q.result.flatten.length) q.result.flatten
    | throw "symbolic stack"
  let some ⟨u,last⟩ := m.hop t | throw "symbolic last step"
  let ⟨ret⟩ ← ProgramProof.verify (words m t.pc retInstr.words ∧ t.ap = q.rcStart c ∧
    m.cells[t.fp - 2]? = some (.lit (Felt.ofNat' t.ap)) ∧
    m.cells[t.fp - 1]? = some (.lit (Felt.ofNat' t.ap)) ∧ u = Automatic.exit t)
    "symbolic return links"
  return ⟨⟨inputs,outputs,by
    intro e good adm
    have valid : Valid m.facts e := good
    have start : Automatic.start c q.offset (values e q.args) = s := q.start_eq c e
    have param : (paramCells (values e q.args).flatten.length).eval (m.memory e) s =
        some (values e q.args).flatten := by
      rw [values_flatten,List.length_map]
      exact params e valid
    have result : (stackRef (values e q.result).flatten.length).eval (m.memory e) t =
        some (values e q.result).flatten := by
      rw [values_flatten,List.length_map]
      exact stack e valid
    have shape : (Automatic.outputDomains p f).map (·.map (·.cells.length)) =
        some ((values e q.result).map List.length) := by rw [values_width,outputs]
    have mem := path e valid
    have hin : (f,some q.offset) ∈ p.funcs.zip cert.entries := offset ▸ entry
    have machine : Automatic.Run p c cert md r f (values e q.args) (m.memory e) 1 s t :=
      ⟨⟨q.offset,hin,rfl⟩,words_loaded load.1 e,load.2,fun _ => rfl,rfl,param,mem.ret,mem.frame,
        false,q.steps,mem.steps,fun n v run => (mem.safe n v run).1,
        fun n v i comp run => (mem.safe n v run).2 i comp⟩
    refine ⟨t,accepted,(Automatic.evaluate_iff_stack accepted adm machine shape).mpr result,
      hin,?_,?_,result,words_loaded ret.1 e,m.read ret.2.2.1 e,m.read ret.2.2.2.1 e,?_⟩
    · rw [start]
      exact machine
    · rw [start]
      exact mem.steps
    · rw [← ret.2.2.2.2]
      exact last e valid⟩⟩

end HairyCairoChecker.Source.SymbolicTrace
