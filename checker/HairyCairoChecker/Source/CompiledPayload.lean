import HairyCairoChecker.Math.Array
import HairyCairoChecker.Math.Store
import HairyCairoChecker.SierraCasm.OutcomeRun
import HairyCairoChecker.Source.ProgramProof

/-! # The terminal, single-field panic helper

Bind the actual six Sierra statements and the terminal seven machine words.
All returning traces read the argument from the cell named by the descriptor.
Fresh allocation requires additional evidence about the earlier heap. The
constructive run below supplies one such placement for every field value.
-/

namespace HairyCairoChecker.Source.CompiledPayload

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker HairyCairoChecker.V1 TypedFlow
open HairyCairoSpec.Math.Array MathArray

/-- Exact code shared by both pinned profiles, including both stores and RET. -/
def words := wordsOf MathArray.helper

/-- The guard requires this suffix to occupy the entire terminal function. -/
def offset (c : V1.Casm) := c.bytecode.size - 7

private def markerId :=
  [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629]

private def operation (p : V1.Sierra) (i : Nat) : Option Math.Array.Signature := do
  let .invoke lf _ _ ← p.stmts[i]? | none
  Math.Array.resolve p (← p.libfuncs.lookup lf)

private def nominal (p : V1.Sierra) (i field tuple marker : Nat) : Bool := Id.run do
  let some sig := operation p i | return false
  return sig.op == .allocate && sig.field == field &&
    operation p (i+1) == some {sig with op := .append} &&
    ProgramProof.fields p tuple "Struct" ProgramProof.tupleId == some [marker,sig.array] &&
    ProgramProof.fields p marker "Struct" markerId == some [] &&
    p.types.all (fun (j,d) => j == marker || Automatic.userId d != some markerId) &&
    p.typeSize tuple == some 2 && p.typeSize marker == some 0 &&
    p.declared.lookup tuple == some [true,true,false,false] &&
    p.declared.lookup marker == some [true,true,true,true] &&
    Math.Store.checkedTree p 64 4096 tuple

/-- Exact function, invocation declarations, type identities and permissions.
Names carried only as debug information have no semantic effect. -/
def declared (p : V1.Sierra) (f : SFunc) : Bool := Id.run do
  let [(_,field)] := f.params | return false
  let [tuple] := f.rets | return false
  let some [marker,_] := Math.Structural.dependencies p tuple | return false
  unless (p.funcs.map SFunc.id).Nodup && (p.libfuncs.map Prod.fst).Nodup do return false
  unless f.entry+6 == p.stmts.size && nominal p f.entry field tuple marker do return false
  for (ty,j) in [field,field,marker,tuple,tuple].zipIdx do
    let some (.invoke lf _ _) := p.stmts[f.entry+j]? | return false
    let some d := p.libfuncs.lookup lf | return false
    unless d.args.mapM Math.Structural.reference == some [ty] do return false
  return true

/-- The real Sierra statement bindings give the exact one-element payload family. -/
def Body (p : V1.Sierra) (md : Meta) (f : SFunc) : Prop :=
  ∃ a b z marker out, f.params.map Prod.fst = [a] ∧
    MakePayload (strictMeaning p md) f.entry a b z marker out

private def bodyAt (p : V1.Sierra) (md : Meta) (f : SFunc) : Except String (PLift (Body p md f)) := do
  let [(a,field)] := f.params | throw "payload parameter"
  let [tuple] := f.rets | throw "payload result"
  let some [marker,_] := Math.Structural.dependencies p tuple | throw "payload fields"
  let i := f.entry
  let ⟨b,alloc⟩ ← AutomaticOutcome.bindAt p md i .arrayNew "array_new" field []
  let ⟨z,push⟩ ← AutomaticOutcome.bindAt p md (i+1) .arrayAppend "array_append" field [b,a]
  let ⟨u,tag⟩ ← AutomaticOutcome.bindAt p md (i+2) .structConstruct "struct_construct" marker []
  let ⟨v,pack⟩ ←
    AutomaticOutcome.bindAt p md (i+3) .structConstruct "struct_construct" tuple [u,z]
  let ⟨store⟩ ← AutomaticOutcome.saveAt p md (i+4) tuple v
  let ⟨ret⟩ ← AutomaticOutcome.retAt p md (i+5) [v]
  if h : f.params.map Prod.fst = [a] ∧ a ≠ b ∧ z ≠ u then
    return ⟨a,b,z,u,v,h.1,h.2,alloc,push,tag,pack,store,ret⟩
  else throw "payload bindings"

-- Require the instruction offsets, including the zero-word tuple constructors.
private def metadata (cert : Cert) (md : Meta) (i pc : Nat) : Bool :=
  md.gas.isEmpty && md.usages.isEmpty && cert.codeSize == pc+7 &&
  cert.stmts[i+5]?.any (·.branches.isEmpty) &&
  (cert.stmts.toList.drop i).map (fun s => (s.pc,s.impl,s.align,s.hints)) ==
    [(pc,"array_new",0,[(pc,"HairyCairoSpec.Refine.arrayNewImpl_sound")]),
     (pc+2,"array_append",0,[]),(pc+3,"struct_construct",0,[]),
     (pc+3,"struct_construct",0,[]),(pc+3,"store_temp",0,[]),(pc+6,"return",0,[])]

/-- There are no range checks or returns hidden in the body. -/
def ready (A : Annot) (pc : Nat) : Bool :=
  A.pcOf A.n == pc+7 &&
  ((List.range 7).all fun j => Automatic.atReturn A (1+pc+j) == (j == 6)) &&
  (List.range A.n).all fun i => A.pcOf i < pc ||
    (A.comp i).all fun c => decide (c.rcBase = none ∧ c.rcUses = 0)

private def unique (p : V1.Sierra) (cert : Cert) (f : SFunc) (pc : Nat) : Bool :=
  (p.funcs.zip cert.entries).all fun (g,e) => g.id != f.id || e == some pc

/-- Whole-image validation and exact binding to the terminal helper. -/
structure Verified (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (f : SFunc) where
  /-- Complete backend evidence with this same metadata. -/
  report : Report
  /-- All functions pass the outcome checker and complete backend check. -/
  accepted : AutomaticOutcome.check p c cert md = .ok report
  /-- A single unrestricted field and the unwrapped payload family. -/
  domains : Automatic.inputDomains p f = some [scalar .field] ∧
    AutomaticOutcome.post p f = some .payload
  /-- ABI and declaration checks on the same function. -/
  abi : declared p f
  /-- Checked six-statement semantics. -/
  source : Body p md f
  /-- Certified function entry. -/
  entry : (f,some (offset c)) ∈ p.funcs.zip cert.entries
  /-- Every matching entry is the same. -/
  uniqueEntry : unique p cert f (offset c)
  /-- Bind the suffix to the checked machine image. -/
  suffix : c.bytecode.toList = c.bytecode.toList.take (offset c) ++ words
  /-- Program and witness frame are ordinary addresses. -/
  size : 7 ≤ c.bytecode.size ∧ c.bytecode.size + 9 < 2^64
  /-- All active rows, including zero-length statements, are checked. -/
  layout : ready (annotOf p c cert md report.envs) (offset c)
  /-- No unaccounted metadata on this route. -/
  rows : metadata cert md f.entry (offset c)

/-- Executable terminal-helper gate. Metered input parsing and release binding
must still be provided by the caller. -/
def verify (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (f : SFunc) :
    Except String (Verified p c cert md f) := do
  let ⟨r,accepted⟩ ← Automatic.attach (AutomaticOutcome.check p c cert md)
  let ⟨src⟩ ← bodyAt p md f
  let some ⟨e,entry⟩ := Automatic.entryOf p cert f | throw "payload entry"
  if h : (Automatic.inputDomains p f = some [scalar .field] ∧
      AutomaticOutcome.post p f = some .payload) ∧
      declared p f ∧ e = offset c ∧ unique p cert f (offset c) ∧
      c.bytecode.toList = c.bytecode.toList.take (offset c) ++ words ∧
      (7 ≤ c.bytecode.size ∧ c.bytecode.size + 9 < 2^64) ∧
      ready (annotOf p c cert md r.envs) (offset c) ∧ metadata cert md f.entry (offset c) then
    let ⟨domains,abi,eq,u,suffix,size,layout,rows⟩ := h
    return ⟨r,accepted,domains,abi,src,eq ▸ entry,u,suffix,size,layout,rows⟩
  else throw "payload layout"

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {f : SFunc}

/-- Safety and the whole nondeterministic Sierra relation, independent of
any runtime or witness allocator. -/
theorem family (h : Verified p c cert md f) (x : Felt) (H : RunContext) :
    Family (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) [[x]]) .payload := by
  obtain ⟨a,b,z,u,v,params,body⟩ := h.source
  rw [params]
  exact body.family (v := x) (by simp [Refine.Env.ofList,Refine.Env.setAll,Refine.Env.find?_set])

private theorem returns {A : Annot} {b pc j : Nat} (h : ready A pc) (bound : j < 7) :
    A.RetPc b (b+pc+j) ↔ j = 6 := by
  simp only [ready,Bool.and_eq_true] at h
  have here := List.all_eq_true.mp h.1.2 j (List.mem_range.mpr bound)
  rw [beq_iff_eq] at here
  have rel : A.RetPc 1 (1+pc+j) ↔ j = 6 := by
    rw [← Automatic.atReturn_iff,here,beq_iff_eq]
  simpa only [Annot.RetPc,Nat.add_assoc,Nat.add_left_cancel_iff] using rel

private theorem advance {m : Memory} {live : Registers → Prop} {s t : Registers} {n : Nat}
    {i : Instr} (run : RunS m live n s t) (outside : s.pc ≠ t.pc)
    (ok : i.valid) (code : Loaded m s.pc i.words) :
    ∃ u k, n = k+1 ∧ i.Sem m s u ∧ RunS m live k u t := by
  cases run with
  | done => exact (outside rfl).elim
  | step _ first rest => exact ⟨_,_,rfl,Instr.sem_of_step ok code first,rest⟩

private def keepStart : Instr := ⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.ap,-1⟩),true⟩
private def keepEnd : Instr := ⟨.assertEq ⟨.ap,0⟩ (.binOp .add ⟨.ap,-2⟩ (.imm 1)),true⟩

/-- Machine state at the true RET boundary. -/
def last (entry fp : Nat) : Registers := ⟨entry+6,fp+3,fp⟩

private theorem equalRegs {u : Registers} {pc ap fp : Nat}
    (hp : u.pc = pc) (ha : u.ap = ap) (hf : u.fp = fp) : u = ⟨pc,ap,fp⟩ := by
  rw [← hp,← ha,← hf]

/-- The exact data on any return, with no assumption on the allocator's choice. -/
structure Returned (m : Memory) (s t : Registers) (ptr x : Felt) : Prop where
  /-- The original hint slot. -/
  choice : m s.fp = some ptr
  /-- The contents at the actual natural address. -/
  element : m ptr.val = some x
  /-- The pre-RET registers. -/
  registers : t = last s.pc s.fp
  /-- Both output cells at their real stack addresses. -/
  stack : (stackRef 2).eval m t = some [ptr,ptr+1]
  /-- The return instruction at this location. -/
  ret : Loaded m t.pc retInstr.words

variable {m : Memory} {t : Registers} {ptr x : Felt}

private theorem flow {A : Annot} {b pc fp n : Nat} {enabled : Bool} (h : ready A pc)
    (loaded : Loaded m (b+pc) words) (small : fp < 2^64)
    (input : CellRef.read m ⟨b+pc,fp,fp⟩ ⟨.fp,-3⟩ = some x) (atAP : m fp = some ptr)
    (path : RunS m (A.Live m enabled b fp) n ⟨b+pc,fp,fp⟩ t) (ret : A.RetPc b t.pc) :
    n = 4 ∧ Returned m ⟨b+pc,fp,fp⟩ t ptr x := by
  have outside (j : Nat) (le : j < 6) : b+pc+j ≠ t.pc := by
    intro eq
    rw [← eq] at ret
    have := (returns h (by omega)).mp ret
    omega
  change Loaded m _ (wordsOf [arrayNewInstr,appendInstr,keepStart,keepEnd,retInstr]) at loaded
  obtain ⟨alloc,more⟩ := loaded_cons.mp loaded
  obtain ⟨app,more⟩ := loaded_cons.mp more
  obtain ⟨left,more⟩ := loaded_cons.mp more
  obtain ⟨right,more⟩ := loaded_cons.mp more
  obtain ⟨stop,_⟩ := loaded_cons.mp more
  obtain ⟨u,_,rfl,⟨a,eq,pc₁,ap₁,fp₁⟩,rest⟩ :=
    advance (i := arrayNewInstr) path (outside 0 (by decide)) (by decide) alloc
  cases eq
  have ap : u.ap = fp+1 := ap₁.trans (apAdd_small (ap := fp) (k := 1)
    (by omega) (by decide) (by decide))
  have hu : u = ⟨b+pc+2,fp+1,fp⟩ := equalRegs pc₁ ap fp₁
  subst u
  obtain ⟨v,_,rfl,⟨⟨y,hy,he⟩,pc₂,ap₂,fp₂⟩,rest⟩ :=
    advance (i := appendInstr) rest (outside 2 (by decide)) (by decide) app
  have hv : v = ⟨b+pc+3,fp+1,fp⟩ := equalRegs pc₂ ap₂ fp₂
  cases Option.some.inj (input.symm.trans hy)
  have elem : m ptr.val = some x := by
    change ((CellRef.read m ⟨b+pc+2,fp+1,fp⟩ ⟨.ap,-1⟩).bind fun p =>
      (Casm.addr p.val 0).bind m) = some x at he
    rw [rdAp _ _ _ _ _ fp (by omega),atAP] at he
    exact he
  subst v
  obtain ⟨w,_,rfl,⟨⟨a,ha,hp⟩,pc₃,ap₃,fp₃⟩,rest⟩ :=
    advance (i := keepStart) rest (outside 3 (by decide)) (by decide) left
  have hw : w = ⟨b+pc+4,fp+2,fp⟩ := equalRegs pc₃ ap₃ fp₃
  change CellRef.read m ⟨b+pc+3,fp+1,fp⟩ ⟨.ap,-1⟩ = some a at hp
  rw [rdAp _ _ _ _ _ fp (by omega),atAP] at hp
  cases hp
  have h₁ : m (fp+1) = some ptr := ha
  subst w
  obtain ⟨z,k,rfl,⟨⟨a,hb,he⟩,pc₄,ap₄,fp₄⟩,tail⟩ :=
    advance (i := keepEnd) rest (outside 4 (by decide)) (by decide) right
  have hz : z = last (b+pc) fp := equalRegs pc₄ ap₄ fp₄
  change ResOperand.eval m ⟨b+pc+4,fp+2,fp⟩
    (.binOp .add ⟨.ap,-2⟩ (.imm 1)) = some a at he
  simp only [ResOperand.eval,rdAp m (b+pc+4) (fp+2) fp (-2) fp (by omega),atAP,Option.bind_some,
    DerefOrImm.eval,Option.map_some,Option.some.injEq] at he
  subst a
  have h₂ : m (fp+2) = some (ptr+1) := hb
  subst z
  have done : ¬A.Live m enabled b fp (last (b+pc) fp) := fun live =>
    live.2 ⟨(returns h (j := 6) (by decide)).mpr rfl,rfl⟩
  cases tail with
  | step live => exact (done live).elim
  | done =>
    refine ⟨rfl,atAP,elem,rfl,?_,stop⟩
    change RefExpr.eval m ⟨b+pc+6,fp+3,fp⟩ [.deref ⟨.ap,-2⟩,.deref ⟨.ap,-1⟩] =
      some [ptr,ptr+1]
    simp only [RefExpr.eval,List.mapM_cons,List.mapM_nil,CellExpr.eval]
    rw [rdAp _ _ _ _ _ (fp+1) (by omega),rdAp _ _ _ _ _ (fp+2) (by omega),h₁,h₂]
    rfl

private theorem halt {u : Registers} {r f : Felt} (ret : Loaded m u.pc retInstr.words)
    (pc : CellRef.read m u ⟨.fp,-1⟩ = some r)
    (fp : CellRef.read m u ⟨.fp,-2⟩ = some f) :
    Step m u ⟨r.val,u.ap,f.val⟩ := by
  obtain ⟨i,ri,hi⟩ := Option.bind_eq_some_iff.mp pc
  obtain ⟨j,rj,hj⟩ := Option.bind_eq_some_iff.mp fp
  exact Step.mk (w := Felt.ofInt (encode retInstr.repr.1)) (i := retInstr.repr.1)
    (o := ⟨f,r,r,some r⟩) (dstA := j) (op0A := i) (op1A := i)
    (ret 0 (by decide)) rfl trivial rj ri hj hi ri hi rfl trivial rfl rfl rfl

private theorem saved {s : Registers} (total : ∀ a, (m a).isSome)
    (lower : 3 ≤ s.fp) (j : Int) (bound : -2 ≤ j) :
    ∃ v, CellRef.read m s ⟨.fp,j⟩ = some v := by
  simp only [CellRef.read,CellRef.addr,Registers.base]
  rw [addr_eq (by omega),Option.bind_some]
  exact Option.isSome_iff_exists.mp (total _)

variable {s : Registers} {b : Nat}

private theorem moves {enabled : Bool} {n : Nat} (h : Verified p c cert md f)
    (run : Automatic.Run p c cert md h.report f [[x]] m b s t)
    (path : RunS m ((annotOf p c cert md h.report.envs).Live m enabled b s.fp) n s t) :
    n = 4 ∧ 3 ≤ t.fp ∧ ∃ ptr, Returned m s t ptr x := by
  obtain ⟨e,mem,pc⟩ := run.entry
  have off : e = offset c := by
    have := List.all_eq_true.mp h.uniqueEntry (f,some e) mem
    simpa using this
  subst e
  have load₀ := run.loaded
  rw [h.suffix] at load₀
  have load := (Loaded.append.mp load₀).2
  rw [List.length_take,Array.length_toList,Nat.min_eq_left (by unfold offset; omega)] at load
  have param := run.params
  change RefExpr.eval m s [.deref ⟨.fp,-3⟩] = some [x] at param
  simp [RefExpr.eval,CellExpr.eval,Option.bind_eq_some_iff] at param
  have lower : 3 ≤ t.fp := by
    rw [run.fp]
    apply Classical.byContradiction
    intro low
    simp [CellRef.read,CellRef.addr,Registers.base,addr,show (s.fp:Int) + -3 < 0 by omega] at param
  obtain ⟨ptr,hptr⟩ := Option.isSome_iff_exists.mp (run.total s.fp)
  obtain ⟨_,_,_,ap,_⟩ := run.trace
  have small : s.fp < 2^64 := by simpa [run.frame] using ap 0 s (.done s)
  have eq : s = ⟨b+offset c,s.fp,s.fp⟩ := equalRegs pc run.frame rfl
  have proof : n = 4 ∧ Returned m s t ptr x := by
    rw [eq] at param path ⊢
    exact flow h.layout load small param hptr path run.ret
  exact ⟨proof.1,lower,ptr,proof.2⟩

/-- Every compatible execution has the exact payload in physical memory,
a Sierra return with that pointer, and a fifth step through the checked RET.
The two saved cells need not have any special values. -/
theorem all_returns (h : Verified p c cert md f)
    (run : Automatic.Run p c cert md h.report f [[x]] m b s t) :
    ∃ ptr, Returned m s t ptr x ∧
      Returns (strictMeaning p md) ⟨m,b+c.bytecode.size⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) [[x]]) [[ptr,ptr+1]] ∧
      ∃ u, Step m t u ∧ retInstr.Sem m t u ∧ Casm.Run m 5 s u := by
  obtain ⟨_,n,path,_⟩ := run.trace
  obtain ⟨rfl,lower,ptr,moved⟩ := moves h run path
  obtain ⟨r,hr⟩ := saved run.total lower (-1) (by decide)
  obtain ⟨f',hf⟩ := saved run.total lower (-2) (by decide)
  have step := halt moved.ret hr hf
  exact ⟨ptr,moved,((family h x _).exact _).mpr ⟨ptr,rfl⟩,_,
    step,Instr.sem_of_step (by decide) moved.ret step,Automatic.finish path step⟩

/-- The whole code segment and this activation record cannot be allocated.
Any live sibling reservation must be supplied via `other`. -/
def reserved (b size fp : Nat) (other : Nat → Prop) (j : Nat) : Prop :=
  (b ≤ j ∧ j < b + size) ∨ (fp - 3 ≤ j ∧ j < fp + 3) ∨ other j

/-- The physical return gives a genuine append under explicit ownership
and prior-memory evidence. Neither premise follows from a successful trace. -/
theorem Returned.owned {prior : Memory} {cap size : Nat} {other : Nat → Prop}
    (out : Returned m s t ptr x) (before : Extends prior m)
    (free : Owned prior (reserved b size s.fp other) ptr.val cap []) :
    Appended prior m (reserved b size s.fp other) ptr ptr x cap [] := by
  obtain ⟨_,next,stale⟩ := free.append free.positive x
  refine ⟨?_,out.element,before,(extends_write (free.free free.positive) m x).mpr
    ⟨before,out.element⟩,next,stale⟩
  have bound : ptr.val + cap < PRIME := free.bound
  have := free.positive
  rw [Felt.val_add,show (1 : Felt).val = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  rfl

/-- Connect ownership to the actual program interval and activation record
of a compatible execution. Every competing reservation must be in `other`.
The premises are checked on the pointer read at the initial AP. -/
theorem allocated {old : Memory} {cap : Nat} {other : Nat → Prop}
    (h : Verified p c cert md f)
    (run : Automatic.Run p c cert md h.report f [[x]] m b s t)
    (choice : m s.ap = some ptr) (before : Extends old m)
    (free : Owned old (reserved b c.bytecode.size s.fp other) ptr.val cap []) :
    Appended old m (reserved b c.bytecode.size s.fp other) ptr ptr x cap [] := by
  obtain ⟨q,moved,_⟩ := all_returns h run
  rw [run.frame,moved.choice] at choice
  cases choice
  exact moved.owned before free

/-- Saved machine pointers name the final AP. -/
def sentinel (c : V1.Casm) : Felt := Felt.ofNat' (c.bytecode.size+7)

/-- One extra cell after the sentinel, disjoint from code and stack. -/
def fresh (c : V1.Casm) : Felt := Felt.ofNat' (c.bytecode.size+8)

private def frame (x ptr r : Felt) := [x,r,r,ptr,ptr,ptr+1,0,x]

/-- A complete code and stack image with a candidate hint pointer.
The final cell holds the argument for the fresh-placement witness. -/
def image (c : V1.Casm) (x ptr : Felt) : Array Felt :=
  (0 :: c.bytecode.toList.map Felt.ofInt ++ frame x ptr (sentinel c)).toArray

private theorem loaded (c : V1.Casm) (x ptr : Felt) :
    Loaded (Automatic.memoryAt (image c x ptr)) 1 c.bytecode.toList := by
  intro k hk
  rw [Nat.one_add]
  simp [Automatic.memoryAt,image,List.getElem?_append_left (show k <
    (c.bytecode.toList.map Felt.ofInt).length by simpa using hk),List.getElem?_eq_getElem hk]

private theorem atFrame (c : V1.Casm) (x ptr : Felt) (j : Nat) :
    Automatic.memoryAt (image c x ptr) (c.bytecode.size+1+j) =
      some ((frame x ptr (sentinel c))[j]?.getD 0) := by
  rw [show c.bytecode.size+1+j = (c.bytecode.size+j)+1 by omega]
  simp [Automatic.memoryAt,image,List.getElem?_append_right]

private theorem sentinel_val (h : Verified p c cert md f) :
    (sentinel c).val = c.bytecode.size+7 := by
  have := h.size.2
  have lt : 2^64 < PRIME := by decide
  rw [sentinel,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]

private theorem fresh_val (h : Verified p c cert md f) :
    (fresh c).val = c.bytecode.size+8 := by
  have := h.size.2
  have lt : 2^64 < PRIME := by decide
  rw [fresh,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]

private def inside (pc fp : Nat) (u : Registers) : Prop :=
  pc ≤ u.pc ∧ u.pc < pc + 6 ∧ u.ap ≤ fp + 3

private theorem back (n j : Nat) : addr (n+j) (-(j : Int)) = some n := by
  rw [addr_eq (by omega)]
  congr 1
  omega

private theorem next (n : Nat) : addr n 1 = some (n+1) := by
  rw [addr_eq (by omega)]
  congr 1

private theorem trace {pc n : Nat} {r : Felt} (code : Loaded m pc words)
    (small : n+4 < 2^64) (slot : ∀ j, m (n+1+j) = some ((frame x ptr r)[j]?.getD 0))
    (placed : m ptr.val = some x) :
    RunS m (inside pc (n+4)) 4 ⟨pc,n+4,n+4⟩ (last pc (n+4)) := by
  refine .step (t := ⟨pc+2,n+5,n+4⟩) ?_ ?_ (.step (t := ⟨pc+3,n+5,n+4⟩) ?_ ?_
    (.step (t := ⟨pc+4,n+6,n+4⟩) ?_ ?_ (.step ?_ ?_ (.done _))))
  all_goals try (simp only [inside]; omega)
  · refine Step.mk (w := Felt.ofInt (encode arrayNewInstr.repr.1)) (i := arrayNewInstr.repr.1)
      (o := ⟨r,r,1,some 1⟩) (dstA := n+3) (op0A := n+3) (op1A := pc+1)
      (code 0 (by decide)) rfl trivial (back (n+3) 1) (back (n+3) 1) (slot 2) (slot 2)
      (next pc) (code 1 (by decide))
      rfl trivial rfl ?_ rfl
    exact congrArg some (apAdd_small (ap := n+4) (k := 1) (by omega) (by decide) (by decide))
  · exact Step.mk (w := Felt.ofInt (encode appendInstr.repr.1)) (i := appendInstr.repr.1)
      (o := ⟨x,ptr,x,some x⟩) (dstA := n+1) (op0A := n+4) (op1A := ptr.val)
      (code 2 (by decide)) rfl trivial (back (n+1) 3) (back (n+4) 1) (slot 0) (slot 3)
      rfl placed rfl rfl rfl rfl rfl
  · exact Step.mk (w := Felt.ofInt (encode keepStart.repr.1)) (i := keepStart.repr.1)
      (o := ⟨ptr,r,ptr,some ptr⟩) (dstA := n+5) (op0A := n+3) (op1A := n+4)
      (code 3 (by decide)) rfl trivial rfl (back (n+3) 1) (slot 4) (slot 2)
      (back (n+4) 1) (slot 3) rfl rfl rfl rfl rfl
  · exact Step.mk (w := Felt.ofInt (encode keepEnd.repr.1)) (i := keepEnd.repr.1)
      (o := ⟨ptr+1,ptr,1,some (ptr+1)⟩) (dstA := n+6) (op0A := n+4) (op1A := pc+5)
      (code 4 (by decide)) rfl trivial rfl (back (n+4) 2) (slot 5) (slot 3)
      (next (pc+4)) (code 5 (by decide))
      rfl rfl rfl rfl rfl

-- Determinism and the RET stop condition cover every possible prefix.
private theorem bounded {pc fp n : Nat} {P : Registers → Prop}
    (run : RunS m (inside pc fp) n s t) (stop : ¬P t)
    (endPos : pc ≤ t.pc ∧ t.ap ≤ fp+3) :
    ∀ k u, RunS m P k s u → pc ≤ u.pc ∧ u.ap ≤ fp+3 := by
  induction run with
  | done =>
    intro k u path
    cases path with
    | done => exact endPos
    | step h => exact (stop h).elim
  | step h step _ ih =>
    intro k u path
    cases path with
    | done => exact ⟨h.1,h.2.2⟩
    | step _ head tail =>
      cases Automatic.uniqueStep step head
      exact ih stop endPos _ _ tail

private theorem livePath {A : Annot} {pc fp : Nat} (layout : ready A pc)
    (small : fp+3 < 2^64) (path : RunS m (inside (1+pc) fp) 4
      ⟨1+pc,fp,fp⟩ (last (1+pc) fp)) :
    Automatic.Path A m fp 4 ⟨1+pc,fp,fp⟩ (last (1+pc) fp) := by
  have ret : A.RetPc 1 (last (1+pc) fp).pc := (returns layout (j := 6) (by decide)).mpr rfl
  have h := layout
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨size,_⟩,rows⟩ := h
  refine ⟨RunS.mono ?_ path,ret,rfl,?_⟩
  · rintro u ⟨lo,hi,_⟩
    refine ⟨.inl ⟨by omega,by omega⟩,?_⟩
    rintro ⟨stop,_⟩
    rw [show u.pc = 1+pc+(u.pc-(1+pc)) by omega] at stop
    have := (returns layout (by omega)).mp stop
    omega
  intro n u run
  have stop : ¬A.Live m false 1 fp (last (1+pc) fp) := fun h => h.2 ⟨ret,rfl⟩
  obtain ⟨lo,upper⟩ := bounded path stop (by simp [last]) n u run
  refine ⟨Nat.lt_of_le_of_lt upper small,?_⟩
  intro i c eq hi hc ref k hb
  have row := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
  simp only [hc,Option.all_some,Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with earlier | ⟨base,_⟩
  · omega
  · rw [base] at hb
    contradiction

/-- Every candidate pointer to an actual copy of the argument in this
image works, including an alias. This theorem contains no ownership claim. -/
theorem possible (h : Verified p c cert md f)
    (placed : Automatic.memoryAt (image c x ptr) ptr.val = some x) :
    let mem := Automatic.memoryAt (image c x ptr)
    let entry := Automatic.start c (offset c) [[x]]
    let final := last entry.pc entry.fp
    Automatic.Machine p c cert md f [[x]] (image c x ptr) 4 h.report (offset c) final ∧
      Casm.Run mem 5 entry (Automatic.exit final) ∧ Returned mem entry final ptr x ∧
      Returns (strictMeaning p md) ⟨mem,1+c.bytecode.size⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) [[x]]) [[ptr,ptr+1]] := by
  let mem := Automatic.memoryAt (image c x ptr)
  let n := c.bytecode.size
  let entry := Automatic.start c (offset c) [[x]]
  let final := last entry.pc entry.fp
  have size : n+9 < 2^64 := h.size.2
  have allCode := loaded c x ptr
  rw [h.suffix] at allCode
  have code := (Loaded.append.mp allCode).2
  rw [List.length_take,Array.length_toList,Nat.min_eq_left (by unfold offset; omega)] at code
  have path := livePath h.layout (m := mem) (fp := n+4) (by omega)
    (trace code (by omega) (atFrame c x ptr) placed)
  have params : RefExpr.eval mem entry (paramCells 1) = some [x] := by
    change RefExpr.eval mem ⟨1+offset c,n+4,n+4⟩ [.deref ⟨.fp,-3⟩] = some [x]
    simp [RefExpr.eval,CellExpr.eval,CellRef.read,CellRef.addr,Registers.base,
      show addr (n+4) (-3) = some (n+1) from back (n+1) 3,
      show mem (n+1) = some x from atFrame c x ptr 0]
  have machine : Automatic.Run p c cert md h.report f [[x]] mem 1 entry final :=
    ⟨⟨_,h.entry,rfl⟩,loaded c x ptr,by unfold n at size; omega,fun _ => rfl,rfl,params,
      path.ret,path.frame,false,4,path.steps,fun i u hr => (path.safe i u hr).1,
      fun i u j comp hr => (path.safe i u hr).2 j comp⟩
  obtain ⟨ptr',out,ret,_⟩ := all_returns h machine
  have eq : some ptr = some ptr' := (show mem entry.fp = some ptr from atFrame c x ptr 3).symm.trans
    out.choice
  cases eq
  have pc : CellRef.read mem final ⟨.fp,-1⟩ = some (sentinel c) := by
    change (addr (n+4) (-1)).bind mem = _
    rw [show addr (n+4) (-1) = some (n+3) from back (n+3) 1]
    exact atFrame c x ptr 2
  have fp : CellRef.read mem final ⟨.fp,-2⟩ = some (sentinel c) := by
    change (addr (n+4) (-2)).bind mem = _
    rw [show addr (n+4) (-2) = some (n+2) from back (n+2) 2]
    exact atFrame c x ptr 1
  have step := halt out.ret pc fp
  rw [sentinel_val h] at step
  exact ⟨⟨h.entry,machine,path.steps,out.ret,atFrame c x ptr 1,atFrame c x ptr 2,step⟩,
    Automatic.finish path.steps step,out,ret⟩

/-- Prior logical assignments for our witness, up to the initial AP. -/
def prior (c : V1.Casm) (x : Felt) : Memory := fun j =>
  if j < c.bytecode.size+4 then Automatic.memoryAt (image c x (fresh c)) j else none

/-- The sentinel at the top of the stack is also reserved in this witness.
There are no other live objects in the witness heap. -/
def occupied (c : V1.Casm) : Nat → Prop :=
  reserved 1 c.bytecode.size (c.bytecode.size+4) (· = c.bytecode.size+7)

/-- For every field argument, a verified allocation, physical append, exact
Sierra result, machine trace through RET and explicit disjoint reservation.
The pre-append reservation is unusable again in the extended heap. -/
theorem execute (h : Verified p c cert md f) (x : Felt) :
    let ptr := fresh c
    let mem := Automatic.memoryAt (image c x ptr)
    let entry := Automatic.start c (offset c) [[x]]
    let final := last entry.pc entry.fp
    Automatic.Machine p c cert md f [[x]] (image c x ptr) 4 h.report (offset c) final ∧
      Casm.Run mem 5 entry (Automatic.exit final) ∧ Returned mem entry final ptr x ∧
      Returns (strictMeaning p md) ⟨mem,1+c.bytecode.size⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) [[x]]) [[ptr,ptr+1]] ∧
      Owned (prior c x) (occupied c) ptr.val 1 [] ∧
      Appended (prior c x) mem (occupied c) ptr ptr x 1 [] := by
  have place : Automatic.memoryAt (image c x (fresh c)) (fresh c).val = some x := by
    rw [fresh_val h]
    exact atFrame c x (fresh c) 7
  obtain ⟨machine,path,moved,returns⟩ := possible h place
  have free : Owned (prior c x) (occupied c) (fresh c).val 1 [] := by
    rw [fresh_val h,fresh_iff]
    have := h.size.2
    have lt : 2^64 < Math.Array.modulus := by decide
    refine ⟨by decide,by omega,?_⟩
    intro j hj
    simp only [occupied,reserved,prior]
    rw [ite_eq_right (by omega)]
    exact ⟨by omega,rfl⟩
  have before : Extends (prior c x) (Automatic.memoryAt (image c x (fresh c))) := by
    intro j v priorAt
    unfold prior at priorAt
    split at priorAt
    · exact priorAt
    · contradiction
  exact ⟨machine,path,moved,returns,free,allocated h machine.run moved.choice before free⟩

/-- A raw allocation can even return the address of the input cell. -/
def aliasInput (c : V1.Casm) := Felt.ofNat' (c.bytecode.size+1)

/-- This compatible trace executes RET for every field argument, but the
descriptor aliases the activation record, violating every fresh reservation. -/
theorem alias_possible (h : Verified p c cert md f) (x : Felt) :
    let ptr := aliasInput c
    let mem := Automatic.memoryAt (image c x ptr)
    let entry := Automatic.start c (offset c) [[x]]
    let final := last entry.pc entry.fp
    Automatic.Machine p c cert md f [[x]] (image c x ptr) 4 h.report (offset c) final ∧
      Casm.Run mem 5 entry (Automatic.exit final) ∧ Returned mem entry final ptr x ∧
      ∀ prior : Memory, ∀ other cap, ¬Owned prior
        (reserved 1 c.bytecode.size entry.fp other) ptr.val cap [] := by
  have eq : (aliasInput c).val = c.bytecode.size+1 := by
    have := h.size.2
    have lt : 2^64 < PRIME := by decide
    rw [aliasInput,Felt.val_ofNat',Nat.mod_eq_of_lt (by omega)]
  have place : Automatic.memoryAt (image c x (aliasInput c)) (aliasInput c).val = some x := by
    rw [eq]
    exact atFrame c x (aliasInput c) 0
  obtain ⟨machine,path,moved,_⟩ := possible h place
  refine ⟨machine,path,moved,?_⟩
  intro prior other cap free
  apply free.separate 0 free.positive
  rw [eq]
  exact .inr (.inl ⟨Nat.le_refl _,by change c.bytecode.size+1 < c.bytecode.size+7; omega⟩)




/-- The fresh witness satisfies the common checked-outcome execution
contract, including the word at the independently checked image index. -/
theorem execution (h : Verified p c cert md f) (x : Felt) :
    let entry := Automatic.start c (offset c) [[x]]
    AutomaticOutcome.Realized p c cert md f (image c x (fresh c)) 4 [[x]]
      h.report (fresh c) (some x) .payload (offset c) (last entry.pc entry.fp) := by
  obtain ⟨machine,_,out,_⟩ := execute h x
  have args : Automatic.Admissible p f [[x]] :=
    ⟨_,h.domains.1,.cons (.cons trivial .nil) .nil⟩
  obtain ⟨_,_,o,evaluated,⟨goal,post,allowed⟩,_⟩ :=
    AutomaticOutcome.progress h.accepted (List.of_mem_zip h.entry).1 args ⟨fun _ => none,0⟩
  rw [h.domains.2] at post
  cases post
  have eq : o = .payload := by cases o <;> first | rfl | contradiction
  subst o
  refine ⟨h.accepted,evaluated,machine,out.stack,?_⟩
  have bound : (fresh c).val < (image c x (fresh c)).size := by
    simp [fresh_val h,image,frame]
  have here : (image c x (fresh c))[(fresh c).val]? = some x := by
    rw [Array.getElem?_eq_getElem bound]
    simpa [Automatic.memoryAt,Array.getElem?_eq_getElem bound] using out.element
  have small := h.size.2
  have lt : 2^64 < PRIME := by decide
  change c.bytecode.size+7 ≤ (fresh c).val ∧ _
  exact ⟨by rw [fresh_val h]; omega,by rw [fresh_val h]; omega,bound,here⟩

/-- Strengthen every successful payload receipt for this exact helper.
The generic policy observes a checked cell. These actual instructions force
that cell to contain the original argument, for every compatible image. -/
theorem word_exact {o : Outcome} {img : Array Felt} {word : Option Felt} {n e : Nat} {r : Report}
    (h : Verified p c cert md f)
    (done : AutomaticOutcome.Realized p c cert md f img n [[x]] r ptr word o e t) :
    o = .payload ∧ n = 4 ∧ word = some x := by
  have result := Except.ok.inj (done.evaluated.symm.trans (execution h x).evaluated)
  subst o
  have eq := Except.ok.inj (done.accepted.symm.trans h.accepted)
  subst r
  obtain ⟨steps,_,q,moved⟩ := moves h done.machine.run done.machine.path
  refine ⟨rfl,steps,?_⟩
  have stack : [ptr,ptr+1] = [q,q+1] := Option.some.inj (done.result.symm.trans moved.stack)
  cases stack
  obtain ⟨_,_,bound,read⟩ := done.data
  rw [← read,Array.getElem?_eq_getElem bound]
  simpa [Automatic.memoryAt,Array.getElem?_eq_getElem bound] using moved.element

end HairyCairoChecker.Source.CompiledPayload
