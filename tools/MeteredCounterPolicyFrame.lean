import MeteredCounterPolicyStage

/-! An open parent issues one child call. This constructor proves only
the VM frame, leaving the actual call to be justified by Metered.pair.
It uses the same memory, builtin and host lemmas as the closed routes. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.OpenParent

set_option maxRecDepth 8192

variable {t : Route} {m : Store} {q : Request} {e : Entry} {r : Receipt}
local notation "wit" => t.fixture q e r
local notation "c" => statement q e r wit

private theorem matches_mem {f : MemoryView} {bs : Array Trace.Binding}
    (h : Route.Matches f bs) (read : m.read = f) : publicMatches m bs := by
  simpa only [publicMatches,Array.all_eq_true_iff_forall_mem,read,beq_iff_eq] using (Route.matches_iff ..).mp h

/-- The entry and return tuples, fee and exact journal projection all
bind the same request, receipt and final pointer. -/
structure Obligations (t : Route) (q : Request) (e : Entry) (r : Receipt) : Prop where
  target : q.cls = contract
  gate : admitCall q = .enter e q.gas
  reg : RegistersValid (initial e)
  port : e.ports = [.rc]
  used : r.used = [t.checks.size]
  stop : t.sys.size = r.stop
  small : t.Finite q r
  range : ∀ x ∈ t.checks, x < 2^128
  stopCell : t.stack[t.stack.size-5-1]? = some (ptr 2 t.checks.size)
  payload : ∀ x ∈ r.outcome.words, x < feltModulus
  last : (t.fixture q e r).fixture.final = exitReg t.stack.size
  shape : Metered.shape q e r (t.fixture q e r)
  first : Route.Matches (t.view q r) (inputs q e)
  final : Route.Matches (t.view q r) (outputs e r (t.fixture q e r))
  effects : close q.before r.ops r.outcome = some r.after
  cpu : t.Walked q e r
  syscalls : t.Issued q e r

private theorem binding (h : Obligations t q e r) :
    (c).builtins = [(Port.rc.name,Port.rc.binding t.checks.size (t.stack.size-5-1))] := by
  change bindings e r (wit).fixture.final.ap = _
  rw [h.last,bindings,h.port,h.used]
  rfl

private theorem header (h : Obligations t q e r) : (c).header (wit).fixture := by
  have finish : (c).final = exitReg t.stack.size := by
    change exitReg (wit).fixture.final.ap = _
    rw [h.last]; rfl
  have program : (c).program = image contract := congrArg image h.target
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Statement.separate,binding h,
    program,finish,h.last]
  have nodup : [Port.rc.name].Nodup := by simp
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  repeat' first | exact True.intro | rfl | exact nodup | exact h.reg | exact zero | apply And.intro

theorem complete (h : Obligations t q e r) : frame q e r wit = true := by
  obtain ⟨m,write,data⟩ := Segments.install (f := (wit).fixture) (Route.fits h.small) rfl
  have read : m.read = t.view q r := data
  unfold frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨h.gate,h.shape⟩,h.effects⟩,?_⟩
  unfold checkWith
  rw [write]
  simp only [Bool.and_eq_true,binding h]
  have prog : (c).program = image contract := congrArg image h.target
  have last : (c).final = exitReg t.stack.size := by
    change exitReg (wit).fixture.final.ap = _
    rw [h.last]; rfl
  have path := h.cpu m c rfl prog last read
  have rows : (wit).fixture.successors.toList = t.path := List.toList_toArray
  rw [rows]
  refine ⟨header h,⟨⟨⟨⟨Route.full read _ rfl prog,matches_mem h.first read⟩,
    matches_mem h.final read⟩,Route.range read h.small.rcSize h.range h.stopCell⟩,path⟩,?_⟩
  apply Route.host read h.target h.stop h.payload
  rw [h.target]
  exact h.syscalls m read

#print axioms complete
end MeteredCounter.Callback.OpenParent
