import MeteredCounterMemory

/-! Turn a counter-specific finite plan into a real checked trace.
These are progress lemmas, independent from any arbitrary-trace proof. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Route
set_option maxRecDepth 8192

variable {t : Route} {m : Store} {q : Request} {e : Entry} {r : Receipt}
local notation "wit" => t.fixture q e r
local notation "c" => statement q e r wit

/-- A convenient extensional representation even for open symbolic words. -/
def Matches (f : MemoryView) (bs : Array Trace.Binding) : Prop :=
  bs.toList.map (fun x => f x.address) = bs.toList.map (fun x => some x.value)

theorem matches_iff (f : MemoryView) (bs : Array Trace.Binding) :
    Matches f bs ↔ ∀ x ∈ bs, f x.address = some x.value := by
  simp [Matches,List.map_inj_left]

private theorem matches_mem {f : MemoryView} {bs : Array Trace.Binding}
    (h : Matches f bs) (read : m.read = f) : publicMatches m bs := by
  simpa only [publicMatches,Array.all_eq_true_iff_forall_mem,read,beq_iff_eq] using (matches_iff ..).mp h

/-- A run reaches the original statement's terminal AP. -/
def Walked (t : Route) (q : Request) (e : Entry) (r : Receipt) : Prop :=
  ∀ (m : Store) (cpuStatement : Statement), cpuStatement.programBase = ⟨0,0⟩ → cpuStatement.program = image contract →
    cpuStatement.final = exitReg t.stack.size → m.read = t.view q r → checkSteps cpuStatement m (initial e) t.path

def Issued (t : Route) (q : Request) (e : Entry) (r : Receipt) : Prop :=
  ∀ m : Store, m.read = t.view q r →
    issued m q.ctx r.stop 0 (visits contract.sites (t.fixture q e r).fixture) r.ops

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
  first : Matches (t.view q r) (inputs q e)
  final : Matches (t.view q r) (outputs e r (t.fixture q e r))
  effects : close q.before r.ops r.outcome = some r.after
  closed : (r.ops.filter Op.edge).isEmpty
  cpu : t.Walked q e r
  syscalls : t.Issued q e r

private theorem binding (h : t.Obligations q e r) :
    (c).builtins = [(Port.rc.name,Port.rc.binding t.checks.size (t.stack.size-5-1))] := by
  change bindings e r (wit).fixture.final.ap = _
  rw [h.last,bindings,h.port,h.used]
  rfl

private theorem header (h : t.Obligations q e r) : (c).header (wit).fixture := by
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

theorem complete (h : t.Obligations q e r) : Metered.check q e r wit = true := by
  obtain ⟨m,write,data⟩ := Segments.install (f := (wit).fixture) (fits h.small) rfl
  have read : m.read = t.view q r := data
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.closed,⟨⟨h.gate,h.shape⟩,h.effects⟩,?_⟩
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
  refine ⟨header h,⟨⟨⟨⟨full read _ rfl prog,matches_mem h.first read⟩,
    matches_mem h.final read⟩,range read h.small.rcSize h.range h.stopCell⟩,path⟩,?_⟩
  apply host read h.target h.stop h.payload
  rw [h.target]
  exact h.syscalls m read

/-- Read the actual allocated stop word when proving a symbolic public
output, rather than reducing a symbolic builtin count. -/
theorem stops (port : e.ports = [.rc]) {n : Nat} (used : r.used = [n]) (ap : Nat) :
    ((bindings e r ap).toArray.map (fun b => Value.relocatable b.2.stop)) =
      #[ptr 2 n] := by
  rw [bindings,port,used]
  have stop : ∀ k, (Port.rc.binding n k).stop = ⟨2,n⟩ := fun k =>
    Builtin.RangeCheck.stop .standard ⟨2,n,n,some ⟨1,k⟩⟩
  change #[Value.relocatable (Port.rc.binding n (ap-5-1)).stop] = _
  rw [stop]
  rfl

#print axioms matches_iff
#print axioms complete
#print axioms stops
end MeteredCounter.Route
