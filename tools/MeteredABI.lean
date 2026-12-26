import CairoVM.Contracts.MeteredProgress
import Lean.Data.Json

/-! Checked class boundary on the Cairo VM Lean toolchain. The class
reader supplies nominal Sierra type trees, with each generic argument
preserved in order. The proof concerns the wrapper ABI. It cannot assert
that the body is total or satisfies an independent application predicate. -/
open CairoVM CairoVM.Contracts
namespace MeteredABI
open Metered

/-- Preorder tokens with the number of children, so neither grouping
nor nominal identities are lost when linearizing a signature. -/
structure Token where
  generic : String
  identity : List Nat
  children : Nat
  deriving DecidableEq, Lean.FromJson

abbrev Shape := List Token

def scalarType (name : String) : Shape := [⟨name,[],0⟩]
def tuple : List Nat := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]
def arrayFelt : Shape := ⟨"Array",[],1⟩ :: scalarType "felt252"
def calldata : Shape :=
  ⟨"Struct",[3300335458,1649952866,1586379173,11667290,4275777335,629657412,779741659,29027239],1⟩ ::
    ⟨"Snapshot",[],1⟩ :: arrayFelt

def panicResult : Shape :=
  [⟨"Enum",[2427169254,4171638567,3196828207,1198346347,11934289,1525052596,1102648067,10039750],2⟩,
   ⟨"Struct",tuple,1⟩] ++ calldata ++
  [⟨"Struct",tuple,2⟩,
   ⟨"Struct",[2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629],0⟩] ++
  arrayFelt

def implicitType (port : Port) : Shape := scalarType (match port with
  | .rc => "RangeCheck"
  | .pedersen => "Pedersen"
  | .bitwise => "Bitwise"
  | .ecOp => "EcOp"
  | .poseidon => "Poseidon"
  | .rc96 => "RangeCheck96"
  | .addMod => "AddMod"
  | .mulMod => "MulMod"
  | .arena => "SegmentArena")

def implicits (e : Entry) := e.ports.map implicitType ++ [scalarType "GasBuiltin",scalarType "System"]

structure Signature where
  parameters : List Shape
  returns : List Shape
  deriving Lean.FromJson

def Matches (s : Signature) (e : Entry) :=
  s.parameters = implicits e ++ [calldata] ∧ s.returns = implicits e ++ [panicResult]

instance (s : Signature) (e : Entry) : Decidable (Matches s e) := by unfold Matches; infer_instance

def validate (table : List (Entry × Signature)) : Bool :=
  decide (table.map (fun p => (p.1.kind,p.1.selector))).Nodup &&
  table.all (fun p => decide (Matches p.2 p.1))

def accepts (table : List (Entry × Signature)) (q : Request) (e : Entry)
    (r : Receipt) (w : Witness) :=
  validate table && decide (q.cls.entries = table.map Prod.fst) && frame q e r w

variable {table : List (Entry × Signature)} {q : Request} {e : Entry} {r : Receipt} {w : Witness}

theorem signature (ok : accepts table q e r w = true) :
    ∃ s, (e,s) ∈ table ∧ Matches s e := by
  simp only [accepts,validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨_,types⟩,rows⟩,run⟩ := ok
  obtain ⟨_,cert⟩ := frame_sound run
  have mem : e ∈ q.cls.entries := (List.mem_filter.mp (show e ∈ q.rows by simp [cert.dispatch])).1
  rw [rows] at mem
  obtain ⟨⟨entry,s⟩,hs,rfl⟩ := List.mem_map.mp mem
  exact ⟨s,hs,types _ hs⟩

/-- The actual caller's full calldata, every builtin and the complete
typed return or panic payload are interpreted in one immutable VM memory. -/
theorem typed_outcome (ok : accepts table q e r w = true) :
    (∃ s, (e,s) ∈ table ∧ Matches s e) ∧
    ∃ m, Certified q e r w m ∧
      (∀ i : Fin q.args.size, m.read ⟨4,i.val⟩ = some (.felt q.args[i])) ∧
      (∀ b ∈ (bindings e r w.fixture.final.ap).map Prod.snd, b.Valid m.read) ∧
      (∀ i : Fin r.outcome.words.length,
        scalar m ⟨w.lo.segment,w.lo.offset+i.val⟩ = some r.outcome.words[i]) ∧
      ((m.read ⟨1,w.fixture.final.ap-3⟩ = some (word 0) ∧ r.outcome.panic = false ∧
        replay q.before r.ops = some r.after ∧
        r.after.events = q.before.events ++ r.ops.filterMap Op.publication ∧
        ∀ k ∉ r.ops.filterMap Op.key, r.after.get k = q.before.get k) ∨
       (m.read ⟨1,w.fixture.final.ap-3⟩ = some (word 1) ∧ r.outcome.panic = true ∧
        r.after = q.before ∧ ∃ t, replay q.before r.ops = some t)) := by
  obtain ⟨m,c⟩ := frame_sound (Bool.and_eq_true_iff.mp ok).2
  refine ⟨signature ok,m,c,?_,c.execution.builtins,c.payload,?_⟩
  · intro i
    apply c.execution.inputs ⟨⟨4,i.val⟩,.felt q.args[i]⟩
    refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
      (.inl (Array.mem_append.mpr (.inr ?_)))))))
    exact Array.mem_mapIdx.mpr ⟨i.val,by simp,by simp⟩
  · have h := c.tag
    cases status : r.outcome.panic with
    | false => rw [status] at h; exact .inl ⟨h,rfl,c.onSuccess status⟩
    | true => rw [status] at h; exact .inr ⟨h,rfl,c.onPanic status⟩

/-- Even a call with no assumed honest hint oracle has this existence
result once a class-specific local step invariant is supplied. -/
theorem progress {m live} (wellFormed : validate table)
    (bound : q.cls.entries = table.map Prod.fst) (steps : Progress q e m live) :
    ∃ r w, accepts table q e r w ∧ check q e r w ∧ r.steps ≤ 4096 := by
  obtain ⟨r,w,ok,limit⟩ := steps.exists_checked
  exact ⟨r,w,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨wellFormed,decide_eq_true bound⟩,(Bool.and_eq_true_iff.mp ok).2⟩,ok,limit⟩

/-- The empty-registry probes without a syscall can vary address,
caller and every initial storage cell without changing the result. -/
theorem silent {s : World} {caller owner : Nat} (ok : accepts table q e r w = true)
    (empty : r.ops = []) (valid : (recontext q caller owner s).valid e = true) :
    accepts table (recontext q caller owner s) e {r with after := s} w = true := by
  obtain ⟨header,run⟩ := Bool.and_eq_true_iff.mp ok
  have closed : check q e r w = true := Bool.and_eq_true_iff.mpr ⟨by simp [empty],run⟩
  have next := portable closed empty caller owner s valid
  exact Bool.and_eq_true_iff.mpr ⟨header,(Bool.and_eq_true_iff.mp next).2⟩


namespace Controls
private def selected : Entry := ⟨.external,3,0,[.pedersen,.rc]⟩
private def parameters := [scalarType "Pedersen",scalarType "RangeCheck",
  scalarType "GasBuiltin",scalarType "System"]
private def good : Signature := ⟨parameters ++ [calldata],parameters ++ [panicResult]⟩

-- Identity, child count and argument order are semantic, even when
-- removing these checks leaves the number of VM stack words unchanged.
example : validate [(selected,good)] = true := by decide
example : validate [(selected,good),(selected,good)] = false := by decide
example : validate [({selected with ports := [.rc,.pedersen]},good)] = false := by decide
example : validate [(selected,{good with parameters := parameters ++ [arrayFelt]})] = false := by
  decide
example : validate [(selected,{good with returns := parameters ++
    [⟨"Enum",[],2⟩ :: panicResult.drop 1]})] = false := by decide
example : validate [(selected,{good with returns := parameters ++
    [panicResult.take 1 ++ [⟨"Struct",tuple,2⟩] ++ panicResult.drop 2]})] = false := by decide
example : validate [(selected,{good with returns := parameters ++ [calldata]})] = false := by
  decide
end Controls

#print axioms signature
#print axioms typed_outcome
#print axioms progress
#print axioms silent
end MeteredABI
