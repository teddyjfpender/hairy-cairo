import HairyCairoChecker.LirSierra.Replay
import HairyCairoChecker.SierraCasm.Closed

/-! # Acceptance and composition at the post-placement boundary

The executable check compares the independently reconstructed stream and
function table by decidable equality. The two sides share the concrete
declaration vocabulary checked in Format.lean. Gas amounts are *not*
inputs of the block certificate. The simulation is universal in the
metadata subsequently supplied to the downstream checker.

This boundary starts **after** source elaboration, optimisation, ownership
and stack placement. Those passes are outside this result. The composition
theorem uses the downstream theorem's execution, total memory,
AP and range-check hypotheses. The stronger return-only result adds
semantic typing evidence. -/

namespace HairyCairoChecker.LirSierra

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

deriving instance DecidableEq for SBranch
deriving instance DecidableEq for SStmt
deriving instance DecidableEq for SFunc

/-- Both sides of a translation, before the final equality check. -/
structure Translation where
  /-- The user's exact Sierra input, parsed by the downstream reader. -/
  target : V1.Sierra
  /-- The independently reconstructed lowered blocks. -/
  source : Elaboration

private def readInputs (lir sierra cert : Json) (lh sh : String) : Except String Translation := do
  let p ← V1.Sierra.parse sierra
  let source ← replay p lir sierra cert lh sh
  return ⟨p,source⟩

/-- The executable kernel checks *all* statement operands, branch results,
targets, entry points, parameters and result types by structural equality. -/
def check (lir sierra cert : Json) (lh sh : String) : Except String Translation :=
  match readInputs lir sierra cert lh sh with
  | .error reason => .error reason
  | .ok v =>
    if v.source.rows = v.target.stmts ∧ v.source.functions = v.target.funcs then .ok v
    else .error "LIR: reconstructed instructions or function signatures differ"

/-- Interpreter input using the statements and entries generated from LIR
and the concrete declarations validated against that same document. -/
def Translation.reconstructed (v : Translation) : V1.Sierra :=
  { v.target with stmts := v.source.rows, funcs := v.source.functions }

/-- Semantics in block coordinates and typed source bindings. -/
def Translation.code (v : Translation) (md : Meta) : Core.Lir.Code :=
  Core.Lir.resolve v.source.layout (strictMeaning v.reconstructed md)

/-- The target used by a successful replay is exactly the downstream
parser's result on the same Sierra document. -/
theorem target_parsed {lir sierra cert : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra cert lh sh = .ok v) : V1.Sierra.parse sierra = .ok v.target := by
  unfold check at ok
  split at ok
  · cases ok
  · rename_i w parsed
    split at ok
    · cases ok
      unfold readInputs at parsed
      cases h : V1.Sierra.parse sierra with
      | error => simp [h, Bind.bind, Except.bind] at parsed
      | ok p =>
        cases e : replay p lir sierra cert lh sh <;>
          simp [h, e, Bind.bind, Except.bind, Pure.pure, Except.pure] at parsed
        cases parsed
        rfl
    · cases ok

/-- No assumption of translated code equality is required from the caller. -/
theorem exact_image {lir sierra cert : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra cert lh sh = .ok v) : v.reconstructed = v.target := by
  unfold check at ok
  split at ok
  · cases ok
  · split at ok
    · rename_i identical
      cases ok
      unfold Translation.reconstructed
      rw [identical.1, identical.2]
    · cases ok

/-- Every successful execution of the checked Sierra has a Lowered
execution from the same entry and values, with the same return tuple. -/
theorem backward {lir sierra cert : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra cert lh sh = .ok v) {md : Meta} {h : RunContext}
    {entry : Nat} {params : List Nat} {args vs : List Refine.Value}
    (run : Refine.Returns (strictMeaning v.target md) h entry (Env.ofList params args) vs) :
    let l := v.source.layout
    let g := l.scope entry
    Core.Lir.Returns (v.code md) h g (l.point entry)
      (Core.Lir.parameters (Core.Lir.names g params) args) vs := by
  dsimp only
  unfold Translation.code
  rw [exact_image ok, Core.Lir.parameters_related]
  exact Core.Lir.backward run _

/-- A precondition failure also has a finite witness using the same
Lowered bindings, block positions and effect context. -/
theorem backward_ill {lir sierra cert : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra cert lh sh = .ok v) {md : Meta} {h : RunContext}
    {entry : Nat} {params : List Nat} {args : List Refine.Value}
    (bad : Refine.IllTyped (strictMeaning v.target md) h entry (Env.ofList params args)) :
    let l := v.source.layout
    let g := l.scope entry
    Core.Lir.IllTyped (v.code md) h g (l.point entry)
      (Core.Lir.parameters (Core.Lir.names g params) args) := by
  dsimp only
  unfold Translation.code
  rw [exact_image ok, Core.Lir.parameters_related]
  exact Core.Lir.backward_ill bad _

/-- Composition under the same assumptions as the complete Sierra kernel.
A VM return gives either a matching Lowered return, or a reachable failed
primitive precondition in both Sierra and Lowered. No semantic typing
invariant is inferred from a structural receipt. -/
theorem check_sound {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : V1.Report) (accepted : checkComplete v.target c cert md = .ok r)
    (f : SFunc) (e : Nat) (hfe : (f, some e) ∈ v.target.funcs.zip cert.entries)
    (args : List Refine.Value) (hsizes : v.target.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat)
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc : s₀.pc = base + e) (hap : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    (enabled : Bool)
    (hrun : RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf v.target c cert md r.envs).RetPc base t.pc) (hfp : t.fp = s₀.fp)
    (hlimit : ∀ m u, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hrc : ∀ m u i comp, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.pc = base + pcOfCert cert i → i < v.target.stmts.size →
      compAt v.target c cert md r.envs i = some comp → RcHyp mem u comp) :
    let l := v.source.layout
    let g := l.scope f.entry
    let h : RunContext := ⟨mem, base + c.bytecode.toList.length⟩
    let ps := f.params.map (·.1)
    let store := Core.Lir.parameters (Core.Lir.names g ps) args
    (∃ vs, Core.Lir.Returns (v.code md) h g (l.point f.entry) store vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    (Core.Lir.IllTyped (v.code md) h g (l.point f.entry) store ∧
      Refine.IllTyped (strictMeaning v.target md) h f.entry (Env.ofList ps args)) := by
  obtain ⟨verified,whole⟩ := checkComplete_ok accepted
  rcases V1.check_sound v.target c cert md r verified whole f e hfe args hsizes
      mem base s₀ t N hload hbase htotal hpc hap hparams enabled hrun hfinal hfp hlimit hrc with
    ⟨vs,run,stack,fp⟩ | bad
  · exact .inl ⟨vs,backward ok run,stack,fp⟩
  · exact .inr ⟨backward_ill ok bad,bad⟩

/-- Compose successful Lowered replay with the **complete** downstream
kernel. A downstream certificate and semantic typing evidence are additional
inputs. A Lowered receipt by itself never claims them. -/
theorem check_sound_typed {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : V1.Report) (accepted : checkComplete v.target c cert md = .ok r)
    (f : SFunc) (e : Nat) (hfe : (f, some e) ∈ v.target.funcs.zip cert.entries)
    (args : List Refine.Value) (hsizes : v.target.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat)
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc : s₀.pc = base + e) (hap : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    (enabled : Bool)
    (hrun : RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf v.target c cert md r.envs).RetPc base t.pc) (hfp : t.fp = s₀.fp)
    (hlimit : ∀ m u, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hrc : ∀ m u i comp, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.pc = base + pcOfCert cert i → i < v.target.stmts.size →
      compAt v.target c cert md r.envs i = some comp → RcHyp mem u comp)
    (τ : Typing (strictMeaning v.target md) ⟨mem, base + c.bytecode.toList.length⟩)
    (initial : τ.holds f.entry (Env.ofList (f.params.map (·.1)) args)) :
    let l := v.source.layout
    let g := l.scope f.entry
    ∃ vs, Core.Lir.Returns (v.code md) ⟨mem, base + c.bytecode.toList.length⟩ g (l.point f.entry)
      (Core.Lir.parameters (Core.Lir.names g (f.params.map (·.1))) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  have result := check_sound ok c cert md r accepted f e hfe args hsizes
    mem base s₀ t N hload hbase htotal hpc hap hparams enabled hrun hfinal hfp hlimit hrc
  exact result.resolve_right (fun bad => τ.safe initial bad.2)

/-- `check_sound` with the range-check premise discharged by `V1.check_rc`: the downstream
kernel's range-check segment check passed (`Report.rcSegment`), and the AIR range-check builtin
contract `V1.RcAir` and, for a program that calls it, the runner's return word `V1.RcTail` (two
trusted assumptions) hold for the run. -/
theorem check_sound_segment {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : V1.Report) (accepted : checkComplete v.target c cert md = .ok r)
    (hseg : r.rcSegment = true)
    (f : SFunc) (e : Nat) (hfe : (f, some e) ∈ v.target.funcs.zip cert.entries)
    (args : List Refine.Value) (hsizes : v.target.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat)
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc : s₀.pc = base + e) (hap : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    (enabled : Bool)
    (hrun : RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf v.target c cert md r.envs).RetPc base t.pc) (hfp : t.fp = s₀.fp)
    (hlimit : ∀ m u, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hN : N < 2 ^ 64) (hair : V1.RcAir v.target f mem s₀ t)
    (htail : V1.RcTail r c mem base) :
    let l := v.source.layout
    let g := l.scope f.entry
    let h : RunContext := ⟨mem, base + c.bytecode.toList.length⟩
    let ps := f.params.map (·.1)
    let store := Core.Lir.parameters (Core.Lir.names g ps) args
    (∃ vs, Core.Lir.Returns (v.code md) h g (l.point f.entry) store vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    (Core.Lir.IllTyped (v.code md) h g (l.point f.entry) store ∧
      Refine.IllTyped (strictMeaning v.target md) h f.entry (Env.ofList ps args)) := by
  obtain ⟨verified,whole⟩ := checkComplete_ok accepted
  exact check_sound ok c cert md r accepted f e hfe args hsizes mem base s₀ t N hload (by omega)
    htotal hpc hap hparams enabled hrun hfinal hfp hlimit
    (V1.check_rc verified whole hseg hfe hload hbase htotal hpc hap hrun hfinal hfp hlimit hN hair htail)

/-- `check_sound_typed` with the range-check premise discharged by `V1.check_rc`. -/
theorem check_sound_typed_segment {lir sierra witness : Json} {lh sh : String} {v : Translation}
    (ok : check lir sierra witness lh sh = .ok v) (c : V1.Casm) (cert : Cert)
    (md : Meta) (r : V1.Report) (accepted : checkComplete v.target c cert md = .ok r)
    (hseg : r.rcSegment = true)
    (f : SFunc) (e : Nat) (hfe : (f, some e) ∈ v.target.funcs.zip cert.entries)
    (args : List Refine.Value) (hsizes : v.target.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat)
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc : s₀.pc = base + e) (hap : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    (enabled : Bool)
    (hrun : RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf v.target c cert md r.envs).RetPc base t.pc) (hfp : t.fp = s₀.fp)
    (hlimit : ∀ m u, RunS mem ((annotOf v.target c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hN : N < 2 ^ 64) (hair : V1.RcAir v.target f mem s₀ t)
    (htail : V1.RcTail r c mem base)
    (τ : Typing (strictMeaning v.target md) ⟨mem, base + c.bytecode.toList.length⟩)
    (initial : τ.holds f.entry (Env.ofList (f.params.map (·.1)) args)) :
    let l := v.source.layout
    let g := l.scope f.entry
    ∃ vs, Core.Lir.Returns (v.code md) ⟨mem, base + c.bytecode.toList.length⟩ g (l.point f.entry)
      (Core.Lir.parameters (Core.Lir.names g (f.params.map (·.1))) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨verified,whole⟩ := checkComplete_ok accepted
  exact check_sound_typed ok c cert md r accepted f e hfe args hsizes mem base s₀ t N hload (by omega)
    htotal hpc hap hparams enabled hrun hfinal hfp hlimit
    (V1.check_rc verified whole hseg hfe hload hbase htotal hpc hap hrun hfinal hfp hlimit hN hair htail) τ initial

end HairyCairoChecker.LirSierra
