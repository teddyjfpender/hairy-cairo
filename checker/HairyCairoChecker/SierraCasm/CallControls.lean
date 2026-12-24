import HairyCairoChecker.SierraCasm.CallCounted

/-! # Controls for the meaning of a call site

One small program with a real run shows that the premises of `Annot.ValidC.callFrom` can hold
together, with an argument, a result, a caller value kept across the call and a stack that grows.
Each broken variant has the same kind of run and violates the conclusion, so `Annot.ValidC` cannot
hold for it. The last programs only call themselves or each other: their calls satisfy every check
and never return.
-/

namespace HairyCairoChecker.V1.CallControls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-! ## The program -/

/-- `x ↦ x + k`. -/
def plus (k : Int) : LibfuncSem where
  branches := 1
  pre ins := ∃ x, ins = [[x]]
  rel b ins outs := b = 0 ∧ ∃ x, ins = [[x]] ∧ outs = [[x + Felt.ofInt k]]

/-- `[ap] = [fp + o] + k; ap++`. -/
def adder (o k : Int) : Compiled :=
  ⟨[⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, o⟩ (.imm k)), true⟩], [⟨.fallthrough, 1, 1, [stackRef 1]⟩], 0, none⟩

/-- `[ap] = [fp + o]; ap++`. -/
def copy (o : Int) : Compiled :=
  ⟨[⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, o⟩), true⟩], [⟨.fallthrough, 1, 1, [stackRef 1]⟩], 0, none⟩

theorem adder_ok {o k : Int}
    (built : storeTempImpl [[.binOp .add ⟨.fp, o⟩ (.imm k)]] = some (adder o k)) :
    (adder o k).Implements (plus k) [[.deref ⟨.fp, o⟩]] := by
  intro mem s t n vals set run out
  obtain ⟨x, rfl⟩ := set.typed
  have cell : CellRef.read mem s ⟨.fp, o⟩ = some x := by
    obtain ⟨y, hy, eq⟩ := evalRefs_single_deref.mp set.inputs
    cases eq
    exact hy
  have inputs : evalRefs mem s [[.binOp .add ⟨.fp, o⟩ (.imm k)]] = some [[x + Felt.ofInt k]] := by
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, cell]
  obtain ⟨b, outs, br, hb, pc, ap, fp, steps, ev, rfl, v, eq, rfl⟩ :=
    storeTempImpl_sound built mem s t n [[x + Felt.ofInt k]]
      { loaded := set.loaded, pcBound := set.pcBound, apBound := set.apBound
        exitsOutside := set.exitsOutside, inputs := inputs, typed := ⟨_, rfl⟩, rc := set.rc
        total := set.total } run out
  cases eq
  exact ⟨0, _, br, hb, pc, ap, fp, steps, ev, rfl, x, rfl, rfl⟩

/-- What a variant can change. Every field but `code` is a claim about the code. -/
structure Plan where
  /-- The parameter cell that the callee's code reads. -/
  slot : Int := -3
  /-- The Sierra callee of the call. -/
  callee : Nat := 4
  /-- The claimed `ap` change of the callee. -/
  grows : Nat := 1
  /-- The claimed cell of the call's result. -/
  result : Int := -1

/-- `main(z, x)`: push `x`, call `g`, push `z`, return the result and `z`. `g(b)` returns `b + 1`. `h(b)`,
which no code calls, returns `b + 2`. -/
def stmtOf (d : Plan) : Nat → Option PStmt
  | 0 => some (.invoke (fun _ => identity) [1] [(1, [2])])
  | 1 => some (.call d.callee [5] [2] [3])
  | 2 => some (.invoke (fun _ => identity) [0] [(3, [4])])
  | 3 => some (.ret [3, 4])
  | 4 => some (.invoke (fun _ => plus 1) [5] [(5, [6])])
  | 5 => some (.ret [6])
  | 6 => some (.invoke (fun _ => plus 2) [5] [(7, [6])])
  | 7 => some (.ret [6])
  | _ => none

/-- The code of each invocation. -/
def compOf (d : Plan) : Nat → Option Compiled
  | 0 => some (copy (-3))
  | 2 => some (copy (-4))
  | 4 => some (adder d.slot 1)
  | 6 => some (adder (-3) 2)
  | _ => none

/-- The references of each statement. -/
def envOf (d : Plan) : Nat → Option (Refine.Env RefExpr)
  | 0 => some [(0, [.deref ⟨.fp, -4⟩]), (1, [.deref ⟨.fp, -3⟩])]
  | 1 => some [(2, [.deref ⟨.ap, -1⟩]), (0, [.deref ⟨.fp, -4⟩])]
  | 2 => some [(3, [.deref ⟨.ap, d.result⟩]), (0, [.deref ⟨.fp, -4⟩])]
  | 3 => some [(4, [.deref ⟨.ap, -1⟩]), (3, [.deref ⟨.ap, d.result - 1⟩])]
  | 4 => some [(5, [.deref ⟨.fp, d.slot⟩])]
  | 5 | 7 => some [(6, [.deref ⟨.ap, -1⟩])]
  | 6 => some [(5, [.deref ⟨.fp, -3⟩])]
  | _ => none

/-- The frame facts of each statement. -/
def frmOf (d : Plan) : Nat → Option Frm
  | 0 => some ⟨[1, 1], some (4 + d.grows), some 0⟩
  | 1 => some ⟨[1, 1], some (4 + d.grows), some 1⟩
  | 2 => some ⟨[1, 1], some (4 + d.grows), some (3 + d.grows)⟩
  | 3 => some ⟨[1, 1], some (4 + d.grows), some (4 + d.grows)⟩
  | 4 => some ⟨[1], some d.grows, some 0⟩
  | 5 => some ⟨[1], some d.grows, some 1⟩
  | 6 => some ⟨[1], some 1, some 0⟩
  | 7 => some ⟨[1], some 1, some 1⟩
  | _ => none

/-- The words of the program. The `call` always goes to `g`. -/
def wordsFor (d : Plan) : List Int :=
  wordsOf ((copy (-3)).code ++ [callInstr 4] ++ (copy (-4)).code ++ [retInstr] ++
    (adder d.slot 1).code ++ [retInstr] ++ (adder (-3) 2).code ++ [retInstr])

/-- The annotated program. -/
def program (d : Plan) : Annot where
  n := 8
  stmt := stmtOf d
  pcOf i := [0, 1, 3, 4, 5, 7, 8, 10][i]?.getD 11
  words := wordsFor d
  env := envOf d
  comp := compOf d
  frm := frmOf d

private theorem slice_of {ws : List Int} {a : Nat} {vs : List Int}
    (h : (decide (a + vs.length ≤ ws.length) && (ws.drop a).take vs.length == vs) = true) : Slice ws a vs := by
  simpa [Slice] using h

private theorem off_of {o d o' : Option Nat} (h : offStepB o d o' = true) : OffStep o d o' := offStepB_ok h

/-- One stored cell keeps the promise of a fall-through invocation. -/
private theorem store_ok {A : Annot} {i : Nat} {sem : LibfuncSem} {arg res : Nat} {co : Compiled}
    {E E' : Refine.Env RefExpr} {ins : List RefExpr} {f f' : Frm}
    (st : A.stmt i = some (.invoke (fun _ => sem) [arg] [(i + 1, [res])]))
    (comp : A.comp i = some co) (shape : co.branches = [⟨.fallthrough, 1, 1, [stackRef 1]⟩])
    (env : A.env i = some E) (get : E.get [arg] = some ins) (ok : co.Implements sem ins)
    (code : Slice A.words (A.pcOf i) (wordsOf co.code)) (lt : i + 1 < A.n)
    (env' : A.env (i + 1) = some E')
    (sub : subB E' (((Refine.Env.drop E [arg]).map (RefExpr.shift 1)).setAll [res] [stackRef 1]) = true)
    (frm : A.frm i = some f) (frm' : A.frm (i + 1) = some f')
    (keeps : f'.ret = f.ret ∧ f'.apRet = f.apRet ∧ offStepB f.apOff (some 1) f'.apOff = true) :
    A.StmtOkC i := by
  unfold Annot.StmtOkC
  rw [st]
  refine ⟨E, co, ins, none, env, comp, get, ⟨none, rfl, fun _ => ok.heap⟩, code, by simp [shape], ?_⟩
  intro b br t xs hb hx
  rw [shape] at hb
  cases b with
  | succ b => simp at hb
  | zero =>
    cases hb
    cases hx
    exact ⟨⟨lt, rfl, rfl, E', env', subB_sub sub⟩, f, f', frm, frm', keeps.1, keeps.2.1, off_of keeps.2.2⟩

private theorem ret_ok {A : Annot} {i : Nat} {args : List Nat} {E : Refine.Env RefExpr}
    {rs : List RefExpr} {f : Frm} (st : A.stmt i = some (.ret args)) (env : A.env i = some E)
    (get : E.get args = some rs) (stack : rs.flatten = stackRef rs.flatten.length)
    (code : Slice A.words (A.pcOf i) retInstr.words) (frm : A.frm i = some f)
    (sizes : rs.map List.length = f.ret) (ap : f.apRet = f.apOff) : A.StmtOkC i := by
  unfold Annot.StmtOkC
  rw [st]
  exact ⟨E, rs, f, env, get, stack, code, frm, sizes, fun d hd => ap ▸ hd⟩

/-- The program as compiled. -/
def good : Plan := {}

/-- Every check holds for it. -/
theorem good_valid : (program good).ValidC where
  layout := by decide +kernel
  inWords := by decide +kernel
  stmts := by
    intro i hi
    have hi : i < 8 := hi
    match i, hi with
    | 0, _ =>
      exact store_ok rfl rfl rfl rfl rfl (storeTempImpl_sound (by decide +kernel))
        (slice_of (by decide +kernel)) (by decide) rfl (by decide +kernel) rfl rfl (by decide +kernel)
    | 1, _ =>
      exact ⟨_, _, 4, [paramCells 1], _, [stackRef 1], _, rfl, rfl, by decide +kernel, by decide +kernel,
        slice_of (by decide +kernel), by decide +kernel, by decide, by decide, by decide +kernel, rfl,
        ⟨_, rfl, subB_sub (by decide +kernel)⟩, rfl, .inr rfl,
        ⟨_, _, rfl, rfl, rfl, rfl, off_of (by decide +kernel)⟩, by decide +kernel, rfl, rfl, rfl,
        subB_sub (by decide +kernel)⟩
    | 2, _ =>
      exact store_ok rfl rfl rfl rfl rfl (storeTempImpl_sound (by decide +kernel))
        (slice_of (by decide +kernel)) (by decide) rfl (by decide +kernel) rfl rfl (by decide +kernel)
    | 3, _ => exact ret_ok rfl rfl rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl rfl rfl
    | 4, _ =>
      exact store_ok rfl rfl rfl rfl rfl (adder_ok (by decide +kernel))
        (slice_of (by decide +kernel)) (by decide) rfl (by decide +kernel) rfl rfl (by decide +kernel)
    | 5, _ => exact ret_ok rfl rfl rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl rfl rfl
    | 6, _ =>
      exact store_ok rfl rfl rfl rfl rfl (adder_ok (by decide +kernel))
        (slice_of (by decide +kernel)) (by decide) rfl (by decide +kernel) rfl rfl (by decide +kernel)
    | 7, _ => exact ret_ok rfl rfl rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl rfl rfl
    | i + 8, h => exact absurd h (by omega)

/-! ## Its run -/

/-- Code from address 1, then `z = 40`, `x = 6`, the outer frame and return address, the pushed `x`, the
call's two saved cells, the callee's result `y` and the pushed `z`. -/
def image (d : Plan) (y : Int) : Array Felt :=
  (((0 :: wordsFor d) ++ [40, 6, 16, 9, 6, 16, 4, y, 40]).map Felt.ofInt).toArray

/-- Memory of the run. -/
abbrev memory (d : Plan) (y : Int) : Memory := Automatic.memoryAt (image d y)

/-- At the `call`. -/
def before : Registers := ⟨2, 17, 16⟩
/-- At the callee's entry. -/
def entered : Registers := ⟨6, 19, 19⟩
/-- At the callee's `ret`. -/
def leaving : Registers := ⟨8, 20, 19⟩
/-- Back in the caller. -/
def after : Registers := ⟨4, 20, 16⟩

/-- The run of one variant, computed and checked by the VM relation. -/
def Runs (d : Plan) (y : Int) : Prop :=
  (Automatic.hop (memory d y) before).map Subtype.val = some entered ∧
  (Automatic.replay (program d) (image d y) 19 21 1 entered).map Subtype.val = some leaving ∧
  (Automatic.hop (memory d y) leaving).map Subtype.val = some after

private instance (d : Plan) (y : Int) : Decidable (Runs d y) := by unfold Runs; infer_instance

private theorem value {α : Type} {P : α → Prop} {x : Option (Subtype P)} {a : α}
    (h : x.map Subtype.val = some a) : P a := by
  obtain ⟨⟨b, hb⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hb

variable {d : Plan} {y : Int}

theorem window (h : Runs d y) :
    (program d).Window (memory d y) false 1 1 1 before entered leaving after :=
  have path := value h.2.1
  ⟨rfl, by decide, value h.1, path.steps, path.ret, path.frame, value h.2.2⟩

theorem bounds (h : Runs d y) : (program d).Bounds (memory d y) false 1 entered :=
  have path := value h.2.1
  ⟨fun m x r => (path.safe m x r).1, fun m x j co r pc lt hc => (path.safe m x r).2 j co pc lt hc⟩

/-- The caller's Sierra environment at the call. -/
def V : Refine.Env Refine.Value := [(2, [6]), (0, [40])]

/-- The machine state is right for it. -/
theorem right (cells : memory d y 16 = some 6 ∧ memory d y 12 = some 40) :
    ∃ E, (program d).env 1 = some E ∧ Agree (memory d y) before E V := by
  refine ⟨_, rfl, ?_⟩
  intro x r hr
  simp only [Refine.Env.find?] at hr
  split at hr
  · cases hr
    subst x
    exact ⟨[6], rfl, by simp [RefExpr.eval, CellExpr.eval, CellRef.read, CellRef.addr, Registers.base, before, addr, cells.1]⟩
  · split at hr
    · cases hr
      subst x
      exact ⟨[40], rfl, by simp [RefExpr.eval, CellExpr.eval, CellRef.read, CellRef.addr, Registers.base, before, addr, cells.2]⟩
    · cases hr

private theorem loaded (h : Automatic.loadTest (memory d y) 1 (program d).words = true) :
    Loaded (memory d y) 1 (program d).words := Automatic.loaded h

/-- The claim for the argument `6` that the caller passes in this run. -/
abbrev Claim (d : Plan) (y : Int) : Prop :=
  (program d).Answers (program d).stmt (memory d y) 1 1 d.callee [5] [2] [3] before entered leaving after [[6]]

/-- All premises hold in a run of `d`. Then a valid annotation gives the claim. -/
theorem claim_of_valid (valid : (program d).ValidC) (run : Runs d y)
    (load : Automatic.loadTest (memory d y) 1 (program d).words = true)
    (cells : memory d y 16 = some 6 ∧ memory d y 12 = some 40) (small : 1 + (program d).words.length < 2 ^ 64) :
    Claim d y := by
  obtain ⟨vals, get, ans⟩ := valid.callFrom (loaded load) small (fun _ => rfl) rfl (show 1 < 8 by decide)
    (window run) (bounds run) (right cells)
  cases get
  exact ans

/-- What `g` returns. -/
private theorem g_returns {H : RunContext} {x : Felt} {vs : List Refine.Value}
    (h : Returns (stmtOf d) H 4 (Refine.Env.ofList [5] [[x]]) vs) : vs = [[x + Felt.ofInt 1]] := by
  cases h with
  | ret st => cases st
  | call st => cases st
  | invoke st get _ rel br _ rest =>
    cases st; cases get
    obtain ⟨rfl, z, eq, rfl⟩ := rel
    cases eq; cases br
    cases rest with
    | ret st get => cases st; cases get; rfl
    | call st => cases st
    | invoke st => cases st

/-- What `h` returns. -/
private theorem h_returns {H : RunContext} {x : Felt} {vs : List Refine.Value}
    (h : Returns (stmtOf d) H 6 (Refine.Env.ofList [5] [[x]]) vs) : vs = [[x + Felt.ofInt 2]] := by
  cases h with
  | ret st => cases st
  | call st => cases st
  | invoke st get _ rel br _ rest =>
    cases st; cases get
    obtain ⟨rfl, z, eq, rfl⟩ := rel
    cases eq; cases br
    cases rest with
    | ret st get => cases st; cases get; rfl
    | call st => cases st
    | invoke st => cases st

/-- `g` and `h` have no ill-typed execution on one cell. -/
private theorem typed {H : RunContext} {x : Felt} {j : Nat} (hj : j = 4 ∨ j = 6) :
    ¬ IllTyped (stmtOf d) H j (Refine.Env.ofList [5] [[x]]) := by
  intro h
  rcases hj with rfl | rfl <;>
  · cases h with
    | here st get bad => cases st; cases get; exact bad ⟨x, rfl⟩
    | callIn st => cases st
    | callRet st => cases st
    | invoke st get _ rel br _ rest =>
      cases st; cases get
      obtain ⟨rfl, z, eq, rfl⟩ := rel
      cases eq; cases br
      cases rest with
      | here st => cases st
      | callIn st => cases st
      | callRet st => cases st
      | invoke st => cases st

/-- **The premises hold together and the claim has content.** `g` is entered with `6`, returns `7`, the
stack grows by three cells, and the next statement finds both the result and the kept `40`. -/
theorem good_claim :
    (program good).Window (memory good 7) false 1 1 1 before entered leaving after ∧
    (program good).Bounds (memory good 7) false 1 entered ∧
    (∃ E, (program good).env 1 = some E ∧ Agree (memory good 7) before E V) ∧
    Claim good 7 ∧
    Returns (program good).stmt ⟨memory good 7, 12⟩ 4 (Refine.Env.ofList [5] [[6]]) [[7]] ∧
    ∃ E, (program good).env 2 = some E ∧ Agree (memory good 7) after E [(3, [7]), (0, [40])] := by
  have run : Runs good 7 := by decide +kernel
  have cells : memory good 7 16 = some 6 ∧ memory good 7 12 = some 40 := by decide +kernel
  have claim := claim_of_valid good_valid run (by decide +kernel) cells (by decide +kernel)
  have ret : Returns (program good).stmt ⟨memory good 7, 12⟩ 4 (Refine.Env.ofList [5] [[6]]) [[7]] :=
    .invoke (sem := fun _ => plus 1) (b := 0) (outs := [[7]]) rfl rfl ⟨6, rfl⟩
      ⟨rfl, 6, rfl, by decide +kernel⟩ rfl rfl (.ret rfl rfl)
  refine ⟨window run, bounds run, right cells, claim, ret, ?_⟩
  obtain ⟨_, -, -, ⟨rets, back, held⟩ | bad⟩ := claim
  · obtain rfl := g_returns back
    obtain ⟨E, hE, agree⟩ := held.resume _ V rfl (by
      obtain ⟨E, hE, agree⟩ := right (d := good) cells
      cases hE; exact agree)
    have same : (6 : Felt) + Felt.ofInt 1 = 7 := by decide +kernel
    rw [same] at agree
    exact ⟨E, hE, agree⟩
  · exact absurd bad (typed (.inl rfl))

/-! ## An ill-typed callee -/

/-- The same code, but the Sierra operation of `g` accepts no input. -/
def refused : Annot :=
  { program good with
    stmt := fun i => if i = 4 then some (.invoke (fun _ => { plus 1 with pre := fun _ => False }) [5] [(5, [6])])
      else stmtOf good i }

/-- **The alternative `IllTyped` cannot be dropped.** The annotation is valid and the call returns to the
right place, but `g` has no Sierra result on this argument. A typing policy must exclude this case. -/
theorem refused_claim : refused.ValidC ∧
    refused.Window (memory good 7) false 1 1 1 before entered leaving after ∧
    refused.Bounds (memory good 7) false 1 entered ∧
    (∃ E, refused.env 1 = some E ∧ Agree (memory good 7) before E V) ∧
    ∀ H vs, ¬ Returns refused.stmt H 4 (Refine.Env.ofList [5] [[6]]) vs := by
  have step : (Automatic.hop (memory good 7) before).map Subtype.val = some entered ∧
      (Automatic.replay refused (image good 7) 19 21 1 entered).map Subtype.val = some leaving ∧
      (Automatic.hop (memory good 7) leaving).map Subtype.val = some after := by decide +kernel
  have path := value step.2.1
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩,
    ⟨rfl, by decide, value step.1, path.steps, path.ret, path.frame, value step.2.2⟩,
    ⟨fun m x r => (path.safe m x r).1, fun m x j co r pc lt hc => (path.safe m x r).2 j co pc lt hc⟩,
    right (by decide +kernel), ?_⟩
  · intro i hi
    have hi : i < 8 := hi
    match i, hi with
    | 0, _ => exact good_valid.stmts 0 (by decide)
    | 1, _ => exact good_valid.stmts 1 (by decide)
    | 2, _ => exact good_valid.stmts 2 (by decide)
    | 3, _ => exact good_valid.stmts 3 (by decide)
    | 4, _ =>
      exact store_ok (sem := { plus 1 with pre := fun _ => False }) rfl rfl rfl rfl rfl
        (fun _ _ _ _ _ set _ _ => set.typed.elim)
        (slice_of (by decide +kernel)) (by decide) rfl (by decide +kernel) rfl rfl (by decide +kernel)
    | 5, _ => exact good_valid.stmts 5 (by decide)
    | 6, _ => exact good_valid.stmts 6 (by decide)
    | 7, _ => exact good_valid.stmts 7 (by decide)
    | i + 8, h => exact absurd h (by omega)
  · intro H vs h
    cases h with
    | ret st => cases st
    | call st => cases st
    | invoke st _ pre => cases st; exact pre

/-! ## Broken variants -/

/-- The Sierra call names `h`, the code calls `g`. -/
def wrongCallee : Plan := { callee := 6 }
/-- The callee is compiled for a frame with one more argument cell. -/
def wrongFrame : Plan := { slot := -4 }
/-- The callee claims to move `ap` by two cells and moves it by one. -/
def wrongGrowth : Plan := { grows := 2 }
/-- The result is looked up one cell too low. -/
def wrongResult : Plan := { result := -2 }

/-- `h` returns `8` and the caller holds `7`. -/
theorem wrongCallee_fails : Runs wrongCallee 7 ∧ ¬ Claim wrongCallee 7 := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨fe, -, -, ⟨rets, back, held⟩ | bad⟩
  · obtain rfl := h_returns back
    have := held.cells
    revert this; decide +kernel
  · exact typed (.inr rfl) bad

/-- `g` returns `7` and the caller holds a value computed from its own return address. -/
theorem wrongFrame_fails : Runs wrongFrame 10 ∧ ¬ Claim wrongFrame 10 := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨fe, -, -, ⟨rets, back, held⟩ | bad⟩
  · obtain rfl := g_returns back
    have := held.cells
    revert this; decide +kernel
  · exact typed (.inl rfl) bad

/-- `ap` is one cell below the claim. -/
theorem wrongGrowth_fails : Runs wrongGrowth 7 ∧ ¬ Claim wrongGrowth 7 := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨fe, hfe, -, ⟨rets, -, held⟩ | bad⟩
  · cases hfe
    exact absurd (held.exactAp 2 rfl) (by decide)
  · exact typed (.inl rfl) bad

/-- The next statement would read the return address as the result. -/
theorem wrongResult_fails : Runs wrongResult 7 ∧ ¬ Claim wrongResult 7 := by
  have cells : memory wrongResult 7 16 = some 6 ∧ memory wrongResult 7 12 = some 40 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨fe, -, -, ⟨rets, back, held⟩ | bad⟩
  · obtain rfl := g_returns back
    obtain ⟨E, hE, agree⟩ := held.resume _ V rfl (by
      obtain ⟨E, hE, agree⟩ := right (d := wrongResult) cells
      cases hE; exact agree)
    cases hE
    obtain ⟨v, hv, ev⟩ := agree 3 _ rfl
    cases hv
    revert ev; decide +kernel
  · exact typed (.inl rfl) bad

private theorem rejects (bad : Runs d y ∧ ¬ Claim d y)
    (load : Automatic.loadTest (memory d y) 1 (program d).words = true)
    (cells : memory d y 16 = some 6 ∧ memory d y 12 = some 40)
    (small : 1 + (program d).words.length < 2 ^ 64) : ¬ (program d).ValidC :=
  fun valid => bad.2 (claim_of_valid valid bad.1 load cells small)

/-- No variant has a valid annotation, so the kernel accepts none of them. -/
theorem variants_invalid : ¬ (program wrongCallee).ValidC ∧ ¬ (program wrongFrame).ValidC ∧
    ¬ (program wrongGrowth).ValidC ∧ ¬ (program wrongResult).ValidC :=
  ⟨rejects wrongCallee_fails (by decide +kernel) (by decide +kernel) (by decide +kernel),
    rejects wrongFrame_fails (by decide +kernel) (by decide +kernel) (by decide +kernel),
    rejects wrongGrowth_fails (by decide +kernel) (by decide +kernel) (by decide +kernel),
    rejects wrongResult_fails (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ## Calls that never return -/

/-- `f() { f() }`, or with `two` set, `f() { g() }` and `g() { f() }`. -/
def endless (two : Bool) : Annot where
  n := if two then 4 else 2
  stmt i := match two, i with
    | false, 0 => some (.call 0 [] [] [])
    | true, 0 => some (.call 2 [] [] [])
    | true, 2 => some (.call 0 [] [] [])
    | _, 1 | true, 3 => some (.ret [])
    | _, _ => none
  pcOf i := if two then [0, 2, 3, 5][i]?.getD 6 else [0, 2][i]?.getD 3
  words := if two then wordsOf [callInstr 3, retInstr, callInstr (-3), retInstr]
    else wordsOf [callInstr 0, retInstr]
  env _ := some []
  comp _ := none
  frm _ := some ⟨[], none, none⟩

/-- Every call site of both programs keeps its promise. -/
theorem endless_valid (two : Bool) : (endless two).ValidC where
  layout := by cases two <;> decide +kernel
  inWords := by cases two <;> decide +kernel
  stmts := by
    have site {i entry : Nat} (k : Int) (st : (endless two).stmt i = some (.call entry [] [] []))
        (valid : (callInstr k).valid = true) (code : Slice (endless two).words ((endless two).pcOf i) (callInstr k).words)
        (jump : ((endless two).pcOf i : Int) + k = (endless two).pcOf entry)
        (lt : entry < (endless two).n ∧ i + 1 < (endless two).n) : (endless two).StmtOkC i := by
      unfold Annot.StmtOkC
      rw [st]
      exact ⟨[], [], k, [], _, [], [], rfl, rfl, rfl, valid, code, jump, lt.1, lt.2, rfl, rfl,
        ⟨[], rfl, fun _ _ h => by cases h⟩, rfl, .inl rfl, ⟨_, _, rfl, rfl, rfl, rfl, .inl rfl⟩, rfl, rfl,
        rfl, rfl, fun _ _ h => by cases h⟩
    intro i hi
    cases two with
    | false =>
      have hi : i < 2 := hi
      match i, hi with
      | 0, _ => exact site 0 rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide)
      | 1, _ => exact ret_ok rfl rfl rfl rfl (slice_of (by decide +kernel)) rfl rfl rfl
      | i + 2, h => exact absurd h (by omega)
    | true =>
      have hi : i < 4 := hi
      match i, hi with
      | 0, _ => exact site 3 rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide)
      | 1, _ => exact ret_ok rfl rfl rfl rfl (slice_of (by decide +kernel)) rfl rfl rfl
      | 2, _ => exact site (-3) rfl (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide)
      | 3, _ => exact ret_ok rfl rfl rfl rfl (slice_of (by decide +kernel)) rfl rfl rfl
      | i + 4, h => exact absurd h (by omega)

/-- The two entries. -/
def Entry (two : Bool) (j : Nat) : Prop := j = 0 ∨ (two = true ∧ j = 2)

private theorem entry_calls {two : Bool} {j : Nat} {st : PStmt} (hj : Entry two j)
    (h : (endless two).stmt j = some st) : ∃ e, st = .call e [] [] [] ∧ Entry two e := by
  rcases hj with rfl | ⟨rfl, rfl⟩
  · cases two <;> cases h
    · exact ⟨0, rfl, .inl rfl⟩
    · exact ⟨2, rfl, .inr ⟨rfl, rfl⟩⟩
  · cases h
    exact ⟨0, rfl, .inl rfl⟩

private theorem never {two : Bool} {H : RunContext} {j : Nat} {W : Refine.Env Refine.Value}
    {vs : List Refine.Value} (h : Returns (endless two).stmt H j W vs) : ¬ Entry two j := by
  induction h with
  | ret st | invoke st => intro hj; obtain ⟨e, eq, -⟩ := entry_calls hj st; cases eq
  | call st _ _ _ _ inner =>
    intro hj
    obtain ⟨e, eq, he⟩ := entry_calls hj st
    cases eq
    exact inner he

/-- No Sierra execution of these functions returns or is ill-typed. -/
theorem endless_diverges {two : Bool} {H : RunContext} {j : Nat} {W : Refine.Env Refine.Value}
    (hj : Entry two j) : (∀ vs, ¬ Returns (endless two).stmt H j W vs) ∧ ¬ IllTyped (endless two).stmt H j W := by
  refine ⟨fun vs h => never h hj, fun h => ?_⟩
  induction h with
  | here st | invoke st => obtain ⟨e, eq, -⟩ := entry_calls hj st; cases eq
  | callIn st _ _ inner =>
    obtain ⟨e, eq, he⟩ := entry_calls hj st
    cases eq
    exact inner he
  | callRet st _ back =>
    obtain ⟨e, eq, he⟩ := entry_calls hj st
    cases eq
    exact never back he

/-- Neither function is ever left: from an entry, every step goes to an entry. -/
private theorem stays {two : Bool} {mem : Memory} {base N : Nat} {live : Registers → Prop} {s t : Registers}
    (load : Loaded mem base (endless two).words) (bound : base + 6 < 2 ^ 64)
    (run : RunS mem live N s t) (at_ : ∃ j, Entry two j ∧ s.pc = base + (endless two).pcOf j) :
    ∃ j, Entry two j ∧ t.pc = base + (endless two).pcOf j := by
  induction run with
  | done => exact at_
  | step _ step _ ih =>
    refine ih ?_
    obtain ⟨j, hj, pc⟩ := at_
    have go {k : Int} {off to : Nat} (valid : (callInstr k).valid = true)
        (code : Slice (endless two).words off (callInstr k).words) (jump : (off : Int) + k = to)
        (small : off ≤ 6 ∧ to ≤ 6) (here : (endless two).pcOf j = off) : _ :=
      (call_step valid (by rw [pc, here]; exact Loaded.slice load code) step).2.2.1.trans
        (exit_jump_pc (y := base + to) (by rw [pc, here]; omega) (by omega) (by rw [pc, here]; push_cast; omega))
    rcases hj with rfl | ⟨rfl, rfl⟩
    · cases two with
      | false => exact ⟨0, .inl rfl, go (k := 0) (off := 0) (to := 0) (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide) rfl⟩
      | true => exact ⟨2, .inr ⟨rfl, rfl⟩, go (k := 3) (off := 0) (to := 3) (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide) rfl⟩
    · exact ⟨0, .inl rfl, go (k := -3) (off := 3) (to := 0) (by decide +kernel) (slice_of (by decide +kernel)) rfl (by decide) rfl⟩

/-- **A checked call that never returns.** On every memory, from every state at the first call, no
window exists. The evidence for the call holds and says nothing about these runs. -/
theorem endless_noWindow {two : Bool} {mem : Memory} {enabled : Bool} {base N : Nat} {u a w v : Registers}
    (load : Loaded mem base (endless two).words) (bound : base + 6 < 2 ^ 64) :
    ¬ (endless two).Window mem enabled base 0 N u a w v := by
  intro W
  have first : RunS mem (fun _ => True) 1 u a := .step trivial W.enter (.done a)
  obtain ⟨j, hj, pc⟩ := stays load bound W.body (stays load bound first ⟨0, .inl rfl, W.site⟩)
  obtain ⟨r, hr, ⟨args, ret⟩, at_⟩ := W.atRet
  rw [pc] at at_
  have eq : (endless two).pcOf j = (endless two).pcOf r := by omega
  have hr : r < 4 := Nat.lt_of_lt_of_le hr (by cases two <;> decide)
  have none : r ≠ 0 ∧ (two = true → r ≠ 2) := by
    refine ⟨?_, ?_⟩
    · rintro rfl; cases two <;> cases ret
    · rintro rfl rfl; cases ret
  rcases hj with rfl | ⟨rfl, rfl⟩ <;> (try cases two) <;>
    match r, hr with
    | 0, _ => exact none.1 rfl
    | 1, _ => revert eq; decide
    | 2, _ => first | exact none.2 rfl rfl | (revert eq; decide)
    | 3, _ => revert eq; decide

/-- A `call` steps when its two saved cells hold what it asserts. -/
private theorem calls {k : Int} {mem : Memory} {s : Registers} (code : Loaded mem s.pc (callInstr k).words)
    (h0 : mem s.ap = some (Felt.ofNat' s.fp)) (h1 : mem (s.ap + 1) = some (Felt.ofNat' (s.pc + 2))) :
    Step mem s ⟨(s.pc + (Felt.ofInt k).val) % PRIME, s.ap + 2, s.ap + 2⟩ := by
  have word := code 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at word
  have decoded : decode (Felt.ofInt (encode (callInstr k).repr.1 : Int)).val = some (callInstr k).repr.1 := by
    have small := encode_lt_prime (callInstr k).repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ (Instr.repr_wellFormed _)]
  have imm := loaded_imm code k rfl
  have z0 := Offset.val_ofInt (show offsetOk 0 = true by decide)
  have p1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
  have a0 : Casm.addr s.ap 0 = some s.ap := by rw [addr_eq (by omega)]; congr 1
  refine .mk (o := ⟨Felt.ofNat' s.fp, Felt.ofNat' (s.pc + 2), Felt.ofInt k, some (Felt.ofInt k)⟩) word decoded ?_
    (dstA := s.ap) (op0A := s.ap + 1) (op1A := s.pc + 1) ?_ ?_ h0 h1 ?_ imm ?_ ?_ ?_ ?_ ?_
  all_goals simp [callInstr, Instr.repr, DerefOrImm.toRes, ResOperand.desc, mkInstruction,
    extensionHolds, z0, p1, a0, Registers.base, op1Address, op1AddressOf, addr_pc_one, vmRes,
    computeRes, opcodeHolds, nextPc, nextAp, nextFp, Instruction.size]

/-- Memory in which `f() { f() }` runs: each frame saves its caller's frame pointer and address 3. -/
def tower : Memory := fun x =>
  some (if x < 4 then ((0 :: (endless false).words).map Felt.ofInt)[x]?.getD 0 else
    if x % 2 = 0 then Felt.ofNat' x else 3)

/-- **The callee really runs forever.** For every `n` its run has `n` steps inside the code. -/
theorem endless_runs (n : Nat) : ∃ t, RunS tower ((endless false).Live tower false 1 6) n ⟨1, 6, 6⟩ t := by
  have step (m : Nat) : Step tower ⟨1, 6 + 2 * m, 6 + 2 * m⟩ ⟨1, 6 + 2 * (m + 1), 6 + 2 * (m + 1)⟩ := by
    have even : (6 + 2 * m) % 2 = 0 ∧ (6 + 2 * m + 1) % 2 ≠ 0 := by omega
    have saved : tower (6 + 2 * m) = some (Felt.ofNat' (6 + 2 * m)) := by
      simp [tower, show ¬ 6 + 2 * m < 4 by omega, even.1]
    have back : tower (6 + 2 * m + 1) = some 3 := by
      simp [tower, show ¬ 6 + 2 * m + 1 < 4 by omega, even.2]
    have go := calls (mem := tower) (s := ⟨1, 6 + 2 * m, 6 + 2 * m⟩) (k := 0)
      (Automatic.loaded (base := 1) (by decide +kernel)) saved back
    have pc : (1 + (Felt.ofInt 0).val) % PRIME = 1 := by decide +kernel
    rw [pc] at go
    exact go
  have live (m : Nat) : (endless false).Live tower false 1 6 ⟨1, 6 + 2 * m, 6 + 2 * m⟩ := by
    refine ⟨.inl ⟨Nat.le_refl 1, show 1 < 1 + 3 by decide⟩, ?_⟩
    rintro ⟨⟨r, hr, ⟨args, ret⟩, pc⟩, -⟩
    have hr : r < 2 := hr
    match r, hr with
    | 0, _ => cases ret
    | 1, _ => exact absurd (show 1 = 1 + 2 from pc) (by decide)
  have go (n m : Nat) : RunS tower ((endless false).Live tower false 1 6) n ⟨1, 6 + 2 * m, 6 + 2 * m⟩
      ⟨1, 6 + 2 * (m + n), 6 + 2 * (m + n)⟩ := by
    induction n generalizing m with
    | zero => exact .done _
    | succ n ih =>
      have := ih (m + 1)
      rw [show m + 1 + n = m + (n + 1) by omega] at this
      exact .step (live m) (step m) this
  exact ⟨_, go n 0⟩

/-! ## Which of these calls may count

`CallCounted.Ends` is the claim that lets the release gate count a call. -/

/-- A function without results that starts at statement `entry`. -/
def at_ (entry : Nat) (params : List Nat) : SFunc := ⟨0, entry, params.map fun x => (x, 0), []⟩

/-- `g` ends on the argument of the replayed call, and the caller can bind its result. -/
theorem good_ends {H : RunContext} : CallCounted.Ends (stmtOf good) H (at_ 4 [5]) [3] [[6]] where
  paths := by
    refine .invoke (sem := fun _ => plus 1) rfl rfl ⟨6, rfl⟩ ⟨0, _, rfl, 6, rfl, rfl⟩ ?_ ?_
    · rintro b outs ⟨rfl, x, -, rfl⟩
      exact ⟨5, [6], rfl, rfl⟩
    · rintro b outs t xs ⟨rfl, x, -, rfl⟩ target
      cases target
      exact .ret rfl rfl
  returns := ⟨_, .invoke (sem := fun _ => plus 1) (b := 0) rfl rfl ⟨6, rfl⟩ ⟨rfl, 6, rfl, rfl⟩ rfl rfl (.ret rfl rfl)⟩
  binds := by
    intro rets back
    obtain rfl := g_returns back
    rfl

/-- The replayed call of `refused` returns on the machine, but it can never count: the callee has no
Sierra return. -/
theorem refused_not_ends {H : RunContext} {xs : List Nat} :
    ¬ CallCounted.Ends refused.stmt H (at_ 4 [5]) xs [[6]] := by
  rintro ⟨-, ⟨rets, back⟩, -⟩
  exact refused_claim.2.2.2.2 H rets back

/-- **A call that satisfies the weaker claim and never returns cannot count.** `endless_valid` and
`endless_noWindow` give the weaker claim for it. -/
theorem endless_not_ends {two : Bool} {H : RunContext} {j : Nat} {xs : List Nat}
    {vals : List Sierra.Value} (hj : Entry two j) :
    ¬ CallCounted.Ends (endless two).stmt H (at_ j []) xs vals := by
  rintro ⟨-, ⟨rets, back⟩, -⟩
  exact (endless_diverges hj).1 rets back

end HairyCairoChecker.V1.CallControls
