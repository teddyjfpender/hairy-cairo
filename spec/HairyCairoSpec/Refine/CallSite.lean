import HairyCairoSpec.Refine.Calls

/-! # The meaning of one call site

`Annot.soundC` speaks about a run from a function's entry. This module speaks about one executed
`call` in a valid annotation, whatever led to it: if the callee returns in its own frame, the
caller resumes after the `call` with its frame, and holds results that the callee's own Sierra
body returns on the arguments that were on the stack.

**What is assumed about the callee's execution.** `Annot.Window` is the observation that the call
returned. `Annot.Bounds` holds the two premises of the simulation, on the callee's states only:
`ap` stays an address, and the range-check cells were checked by the builtin.

**What is not claimed.** The theorem says nothing about a call without a window: the callee may
run forever, leave the code or have no next step. The alternative `IllTyped` remains, because the
annotation holds no types. Nothing here mentions the Cairo source.

**Recursion.** A window is a finite run, so the callee may be the caller, or reach it through other
functions. The nested calls lie inside the window and `Annot.simC` handles them by the length of the
run. No order of functions is needed.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The `call` of statement `i` runs from `u` to `a`, the callee from `a` to its own `ret` at `w`, and
that `ret` leads to `v`. -/
structure Annot.Window (A : Annot) (mem : Memory) (enabled : Bool) (base i N : Nat)
    (u a w v : Registers) : Prop where
  /-- At the `call`. -/
  site : u.pc = base + A.pcOf i
  /-- The caller's frame is an address. -/
  frame : u.fp < 2 ^ 64
  /-- The `call` step. -/
  enter : Step mem u a
  /-- The callee, with everything it calls. -/
  body : RunS mem (A.Live mem enabled base a.fp) N a w
  /-- The callee stops at a `return` statement... -/
  atRet : A.RetPc base w.pc
  /-- ...in its own frame, not in the frame of a nested call. -/
  own : w.fp = a.fp
  /-- The `ret` step. -/
  leave : Step mem w v

/-- The premises about the machine, for the states of the callee's run only. -/
structure Annot.Bounds (A : Annot) (mem : Memory) (enabled : Bool) (base : Nat) (a : Registers) : Prop where
  /-- `ap` stays an address. -/
  ap : ∀ m x, RunS mem (A.Live mem enabled base a.fp) m a x → x.ap < 2 ^ 64
  /-- The builtin checked the range-check cells that the callee's fragments read. -/
  rc : ∀ m x j c, RunS mem (A.Live mem enabled base a.fp) m a x → x.pc = base + A.pcOf j → j < A.n →
    A.comp j = some c → RcHyp mem x c

/-- Control around the call. This part needs no typing. -/
structure Annot.Linked (A : Annot) (mem : Memory) (base i entry : Nat) (u a w v : Registers) : Prop where
  /-- The callee starts at the entry statement of the function that the Sierra call names. -/
  landed : a.pc = base + A.pcOf entry
  /-- Its frame starts two cells above the caller's stack. -/
  opened : a.fp = u.ap + 2 ∧ a.ap = u.ap + 2
  /-- Those two cells hold the caller's frame and the return address. -/
  saved : mem u.ap = some (Felt.ofNat' u.fp) ∧ mem (u.ap + 1) = some (Felt.ofNat' (u.pc + 2))
  /-- The caller resumes at the statement after the call. -/
  next : v.pc = base + A.pcOf (i + 1)
  /-- In its own frame. -/
  frame : v.fp = u.fp
  /-- The stack top is the callee's. -/
  top : v.ap = w.ap

/-- What the caller holds after the call. -/
structure Annot.Delivered (A : Annot) (mem : Memory) (i : Nat) (u v : Registers) (fe : Frm)
    (args xs : List Nat) (rets : List Value) : Prop where
  /-- One value per declared result, with the callee's cell counts. -/
  shape : rets.map List.length = fe.ret ∧ rets.length = xs.length
  /-- The results are the top cells of the stack, in order. -/
  cells : (stackRef rets.flatten.length).eval mem v = some rets.flatten
  /-- The callee left nothing below its frame. -/
  above : u.ap + 2 ≤ v.ap
  /-- A claimed `ap` change is the real one. -/
  exactAp : ∀ d, fe.apRet = some d → v.ap = u.ap + 2 + d
  /-- Every caller environment that was right at the call is right after it, results included. -/
  resume : ∀ E V, A.env i = some E → Agree mem u E V →
    ∃ E', A.env (i + 1) = some E' ∧ Agree mem v E' ((V.drop args).setAll xs rets)

/-- The claim for one returned call on the arguments `vals`, in the Sierra semantics `P`. -/
def Annot.Answers (A : Annot) (P : Nat → Option PStmt) (mem : Memory) (base i entry : Nat) (ps args xs : List Nat)
    (u a w v : Registers) (vals : List Value) : Prop :=
  ∃ fe, A.frm entry = some fe ∧ A.Linked mem base i entry u a w v ∧
    ((∃ rets, Returns P ⟨mem, base + A.words.length⟩ entry (Env.ofList ps vals) rets ∧
        A.Delivered mem i u v fe args xs rets) ∨
      IllTyped P ⟨mem, base + A.words.length⟩ entry (Env.ofList ps vals))

variable {A : Annot} {mem : Memory} {enabled : Bool} {base i entry N : Nat}
  {ps args xs : List Nat} {u a w v : Registers} {vals rets vs : List Value} {V : Env Value}

/-- The promise of a valid annotation at a call. -/
private theorem Annot.ValidC.atCall (hv : A.ValidC) (st : A.stmt i = some (.call entry ps args xs))
    (hi : i < A.n) : ∃ E rs k ps' fe outs E',
      A.env i = some E ∧ E.get args = some rs ∧ rs.flatten = stackRef rs.flatten.length ∧
      (callInstr k).valid = true ∧ Slice A.words (A.pcOf i) (callInstr k).words ∧
      (A.pcOf i : Int) + k = A.pcOf entry ∧ entry < A.n ∧ i + 1 < A.n ∧
      ps'.flatten = paramCells ps'.flatten.length ∧ ps'.map List.length = rs.map List.length ∧
      (∃ Ee, A.env entry = some Ee ∧ Ee.Sub (Env.ofList ps ps')) ∧
      A.frm entry = some fe ∧ (fe.apOff = none ∨ fe.apOff = some 0) ∧
      A.FrmStep i (i + 1) (fe.apRet.map (· + 2)) ∧
      outs.flatten = stackRef outs.flatten.length ∧ outs.map List.length = fe.ret ∧
      outs.length = xs.length ∧ A.env (i + 1) = some E' ∧
      E'.Sub ((Env.keepAcross fe.apRet (E.drop args)).setAll xs outs) := by
  have h := hv.stmts i hi
  unfold Annot.StmtOkC at h
  rw [st] at h
  exact h

/-- The code of the call: `call rel k` to the entry of the callee, and nothing else before the next
statement. This part does not depend on any run. -/
theorem Annot.ValidC.callCode (hv : A.ValidC) (st : A.stmt i = some (.call entry ps args xs))
    (hi : i < A.n) : ∃ k, (callInstr k).valid = true ∧ Slice A.words (A.pcOf i) (callInstr k).words ∧
      (A.pcOf i : Int) + k = A.pcOf entry ∧ entry < A.n ∧ A.pcOf (i + 1) = A.pcOf i + 2 := by
  obtain ⟨-, -, k, -, -, -, -, -, -, -, hcv, hslice, hk, hentry, -⟩ := hv.atCall st hi
  exact ⟨k, hcv, hslice, hk, hentry, by rw [hv.layout i hi]; simp [Annot.size, st]⟩

/-- **One call site.** The premise `given` says that the callee's entry environment is right for
`vals`. `Annot.ValidC.passes` derives it from a right environment of the caller. -/
theorem Annot.ValidC.callSite (hv : A.ValidC) (hload : Loaded mem base A.words)
    (hbase : base + A.words.length < 2 ^ 64) (htotal : ∀ x, (mem x).isSome)
    (st : A.stmt i = some (.call entry ps args xs)) (hi : i < A.n)
    (W : A.Window mem enabled base i N u a w v) (B : A.Bounds mem enabled base a)
    (given : ∃ Ee, A.env entry = some Ee ∧ Agree mem a Ee (Env.ofList ps vals)) :
    A.Answers A.stmt mem base i entry ps args xs u a w v vals := by
  obtain ⟨E, rs, k, -, fe, outs, E₁, hE, hrs, -, hcv, hslice, hk, hentry, hi1, -, -, -, hfe, hfe0,
    -, hostk, hosz, holen, hE₁, hsub⟩ := hv.atCall st hi
  have hsize : A.size i = 2 := by simp [Annot.size, st]
  have hend := hv.end_le hi
  rw [hsize] at hend
  have hwords := hv.inWords
  have hl : Loaded mem u.pc (callInstr k).words := by rw [W.site]; exact Loaded.slice hload hslice
  obtain ⟨hm0, hm1, hapc, haap, hafp⟩ := call_step hcv hl W.enter
  have hmono := hv.mono (i := entry) (j := A.n) (by omega) (Nat.le_refl _)
  have hapc' : a.pc = base + A.pcOf entry := by
    rw [hapc, W.site]
    apply exit_jump_pc (by omega) (by omega)
    push_cast; omega
  have hap₀ := B.ap 0 a (.done a)
  -- The `ret` that ends the window.
  obtain ⟨r, hr, ⟨rargs, hrst⟩, hrpc⟩ := W.atRet
  have hrok := hv.stmts r hr
  unfold Annot.StmtOkC at hrok
  rw [hrst] at hrok
  obtain ⟨-, -, -, -, -, -, hrslice, -⟩ := hrok
  have hlr : Loaded mem w.pc retInstr.words := by rw [hrpc]; exact Loaded.slice hload hrslice
  obtain ⟨hvpc, hvfp, hvap⟩ := call_ret hcv hl W.enter (by rw [W.site]; omega) W.frame W.own hlr W.leave
  refine ⟨fe, hfe, ⟨hapc', ⟨hafp, haap⟩, ⟨hm0, hm1⟩, ?_, hvfp, hvap⟩, ?_⟩
  · rw [hvpc, W.site, hv.layout i hi, hsize]; omega
  -- The callee's run is a run of the backend simulation.
  have callee := Annot.simC hv hbase hload htotal B.ap B.rc N _ entry a (Env.ofList ps vals) a.fp fe w rfl
    { lt := hentry, pc := hapc', fp := rfl, apLe := by omega, agree := given, frm := hfe
      off := by intro x hx; rcases hfe0 with h | h <;> rw [h] at hx <;> cases hx; omega
      reached := ⟨0, .done a⟩ }
    (W.body.mono fun _ h => ⟨h, h⟩) W.atRet (Nat.le_of_eq W.own)
  rcases callee with ⟨rets, hret, hrsz, hrstk, -, hwap, hwapD⟩ | bad
  case inr => exact .inr bad.unseen
  have hlen : rets.length = xs.length := by
    have h1 := congrArg List.length hosz
    have h2 := congrArg List.length hrsz
    simp only [List.length_map] at h1 h2
    omega
  have hstk : (stackRef rets.flatten.length).eval mem v = some rets.flatten :=
    (stackRef_eval_ap hvap _).trans hrstk
  have hexact : ∀ d, fe.apRet = some d → v.ap = u.ap + 2 + d := by
    intro d hd; rw [hvap, hwapD d hd, hafp]
  refine .inl ⟨rets, hret.unseen, ⟨hrsz, hlen⟩, hstk, by omega, hexact, ?_⟩
  intro E' V hE' hag
  rw [hE] at hE'; cases hE'
  have hevo : evalRefs mem v outs = some rets := by
    apply evalRefs_of_flatten (by rw [hosz, hrsz])
    have hol : outs.flatten.length = rets.flatten.length := by
      apply flatten_length_of_shape; rw [hosz, hrsz]
    rw [hostk, hol]
    exact hstk
  exact ⟨E₁, hE₁, (((hag.drop args).keepAcross hvfp fe.apRet
    (fun d hd => by rw [hexact d hd]; omega)).setAll hevo).sub hsub⟩

/-- The values that a right caller environment passes are on the callee's side of the frame. -/
theorem Annot.ValidC.passes (hv : A.ValidC) (hload : Loaded mem base A.words)
    (st : A.stmt i = some (.call entry ps args xs)) (hi : i < A.n)
    (W : A.Window mem enabled base i N u a w v)
    (right : ∃ E, A.env i = some E ∧ Agree mem u E V) :
    ∃ vals, V.get args = some vals ∧
      (stackRef vals.flatten.length).eval mem u = some vals.flatten ∧
      ∃ Ee, A.env entry = some Ee ∧ Agree mem a Ee (Env.ofList ps vals) := by
  obtain ⟨E, rs, k, ps', -, -, -, hE, hrs, hstk, hcv, hslice, -, -, -, hps', hpsl, ⟨Ee, hEe, hEsub⟩, -⟩ :=
    hv.atCall st hi
  obtain ⟨E', hE', hag⟩ := right
  rw [hE] at hE'; cases hE'
  obtain ⟨vals, hvals, hevals⟩ := hag.get hrs
  have hl : Loaded mem u.pc (callInstr k).words := by rw [W.site]; exact Loaded.slice hload hslice
  obtain ⟨-, -, -, -, hafp⟩ := call_step hcv hl W.enter
  refine ⟨vals, hvals, stackRef_flatten_eval hstk hevals, Ee, hEe, ?_⟩
  have hev : evalRefs mem a ps' = some vals := by
    apply evalRefs_of_flatten (by rw [hpsl, evalRefs_shape hevals])
    rw [hps', paramCells_eval hafp, flatten_length_of_shape hpsl, ← hstk]
    exact eval_flatten hevals
  exact (Agree.setAll (E := []) (V := []) (fun _ _ h => by cases h) hev).sub hEsub

/-- The caller's view: from a right environment at the call to the callee's results and a right
environment at the next statement, or to an ill-typed execution of the callee. -/
theorem Annot.ValidC.callFrom (hv : A.ValidC) (hload : Loaded mem base A.words)
    (hbase : base + A.words.length < 2 ^ 64) (htotal : ∀ x, (mem x).isSome)
    (st : A.stmt i = some (.call entry ps args xs)) (hi : i < A.n)
    (W : A.Window mem enabled base i N u a w v) (B : A.Bounds mem enabled base a)
    (right : ∃ E, A.env i = some E ∧ Agree mem u E V) :
    ∃ vals, V.get args = some vals ∧ A.Answers A.stmt mem base i entry ps args xs u a w v vals := by
  obtain ⟨vals, get, -, given⟩ := hv.passes hload st hi W right
  exact ⟨vals, get, hv.callSite hload hbase htotal st hi W B given⟩

/-- A stronger semantics of the same program gives the claim in that semantics. -/
theorem Annot.Answers.mono {P Q : Nat → Option PStmt} (h : A.Answers P mem base i entry ps args xs u a w v vals)
    (ret : ∀ {H j V vs}, Returns P H j V vs → Returns Q H j V vs)
    (bad : ∀ {H j V}, IllTyped P H j V → IllTyped Q H j V) :
    A.Answers Q mem base i entry ps args xs u a w v vals := by
  obtain ⟨fe, hfe, link, ⟨rets, run, d⟩ | ill⟩ := h
  · exact ⟨fe, hfe, link, .inl ⟨rets, ret run, d⟩⟩
  · exact ⟨fe, hfe, link, .inr (bad ill)⟩

/-- Any continuation from the state after the call gives a Sierra execution of the caller. -/
theorem Annot.Delivered.compose {H : RunContext} {fe : Frm}
    (d : A.Delivered mem i u v fe args xs rets)
    (st : A.stmt i = some (.call entry ps args xs)) (get : V.get args = some vals)
    (inner : Returns A.stmt H entry (Env.ofList ps vals) rets)
    (rest : Returns A.stmt H (i + 1) ((V.drop args).setAll xs rets) vs) :
    Returns A.stmt H i V vs :=
  .call st get inner d.shape.2 rest

/-- A callee without a Sierra execution has no window. The premises about the machine stay, so
this does not say which of them, or which part of the run, fails. -/
theorem Annot.ValidC.noWindow (hv : A.ValidC) (hload : Loaded mem base A.words)
    (hbase : base + A.words.length < 2 ^ 64) (htotal : ∀ x, (mem x).isSome)
    (st : A.stmt i = some (.call entry ps args xs)) (hi : i < A.n)
    (B : A.Bounds mem enabled base a)
    (given : ∃ Ee, A.env entry = some Ee ∧ Agree mem a Ee (Env.ofList ps vals))
    (never : ∀ vs, ¬ Returns A.stmt ⟨mem, base + A.words.length⟩ entry (Env.ofList ps vals) vs)
    (typed : ¬ IllTyped A.stmt ⟨mem, base + A.words.length⟩ entry (Env.ofList ps vals)) :
    ¬ A.Window mem enabled base i N u a w v := by
  intro W
  obtain ⟨-, -, -, ⟨vs, ret, -⟩ | bad⟩ := hv.callSite hload hbase htotal st hi W B given
  · exact never vs ret
  · exact typed bad

end HairyCairoSpec.Refine
