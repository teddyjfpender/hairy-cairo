import HairyCairoChecker.Starknet.Span

/-!
# Type checking a program with span marks

The stable marks can cross a function return. A growing array may cross
a recursive call if the argument check validates its gas debit. Every
marked result is justified by the actual instruction, even if it overwrites
an earlier mark. Length, multiplication by 31 and conversion back to a
u32 have separate proof rules.
-/

namespace HairyCairoChecker.V1.Starknet.Span

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (RunContext ExecSem)
local notation "Value" => HairyCairoSpec.Sierra.Value

variable {n : Nat} {V : Refine.Env Value}

/-- Both ordinary typing and the span plan hold at this statement. -/
def At (tab : Table) (M : Plan) (n i : Nat) (f : Fun) (V : Refine.Env Value) : Prop :=
  n < 2^32 ∧ Holds n (M.var f.entry) V ∧ ∃ T, tab i = some (f,T) ∧ Fits n T V

/-- Both kinds of information at a return. -/
def Back (M : Plan) (n : Nat) (f : Fun) (vs : List Value) : Prop :=
  All n f.outs vs ∧ Valid n (results M f) vs

/-- Obligations of a checked row. The saved gas in a call is the very
same amount in the typing proof and in the bound on the growing array. -/
inductive Row (P : Nat → Option PStmt) (tab : Table) (M : Plan) (i : Nat) (f : Fun)
    (T : Refine.Env Shape) : Prop
  /-- The results have the declared types and published marks. -/
  | ret {args : List Nat} {ss : List Shape} :
      P i = some (.ret args) → T.get args = some ss → subs ss f.outs →
      accepts 0 (args.map (M.var f.entry)) (results M f) → Row P tab M i f T
  /-- Each possible branch enters its successor with the checked facts. -/
  | invoke {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} :
      P i = some (.invoke sem args brs) →
      (∀ {n : Nat} {H : RunContext} {V : Refine.Env Value} {vs : List Value},
        n < 2^32 → Fits n T V → Holds n (M.var f.entry) V → V.get args = some vs →
        (sem H).pre vs ∧ ∀ {b ys j xs}, (sem H).rel b vs ys → brs[b]? = some (j,xs) →
          ys.length = xs.length → At tab M n j f ((V.drop args).setAll xs ys)) → Row P tab M i f T
  /-- A call preserves the activation invariant in both directions. -/
  | call {entry : Nat} {ps args xs : List Nat} :
      P i = some (.call entry ps args xs) →
      (∀ {n : Nat} {V : Refine.Env Value} {vs : List Value},
        n < 2^32 → Fits n T V → Holds n (M.var f.entry) V → V.get args = some vs →
        ∃ m g, At tab M m entry g (Refine.Env.ofList ps vs) ∧
          ∀ {ys}, Back M m g ys → At tab M n (i+1) f ((V.drop args).setAll xs ys)) → Row P tab M i f T

/-- No part of the table may be omitted from checking. -/
def Consistent (P : Nat → Option PStmt) (tab : Table) (M : Plan) : Prop :=
  ∀ i f T, tab i = some (f,T) → Row P tab M i f T

variable {tab : Table} {P : Nat → Option PStmt} {plan : Plan} {f : Fun} {i : Nat}
  {T : Refine.Env Shape} {H : RunContext} {vs : List Value}

theorem Consistent.returned (h : Consistent P tab plan) (run : Returns P H i V vs) :
    ∀ {n f}, At tab plan n i f V → Back plan n f vs := by
  induction run with
  | ret hp hv =>
    rintro n f ⟨_, marks, _, found, types⟩
    cases h _ _ _ found with
    | ret same get sub outputs =>
      cases Option.some.inj (hp.symm.trans same)
      exact ⟨subs_valid sub (types.get get hv), readyList outputs (marks.get hv)⟩
    | invoke same _ | call same _ => cases Option.some.inj (hp.symm.trans same)
  | invoke hp hv _ rel br len _ ih =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | invoke same rule =>
      cases Option.some.inj (hp.symm.trans same)
      exact ih ((rule small types marks hv).2 rel br len)
    | ret same _ _ _ | call same _ => cases Option.some.inj (hp.symm.trans same)
  | call hp hv _ _ _ callee resume =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | call same rule =>
      cases Option.some.inj (hp.symm.trans same)
      obtain ⟨_, _, entered, next⟩ := rule small types marks hv
      exact resume (next (callee entered))
    | ret same _ _ _ | invoke same _ => cases Option.some.inj (hp.symm.trans same)

theorem Consistent.safe (h : Consistent P tab plan) (bad : IllTyped P H i V) :
    ∀ {n f}, ¬ At tab plan n i f V := by
  induction bad with
  | here hp hv no =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | invoke same rule =>
      cases Option.some.inj (hp.symm.trans same)
      exact no (rule small types marks hv).1
    | ret same _ _ _ | call same _ => cases Option.some.inj (hp.symm.trans same)
  | invoke hp hv _ rel br len _ ih =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | invoke same rule =>
      cases Option.some.inj (hp.symm.trans same)
      exact ih ((rule small types marks hv).2 rel br len)
    | ret same _ _ _ | call same _ => cases Option.some.inj (hp.symm.trans same)
  | callIn hp hv _ ih =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | call same rule =>
      cases Option.some.inj (hp.symm.trans same)
      obtain ⟨_, _, entered, _⟩ := rule small types marks hv
      exact ih entered
    | ret same _ _ _ | invoke same _ => cases Option.some.inj (hp.symm.trans same)
  | callRet hp hv ret _ _ ih =>
    rintro n f ⟨small, marks, _, found, types⟩
    cases h _ _ _ found with
    | call same rule =>
      cases Option.some.inj (hp.symm.trans same)
      obtain ⟨_, _, entered, next⟩ := rule small types marks hv
      exact ih (next (h.returned ret entered))
    | ret same _ _ _ | invoke same _ => cases Option.some.inj (hp.symm.trans same)

open HairyCairoChecker.V1.AutomaticSafe (lands lands_next branches branches_next spare look)

/-- Every call checks the same debit against both gas and span labels. -/
private theorem called {g : Fun} {args xs : List Nat} {ss : List Shape} {d : Nat}
    (stmt : P i = some (.call g.entry g.params args xs)) (get : T.get args = some ss)
    (paid : passed d ss g.ins) (save : keeps d ss) (lifted : g.outs.all liftable)
    (enter : Next tab g.entry g (Refine.Env.ofList g.params g.ins))
    (resume : Next tab (i+1) f ((T.drop args).setAll xs (g.outs.map (lift d))))
    (input : accepts d (args.map (plan.var f.entry)) (g.params.map (plan.var g.entry)))
    (closed : (results plan g).all Mark.closed)
    (out : accepts 0 (results plan g) (xs.map (plan.var f.entry))) : Row P tab plan i f T := by
  refine .call stmt ?_
  intro n V vs small types marks read
  have typed := types.get get read
  have le := keeps_le save typed
  obtain ⟨U, there, req⟩ := enter
  obtain ⟨W, after, req'⟩ := resume
  refine ⟨n - d, g, ⟨by omega, ?_, _, there, (env (passed_valid paid typed) _).below req⟩, ?_⟩
  · exact Holds.setAll (V := []) (by intro x v h; cases h) (accepted le input (marks.get read))
  · rintro ys ⟨tys, info⟩
    exact ⟨small, (marks.drop _).setAll (readyList out (closed_results closed info)), _, after,
      ((types.drop _).setAll _ (lift_valid le lifted tys)).below req'⟩

private def outputs (M : Nat → Mark) (brs : List (Nat × List Nat)) (b : Nat) : List Mark :=
  ((brs[b]?).map fun z => z.2.map M).getD []

private def clean (M : Nat → Mark) (brs : List (Nat × List Nat)) : Bool :=
  brs.all fun z => free (z.2.map M)

private theorem free_out {M : Nat → Mark} {brs : List (Nat × List Nat)} {b j : Nat}
    {xs : List Nat} {ys : List Value} (h : clean M brs)
    (br : brs[b]? = some (j,xs)) (len : ys.length = xs.length) : Valid n (xs.map M) ys :=
  free_valid (List.all_eq_true.mp h _ (List.mem_of_getElem? br)) (by simp [len])

private theorem plainStep {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (stmt : P i = some (.invoke sem args brs)) (ok : Local P tab i f T)
    (clear : clean (plan.var f.entry) brs) : Row P tab plan i f T := by
  refine .invoke stmt ?_
  intro n H V vs small types marks read
  cases ok with
  | invoke r same get sub next =>
    cases Option.some.inj (stmt.symm.trans same)
    obtain ⟨pre, good⟩ := r.valid n (by unfold limit; omega) vs H trivial (subs_valid sub (types.get get read))
    refine ⟨pre, ?_⟩
    intro b ys j xs rel br len
    obtain ⟨ts, hout, typed⟩ := good b ys rel
    obtain ⟨U, there, req⟩ := next b ts hout j xs br
    exact ⟨small, (marks.drop _).setAll (free_out clear br len), _, there,
      ((types.drop _).setAll _ typed).below req⟩
  | ret same _ _ | call _ same _ _ _ _ _ _ => cases Option.some.inj (stmt.symm.trans same)

private theorem markedStep {args : List Nat} {brs : List (Nat × List Nat)} {ss : List Shape}
    {K : RunContext → Prop} {flag : Bool} {op : Impl}
    (stmt : P i = some (.invoke (ReplyChain.restrict flag (within K op.sem)) args brs))
    (ok : Local P tab i f T) (get : T.get args = some ss)
    (check : Transfer op (args.map (plan.var f.entry)) ss (outputs (plan.var f.entry) brs)) :
    Row P tab plan i f T := by
  refine .invoke stmt ?_
  intro n H V vs small types marks read
  cases ok with
  | invoke r same operands sub next =>
    cases Option.some.inj (stmt.symm.trans same)
    obtain ⟨pre, good⟩ := r.valid n (by unfold limit; omega) vs H trivial (subs_valid sub (types.get operands read))
    refine ⟨pre, ?_⟩
    intro b ys j xs rel br len
    obtain ⟨ts, hout, typed⟩ := good b ys rel
    obtain ⟨U, there, req⟩ := next b ts hout j xs br
    have info := check (H := H) small (marks.get read) (types.get get read) (pre rel.1.1) rel.1.2
    simp only [outputs, br, Option.map_some, Option.getD_some, List.length_map] at info
    exact ⟨small, (marks.drop _).setAll (info len), _, there,
      ((types.drop _).setAll _ typed).below req⟩
  | ret same _ _ | call _ same _ _ _ _ _ _ => cases Option.some.inj (stmt.symm.trans same)

open HairyCairoSpec.Sierra (felt252BinOp felt252BinOp_det downcast)
open HairyCairoSpec.Refine.MathUnsigned (downcast_exact)

/-- Full words in the ByteArray encoding contribute exactly 31 bytes each. -/
def wordBytes : Rule (fun _ => felt252BinOp (· * ·)) :=
  single _ [scalar (.word 32), scalar (.positive 31 31 (by decide) false)]
    [scalar (.carry (31 * (2^32-1)) (by decide))]
    (fun vs => [[part (vs.headD []) 0 * part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ hv => by
      obtain ⟨x, y, rfl, hx, hy⟩ := twoCells hv
      change x.val < 2^32 at hx
      change 31 ≤ (y.val : Int) ∧ (y.val : Int) ≤ 31 at hy
      have bound : (x * y).val ≤ 31 * (2^32-1) := by
        rw [Felt.val_mul, show y.val = 31 by omega]
        exact Nat.le_trans (Nat.mod_le _ _) (by omega)
      exact ⟨.cons (.cons bound .nil) .nil, ⟨x,y,rfl⟩, rfl,x,y,rfl,rfl⟩

/-- Including the 0 to 30 pending bytes. The downcast can still fail,
and its failure branch has to type-check too. -/
def byteCount : Rule (fun _ => downcast (31 * 2^32) (2^32)) :=
  checkedNarrow (.carry (31 * 2^32-1) (by decide)) (.word 32) (2^32) 1 1 _
    (fun _ x h => downcast_exact (by change x.val ≤ 31 * 2^32-1 at h; omega)) fun _ h => h

private def arithmetic {K : RunContext → Prop} :
    (op : Impl) → List Shape → List (SRule (within K op.sem))
  | .feltBinOp .mul, _ => [anywhere (ofRelational wordBytes.relational)]
  | .downcast 133143986176 4294967296, _ => [anywhere (ofRelational byteCount.relational)]
  | _, _ => []

private theorem lengthStep {args : List Nat} {brs : List (Nat × List Nat)}
    {K : RunContext → Prop} {flag : Bool}
    (stmt : P i = some (.invoke (ReplyChain.restrict flag (within K (Impl.arrayLen 1).sem)) args brs))
    (inputs : args.map (plan.var f.entry) = [.array])
    (clear : clean (plan.var f.entry) brs)
    (verified : branches tab f (T.drop args) brs [[.ty (scalar (.word 32))]]) :
    Row P tab plan i f T := by
  refine .invoke stmt ?_
  intro n H V vs small types marks read
  have good := marks.get read
  rw [inputs] at good
  cases good with | cons hv tail =>
  cases tail
  obtain ⟨a,b,rfl,bound⟩ := hv
  refine ⟨fun _ => ⟨a,b,rfl⟩, ?_⟩
  intro b' ys j xs rel br len
  obtain ⟨rfl,_,_,eq,rfl⟩ := rel.1.2
  cases eq
  obtain ⟨_,there,req⟩ := branches_next verified 0 _ rfl _ _ br
  have typed : All n [.ty (scalar (.word 32))] [[b-a]] := .cons (.cons bound .nil) .nil
  exact ⟨small, (marks.drop _).setAll (free_out clear br len), _, there,
    ((types.drop _).setAll _ typed).below req⟩

open ReplyChain (program)

private def hints (plan : Plan) : ReplyChain.Hints
  | e, .arrayLen 1, args, _ =>
    if args.map (plan.var e) == [.array] then some [[.ty (scalar (.word 32))]] else none
  | _, .feltBinOp .mul, _, [.ty (.mk none [.word 32]), .ty (.mk none [.positive 31 31 _ false])] =>
    some [[.ty (scalar (.carry (31 * (2 ^ 32 - 1)) (by decide)))]]
  | _, .downcast 133143986176 4294967296, _, _ =>
    some [[.cells 1, .ty (scalar (.word 32))], [.cells 1]]
  | _, _, _, _ => none

private def localRule (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Except String (PLift (Local (program p md) tab i f T)) := do
  if let some u := useOf p md i T arithmetic then
    if h : branches tab f (T.drop u.args) u.brs u.rule.outputs then
      return ⟨ReplyChain.liftLocal (port p md) (.invoke u.rule u.code u.get u.fits (branches_next h))⟩
  ReplyChain.verifyRow p md paid same tab i f T

private def reject {α : Type} (i : Nat) (why : String) : Except String α :=
  .error s!"HOST-SPAN: statement {i}: {why}"

private def invokeAt (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (plan : Plan) (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape)
    (op : Impl) (args : List Nat) (brs : List SBranch)
    (src : sourceAt p md i = some (op, args, brs)) :
    Except String (PLift (Row (program p md) tab plan i f T)) := do
  let next := branchTargets i brs
  let M := plan.var f.entry
  if h : deferredAt p md i = none ∧ op ≠ .inverse then
    have stmt : program p md i = some (.invoke
        (ReplyChain.restrict (port p md i).isSome (within (Tabled p md) op.sem)) args next) := by
      simp only [program, ReplyChain.guarded, given, Automatic.ordinary src h.1 h.2]
      rfl
    if clear : clean M next then
      if use : op = .arrayLen 1 ∧ args.map M = [.array] ∧
          branches tab f (T.drop args) next [[.ty (scalar (.word 32))]] then
        return ⟨lengthStep (by rw [use.1] at stmt; exact stmt) use.2.1 clear use.2.2⟩
      let ⟨proof⟩ ← localRule p md paid same tab i f T
      return ⟨plainStep stmt proof clear⟩
    let ⟨proof⟩ ← localRule p md paid same tab i f T
    match get : T.get args with
    | none => reject i "undefined marked operand"
    | some ss =>
      let some ⟨rule⟩ := transfer (outputs M next) op (args.map M) ss
        | reject i s!"unsupported marks on {args} or {next}"
      return ⟨markedStep stmt proof get rule⟩
  match code : program p md i with
  | some (.invoke _ _ targets) =>
    if clear : clean M targets then
      let ⟨proof⟩ ← localRule p md paid same tab i f T
      return ⟨plainStep code proof clear⟩
    reject i "marked deferred operation"
  | _ => reject i "unresolved invocation"

private def verifyRow (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (plan : Plan) (tab : Table) (i : Nat) (f : Fun) (T : Refine.Env Shape) :
    Except String (PLift (Row (program p md) tab plan i f T)) :=
  match hs : p.stmts[i]? with
  | none => reject i "missing statement"
  | some (.ret args) =>
    match hg : T.get args with
    | none => reject i "undefined return value"
    | some ss =>
      if h : subs ss f.outs ∧ accepts 0 (args.map (plan.var f.entry)) (results plan f) then
        .ok ⟨.ret (by simp only [program, ReplyChain.guarded, given, strictRet hs]; rfl) hg h.1 h.2⟩
      else reject i s!"incorrect return types or marks {args}"
  | some (.invoke _ _ _) =>
    match src : sourceAt p md i with
    | some (op, args, brs) => invokeAt p md paid same plan tab i f T op args brs src
    | none =>
      match hc : directCallAt p md i with
      | none => reject i "unknown libfunc or unresolved call"
      | some (fn, args, xs) =>
        match tab fn.entry, hg : T.get args with
        | some (g, _), some ss =>
          let d := spare ss g.ins
          if h : g.entry = fn.entry ∧ g.params = fn.params.map Prod.fst ∧ passed d ss g.ins ∧
              keeps d ss ∧ g.outs.all liftable ∧
              lands tab g.entry g (Refine.Env.ofList g.params g.ins) ∧
              lands tab (i+1) f ((T.drop args).setAll xs (g.outs.map (lift d))) ∧
              accepts d (args.map (plan.var f.entry)) (g.params.map (plan.var g.entry)) ∧
              (results plan g).all Mark.closed ∧
              accepts 0 (results plan g) (xs.map (plan.var f.entry)) then
            .ok ⟨by
              obtain ⟨entry, params, paid, save, liftable, enter, next, ins, closed, outs⟩ := h
              exact called (by
                rw [entry, params]
                simp only [program, ReplyChain.guarded, given, Automatic.direct src hc]
                rfl) hg paid save liftable (lands_next enter) (lands_next next) ins closed outs⟩
          else reject i s!"call of {g.entry} with debit {d} fails the type or span check"
        | _, _ => reject i "undefined call operand or callee"

private def verifyRows (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (plan : Plan) (tab : Table) :
    (n : Nat) → Except String (PLift (∀ i < n, ∀ f T, tab i = some (f, T) → Row (program p md) tab plan i f T))
  | 0 => .ok ⟨by intro i h; cases h⟩
  | n + 1 => do
    let ⟨before⟩ ← verifyRows p md paid same plan tab n
    match here : tab n with
    | none => return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e
        · exact before i (by omega) f T e⟩
    | some (g, U) =>
      let ⟨ok⟩ ← verifyRow p md paid same plan tab n g U
      return ⟨fun i lt f T e => by
        by_cases h : i = n
        · subst h; rw [here] at e; cases e; exact ok
        · exact before i (by omega) f T e⟩

/-- Check every populated row of the proposed table. No correctness assumption
is made about the proposal or about the set of entry points supplied to it. -/
def typeWithSpan (p : Sierra) (md : Meta) (plan : Plan) (doors : List SFunc) :
    Except String {tab : Table // Consistent (program p md) tab plan} := do
  let rows ← ReplyChain.proposeChain p md doors (hints plan)
  let ⟨ok⟩ ← verifyRows p md (charged p md) rfl plan (look rows) rows.size
  return ⟨look rows, fun i f T e => ok i (by
    unfold look at e
    by_cases h : i < rows.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega)] at e; cases e) f T e⟩

private def openGas (g : Felt) : Shape → Bool
  | .gas k => decide (g.val + k < 2 ^ 32)
  | _ => false

#guard openGas (Felt.ofNat' 1) (.gas (2 ^ 32 - 2))
#guard !openGas (Felt.ofNat' 1) (.gas (2 ^ 32 - 1))
#guard !fits 0 (.build 1) (.build 0)
#guard fits 1 (.build 1) (.build 0)
#guard !fits 0 .plain .array
#guard !fits 0 (.build 1) .array

private def freeSlot (s : Shape) (n : Nat) : Bool := s.free && s.size == n

private def opens (g : Felt) : Nat → List Shape → Bool
  | n + 1, s :: ss => freeSlot s 1 && opens g n ss
  | 0, [x, s, d] => openGas g x && freeSlot s 1 && freeSlot d 2
  | _, _ => false

private theorem opens_valid : ∀ {n : Nat} {ss : List Shape} {bs : List Felt} {g s a b : Felt},
    opens g n ss = true → bs.length = n →
    All (2 ^ 32 - 1) ss (bs.map ([·]) ++ [[g], [s], [a, b]])
  | 0, ss, bs, g, s, a, b, h, len => by
    cases List.eq_nil_of_length_eq_zero len
    match ss, h with
    | [x, y, z], h =>
      simp only [opens, freeSlot, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hx, hy⟩, hz⟩ := h
      refine .cons ?_ (.cons (Shape.free_valid hy.1 hy.2.symm) (.cons (Shape.free_valid hz.1 hz.2.symm) .nil))
      unfold openGas at hx
      split at hx
      · have := of_decide_eq_true hx
        exact ⟨g, rfl, by omega⟩
      · cases hx
  | n + 1, ss, bs, g, s, a, b, h, len => by
    match ss, bs, h, len with
    | x :: ss, w :: bs, h, len =>
      simp only [opens, freeSlot, Bool.and_eq_true, beq_iff_eq] at h
      exact .cons (Shape.free_valid h.1.1 h.1.2.symm) (opens_valid h.2 (Nat.succ.inj len))

/-- Check the exact entry counter including all gas credit and require
only unmarked inputs. No span property of the calldata is assumed. -/
def fundedDoor (tab : Table) (plan : Plan) (f : SFunc) (n : Nat) (gas : Felt) : Bool :=
  match tab f.entry with
  | none => false
  | some (g, _) =>
    g.entry == f.entry && g.params == f.params.map Prod.fst && opens gas n g.ins &&
      g.params.length == n + 3 && free (g.params.map (plan.var g.entry)) &&
      g.outs.all Shape.uniform && g.outs.map Shape.size == List.replicate n 1 ++ [1, 1, 3] &&
      lands tab g.entry g (Refine.Env.ofList g.params g.ins)

/-- Each successful check certifies safety for every possible execution at
the checked memory, System pointer and post-entry gas. Both the actual reply
chain and the marked table are needed to discharge the typing obligation. -/
theorem typedAt {p : Sierra} {md : Meta} (ok : Consistent (program p md) tab plan)
    {f : SFunc} {n x : Nat} {gas : Felt}
    (door : fundedDoor tab plan f n gas = true) {places : Array (Option Place)}
    (thread : threadOk p md (port p md) places = true)
    (slot : bound (f.params.map Prod.fst) (n + 1) = some x)
    (entry : (places[f.entry]?).join = some ⟨some x, n + 1⟩)
    {m : Sierra.Heap} {system : Felt}
    (total : ∀ i, (m i).isSome) (field : FieldMemory m) (chain : ReplyChain.Suffix m system) :
    TypedAtGas p md f n system m gas := by
  intro bs a b len _ offset paid V
  let H : RunContext := ⟨m, offset⟩
  have law := ReplyChain.rules (K := Tabled p md) (H := H) thread total field
  have hold : ReplyChain.Holds m ⟨some x, n + 1⟩ V := by
    intro y same
    cases same
    refine ⟨system, set_at slot ?_, chain⟩
    simp [← len]
  unfold fundedDoor at door
  split at door
  · cases door
  · rename_i g _ _
    simp only [Bool.and_eq_true, beq_iff_eq] at door
    obtain ⟨⟨⟨⟨⟨⟨⟨start, params⟩, ins⟩, count⟩, clear⟩, uniform⟩, sizes⟩, enter⟩ := door
    obtain ⟨_, there, sub⟩ := lands_next enter
    have here : At tab plan (2 ^ 32 - 1) f.entry g V := by
      dsimp only [V]
      rw [← start, ← params]
      refine ⟨by decide, ?_, _, there, (env (opens_valid ins len) _).below sub⟩
      exact Holds.setAll (V := []) (by intro x v h; cases h)
        (free_valid clear (by simp [len, count]))
    refine ⟨fun bad => ok.safe (law.illTyped (bad.given paid) _ entry hold) here, ?_⟩
    intro vs run
    exact (ReplyChain.allWidths uniform (ok.returned (law.returns (run.given paid) _ entry hold).1 here).1).trans sizes

private theorem opens_lower {u v : Felt} (le : u.val ≤ v.val) :
    ∀ {n : Nat} {ss : List Shape}, opens v n ss → opens u n ss
  | 0, ss, h => by
    match ss, h with
    | [x, y, z], h =>
      simp only [opens, Bool.and_eq_true] at h ⊢
      refine ⟨⟨?_, h.1.2⟩, h.2⟩
      have hv := h.1.1
      unfold openGas at hv ⊢
      split at hv
      · have := of_decide_eq_true hv
        exact decide_eq_true (by omega)
      · cases hv
  | n + 1, _ :: _, h => by
    simp only [opens, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, opens_lower le h.2⟩

/-- Once an entry admits a post-entry gas counter, the same checked table
works for all smaller counters with exactly the same ABI. -/
theorem fundedDoor_lower {tab : Table} {plan : Plan} {f : SFunc} {u v : Felt} {n : Nat}
    (le : u.val ≤ v.val) (h : fundedDoor tab plan f n v) : fundedDoor tab plan f n u := by
  unfold fundedDoor at h ⊢
  split at h
  · cases h
  · simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨start, params⟩, ins⟩, count⟩, clear⟩, uniform⟩, sizes⟩, enter⟩ := h
    exact ⟨⟨⟨⟨⟨⟨⟨start, params⟩, opens_lower le ins⟩, count⟩, clear⟩, uniform⟩, sizes⟩, enter⟩

end HairyCairoChecker.V1.Starknet.Span
