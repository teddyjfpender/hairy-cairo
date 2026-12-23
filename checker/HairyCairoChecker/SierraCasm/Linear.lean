import HairyCairoChecker.SierraCasm.Messages

/-! # Exact ownership of live Sierra bindings

An incoming environment is a multiset, including zero-sized variables.
At an instruction we split off exactly the operands, then plug each branch's
results into exactly the same remainder. At a call we check both the callee
frame and the suspended caller. A return consumes everything. The proof
is by induction on executions, so neither loops nor recursive calls need
a syntactic unrolling bound. Heap separation is a separate obligation.
-/

namespace HairyCairoChecker.V1.Linear

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- The kernel's actual annotation, with physical locations erased. -/
def bindings (envs : Array (Option V1.Env)) (i : Nat) : Option (List Nat) :=
  (envs[i]?.bind id).map (List.map Prod.fst)

/-- Operands not handed to the current invocation remain in the caller. -/
def kept (live args : List Nat) := live.filter fun x => !args.contains x

/-- Equality of multisets prevents both dropped names and duplicate uses. -/
def atPc (L : Nat → Option (List Nat)) (i : Nat) (names : List Nat) : Bool :=
  (L i).any fun actual => actual.isPerm names

/-- A coupon is consumed but has no binding in the callee. -/
def coupon (p : Sierra) (i : Nat) : Nat :=
  match p.stmts[i]? with
  | some (.invoke lf ..) => if (p.libfuncs.lookup lf).any (·.generic == "coupon_call") then 1 else 0
  | _ => 0

/-- Verify all successors, including untaken branches and call continuations. -/
def row (L : Nat → Option (List Nat)) (i extra : Nat) (live : List Nat) : PStmt → Bool
  | .ret args => live.isPerm args
  | .invoke _ args brs =>
    let rest := kept live args
    live.isPerm (args ++ rest) &&
      brs.all fun b => atPc L b.1 (b.2 ++ rest)
  | .call entry ps args out =>
    let rest := kept live args
    live.isPerm (args ++ rest) && args.length == ps.length + extra &&
      atPc L entry ps && atPc L (i+1) (out ++ rest)

/-- The test uses the strengthened program, including deferred arithmetic. -/
def verify (p : Sierra) (md : Meta) (envs : Array (Option V1.Env)) : Bool :=
  let L := bindings envs
  envs.size == p.stmts.size &&
    (p.funcs.all fun f => atPc L f.entry (f.params.map Prod.fst)) &&
    (List.range p.stmts.size).all fun i =>
      (L i).any fun live => decide live.Nodup &&
        (strictMeaning p md i).any (row L i (coupon p i) live)

/-- Independent specification of the ownership discipline along a concrete
execution. The partition at each node uses the actual value environment. -/
inductive Execution (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Refine.Env Refine.Value → List Refine.Value → Prop where
  /-- The entire frame is returned once, in the specified order. -/
  | ret {i V args vs} :
      P i = some (.ret args) → Refine.Env.get V args = some vs →
      args.Nodup → (List.map Prod.fst V).Perm args → Execution P H i V vs
  /-- Transfer each live name to the instruction or to the continuation. -/
  | invoke {i V sem args brs b vals outs t xs vs} :
      P i = some (.invoke sem args brs) → Refine.Env.get V args = some vals →
      (sem H).pre vals → (sem H).rel b vals outs → brs[b]? = some (t,xs) →
      outs.length = xs.length →
      (List.map Prod.fst V).Nodup →
      (List.map Prod.fst V).Perm (args ++ (List.map Prod.fst (Refine.Env.drop V args))) →
      Execution P H t ((Refine.Env.drop V args).setAll xs outs) vs → Execution P H i V vs
  /-- Both subexecutions must themselves consume their entire frame. -/
  | call {i V entry ps args xs vals rets vs} :
      P i = some (.call entry ps args xs) → Refine.Env.get V args = some vals →
      (List.map Prod.fst V).Nodup →
      (List.map Prod.fst V).Perm (args ++ (List.map Prod.fst (Refine.Env.drop V args))) →
      ps.length ≤ vals.length →
      Execution P H entry (Refine.Env.ofList ps vals) rets → rets.length = xs.length →
      Execution P H (i+1) ((Refine.Env.drop V args).setAll xs rets) vs → Execution P H i V vs

variable {p : Sierra} {md : Meta} {envs : Array (Option V1.Env)} {i : Nat}
  {V : Refine.Env Refine.Value} {P : Nat → Option PStmt} {H : RunContext} {vs : List Refine.Value}

/-- Erasure restores the original semantics, including the chosen branch. -/
theorem Execution.returns (run : Execution P H i V vs) : Returns P H i V vs := by
  induction run with
  | ret code get _ _ => exact .ret code get
  | invoke code get pre rel target len _ _ _ ih => exact .invoke code get pre rel target len ih
  | call code get _ _ _ _ len _ left right => exact .call code get left len right

private theorem added (e : Refine.Env Refine.Value) {xs : List Nat} {vals : List Refine.Value}
    (size : xs.length ≤ vals.length) :
    ((List.map Prod.fst (e.setAll xs vals))).Perm (xs ++ (List.map Prod.fst e)) := by
  induction xs generalizing vals e with
  | nil => cases vals <;> simp [Refine.Env.setAll]
  | cons x xs ih =>
    cases vals with
    | nil => simp at size
    | cons v vs =>
      apply (ih (e.set x v) (vals := vs) (by simpa using size)).trans
      exact List.perm_middle

private theorem rest {live : List Nat} (perm : (List.map Prod.fst V).Perm live) (args : List Nat) :
    ((List.map Prod.fst (V.drop args))).Perm (kept live args) := by
  simpa only [kept, Refine.Env.drop, List.filter_map, Function.comp_def] using
    perm.filter (fun x => !args.contains x)

private theorem advance {live args xs : List Nat} {vals : List Refine.Value}
    (perm : (List.map Prod.fst V).Perm live) (size : vals.length = xs.length)
    (next : atPc (bindings envs) i (xs ++ kept live args)) :
    atPc (bindings envs) i ((List.map Prod.fst ((V.drop args).setAll xs vals))) := by
  simp only [atPc, Option.any_eq_true, List.isPerm_iff] at next ⊢
  obtain ⟨l,h,matchNames⟩ := next
  exact ⟨l,h,matchNames.trans ((added _ (Nat.le_of_eq size.symm)).trans
    ((rest perm args).append_left xs)).symm⟩

private theorem inspect {st : PStmt} (ok : verify p md envs)
    (here : atPc (bindings envs) i (List.map Prod.fst V)) (code : strictMeaning p md i = some st) :
    ∃ live, (List.map Prod.fst V).Perm live ∧ (List.map Prod.fst V).Nodup ∧
      row (bindings envs) i (coupon p i) live st := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
  simp only [atPc,Option.any_eq_true] at here
  obtain ⟨live,hl,hperm⟩ := here
  have hi : i < envs.size := by
    apply Nat.lt_of_not_ge; intro h
    simp [bindings,Array.getElem?_eq_none (show envs.size ≤ i by omega)] at hl
  obtain ⟨⟨sz,_⟩,tests⟩ := ok
  have checked := tests i (by omega)
  simp only [hl,code,Option.any_some, Bool.and_eq_true,decide_eq_true_eq] at checked
  have same := List.isPerm_iff.mp hperm
  exact ⟨live,same.symm,same.nodup_iff.mp checked.1,checked.2⟩

/-- No unbounded search. The finite annotation proves linear use along
every terminating execution, including every nested activation. -/
theorem realize (ok : verify p md envs) (run : Returns (strictMeaning p md) H i V vs)
    (here : atPc (bindings envs) i (List.map Prod.fst V)) :
    Execution (strictMeaning p md) H i V vs := by
  induction run with
  | ret code get =>
    obtain ⟨_,perm,nd,h⟩ := inspect ok here code
    have total := perm.trans (List.isPerm_iff.mp h)
    exact .ret code get (total.nodup_iff.mp nd) total
  | invoke code get pre rel target len _ ih =>
    obtain ⟨_,perm,nd,h⟩ := inspect ok here code
    simp only [row,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true] at h
    refine .invoke code get pre rel target len nd
      ((perm.trans h.1).trans ((rest perm _).symm.append_left _)) ?_
    exact ih (advance perm len (h.2 _ (List.mem_of_getElem? target)))
  | call code get _ len _ left right =>
    obtain ⟨_,perm,nd,h⟩ := inspect ok here code
    simp only [row,Bool.and_eq_true,List.isPerm_iff,beq_iff_eq] at h
    obtain ⟨⟨⟨part,size⟩,entry⟩,next⟩ := h
    have count := mapM_length get
    refine .call code get nd ((perm.trans part).trans ((rest perm _).symm.append_left _))
      (by omega) (left ?_) len (right (advance perm len next))
    simp only [atPc,Option.any_eq_true,List.isPerm_iff] at entry ⊢
    obtain ⟨l,hl,same⟩ := entry
    refine ⟨l,hl,same.trans ?_⟩
    simpa [Refine.Env.ofList] using (added [] (xs := _) (vals := _) (by omega)).symm

/-- The entry point starts with precisely the formal variables. -/
theorem at_entry {f : SFunc} {args : List Refine.Value} (ok : verify p md envs)
    (member : f ∈ p.funcs) (arity : args.length = f.params.length)
    (run : Returns (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) vs) :
    Execution (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) vs := by
  apply realize ok run
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ok
  have here := ok.1.2 f member
  simp only [atPc,Option.any_eq_true,List.isPerm_iff] at here ⊢
  obtain ⟨l,hl,same⟩ := here
  refine ⟨l,hl,same.trans ?_⟩
  simpa [Refine.Env.ofList] using
    (added [] (xs := f.params.map Prod.fst) (vals := args) (by simp [arity])).symm


/-- An arbitrary finite prefix, possibly inside a callee. It need not
extend to a returning execution. Resume requires a real callee return. -/
inductive Prefix (P : Nat → Option PStmt) (H : RunContext) (root : Nat)
    (initial : Refine.Env Refine.Value) : Nat → Refine.Env Refine.Value → Prop where
  /-- The initial frame is already reachable. -/
  | start : Prefix P H root initial root initial
  /-- Take any legal branch. -/
  | invoke {i V sem args brs b vals outs t xs} :
      Prefix P H root initial i V → P i = some (.invoke sem args brs) →
      Refine.Env.get V args = some vals → (sem H).pre vals → (sem H).rel b vals outs →
      brs[b]? = some (t,xs) → outs.length = xs.length →
      Prefix P H root initial t ((Refine.Env.drop V args).setAll xs outs)
  /-- Enter a callee without assuming it will return. -/
  | enter {i V entry ps args xs vals} :
      Prefix P H root initial i V → P i = some (.call entry ps args xs) →
      Refine.Env.get V args = some vals →
      Prefix P H root initial entry (Refine.Env.ofList ps vals)
  /-- Restore the suspended frame with the callee’s results. -/
  | resume {i V entry ps args xs vals rets} :
      Prefix P H root initial i V → P i = some (.call entry ps args xs) →
      Refine.Env.get V args = some vals → Returns P H entry (Refine.Env.ofList ps vals) rets →
      rets.length = xs.length →
      Prefix P H root initial (i+1) ((Refine.Env.drop V args).setAll xs rets)

variable {root : Nat} {initial : Refine.Env Refine.Value}

theorem Prefix.safe (h : Prefix P H root initial i V)
    (well : ¬ IllTyped P H root initial) : ¬ IllTyped P H i V := by
  induction h with
  | start => exact well
  | invoke _ c g pr rel dest len ih => exact fun bad => ih (.invoke c g pr rel dest len bad)
  | enter _ c g ih => exact fun bad => ih (.callIn c g bad)
  | resume _ c g ret len ih => exact fun bad => ih (.callRet c g ret len bad)

/-- The annotation is an inductive invariant even for nonterminating calls. -/
theorem Prefix.live (h : Prefix (strictMeaning p md) H root initial i V)
    (ok : verify p md envs) (first : atPc (bindings envs) root (List.map Prod.fst initial)) :
    atPc (bindings envs) i (List.map Prod.fst V) := by
  induction h with
  | start => exact first
  | invoke _ code _ _ _ target len ih =>
    obtain ⟨_,perm,_,test⟩ := inspect ok ih code
    simp only [row,Bool.and_eq_true,List.all_eq_true] at test
    exact advance perm len (test.2 _ (List.mem_of_getElem? target))
  | enter _ code get ih =>
    obtain ⟨_,_,_,test⟩ := inspect ok ih code
    simp only [row,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨_,size⟩,entry⟩,_⟩ := test
    have count := mapM_length get
    simp only [atPc,Option.any_eq_true,List.isPerm_iff] at entry ⊢
    obtain ⟨l,hl,same⟩ := entry
    refine ⟨l,hl,same.trans ?_⟩
    simpa [Refine.Env.ofList] using (added [] (xs := _) (vals := _) (by omega)).symm
  | resume _ code _ _ len ih =>
    obtain ⟨_,perm,_,test⟩ := inspect ok ih code
    simp only [row,Bool.and_eq_true] at test
    exact advance perm len test.2

/-- The live names required at the current program point, in operand order. -/
def operands : PStmt → List Nat
  | .ret xs | .invoke _ xs _ | .call _ _ xs _ => xs

private theorem lookup {x : Nat} (h : x ∈ List.map Prod.fst V) :
    ∃ v, Refine.Env.find? V x = some v := by
  induction V with
  | nil => simp at h
  | cons a V ih =>
    rcases a with ⟨y,v⟩
    by_cases e : x = y
    · exact ⟨v, by simp [Refine.Env.find?,e]⟩
    · simpa [Refine.Env.find?,e] using ih (by simpa [e] using h)

private theorem readAll {args : List Nat} (part : args ⊆ List.map Prod.fst V) :
    ∃ vals, Refine.Env.get V args = some vals := by
  induction args with
  | nil => exact ⟨[],rfl⟩
  | cons a args ih =>
    obtain ⟨v,hv⟩ := lookup (part (by simp : a ∈ a :: args))
    obtain ⟨vs,hvs⟩ := ih (fun _ h => part (List.mem_cons_of_mem _ h))
    exact ⟨v::vs,by simp [Refine.Env.get,List.mapM_cons,hv,show args.mapM V.find? = some vs from hvs]⟩

/-- Every reachable frame can read the complete operand list exactly once,
including before an instruction whose own precondition is still open. -/
theorem Prefix.ready {f : SFunc} {args : List Refine.Value}
    (h : Prefix (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) i V)
    (ok : verify p md envs) (member : f ∈ p.funcs) (arity : args.length = f.params.length) :
    ∃ st vals, strictMeaning p md i = some st ∧ V.get (operands st) = some vals ∧
      (List.map Prod.fst V).Nodup ∧ (operands st).Nodup ∧
      (List.map Prod.fst V).Perm (operands st ++ List.map Prod.fst (V.drop (operands st))) := by
  have start := ok
  simp only [verify,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,List.mem_range] at start
  obtain ⟨⟨size,entry⟩,rows⟩ := start
  have here := h.live ok (by
    have first := entry f member
    simp only [atPc,Option.any_eq_true,List.isPerm_iff] at first ⊢
    obtain ⟨l,hl,same⟩ := first
    exact ⟨l,hl,same.trans (by simpa [Refine.Env.ofList] using
      (added [] (xs := f.params.map Prod.fst) (vals := args) (by simp [arity])).symm)⟩)
  have hi : i < envs.size := by
    apply Nat.lt_of_not_ge; intro bad
    simp [atPc,bindings,Array.getElem?_eq_none (show envs.size ≤ i by omega)] at here
  have test := rows i (by omega)
  cases code : strictMeaning p md i with
  | none => simp [code] at test
  | some st =>
    obtain ⟨l,perm,nd,rule⟩ := inspect ok here code
    have split : l.Perm (operands st ++ kept l (operands st)) := by
      cases st with
      | ret xs =>
        have eq := List.isPerm_iff.mp rule
        have empty : kept l xs = [] := by
          exact List.filter_eq_nil_iff.mpr fun x hx => by simp [eq.mem_iff.mp hx]
        simpa [operands,empty] using eq
      | invoke =>
        simp only [row,Bool.and_eq_true,List.isPerm_iff] at rule
        exact rule.1
      | call =>
        simp only [row,Bool.and_eq_true,List.isPerm_iff] at rule
        exact rule.1.1.1
    have all := (perm.trans split).trans ((rest perm _).symm.append_left _)
    obtain ⟨vals,get⟩ := readAll (V := V) (args := operands st)
      (fun x hx => all.mem_iff.mpr (List.mem_append_left _ hx))
    exact ⟨st,vals,rfl,get,nd,(List.nodup_append.mp (all.nodup_iff.mp nd)).1,all⟩

end HairyCairoChecker.V1.Linear
