import HairyCairoSpec.SourceSierra.Operation

/-!
# Running the source on symbolic states

`SCfg.step` makes one step of the source machine on a symbolic configuration. `step_sound` says that
the step does not change the meaning in the reference semantics, in a world where the facts hold.
A test that the facts leave open is returned as a question. A step over a gas site is marked
(`Move.tick`): it holds when the withdrawal there does not fail. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

/-! ## Configurations -/

/-- A symbolic context. The cases are those of `Frame`. -/
inductive SFrame where
  /-- See `Frame.args`. -/
  | args (h : Head) (done : List SV) (rest : List Expr)
  /-- See `Frame.tup`. -/
  | tup (done : List SOpd) (rest : List Expr)
  /-- See `Frame.fields`. -/
  | fields (n : Nat) (done : List (Nat × SV)) (k : Nat) (rest : List (Nat × Expr))
  /-- See `Frame.mat`. -/
  | mat (arms : List Expr)
  /-- See `Frame.read`. -/
  | read
  /-- See `Frame.letB`. -/
  | letB (b : Expr)
  /-- See `Frame.scope`. -/
  | scope (base : Nat)
  /-- See `Frame.seqB`. -/
  | seqB (b : Expr)
  /-- See `Frame.assign`. -/
  | assign (p : Place)
  /-- See `Frame.loop`. -/
  | loop (t : Ty) (b : Expr)
  /-- See `Frame.brk`. -/
  | brk
  /-- See `Frame.ret`. -/
  | ret
  /-- See `Frame.leave`. -/
  | leave (d : Decl) (caller : List SV) (refs : List Place)

/-- Struct fields in a world. -/
def fieldDens (w : World) (vs : List (Nat × SV)) : List (Nat × Val) :=
  vs.map fun x => (x.1, x.2.den w)

/-- The context in a world. -/
def SFrame.den (w : World) : SFrame → Frame
  | .args h d r => .args h (SV.dens w d) r
  | .tup d r => .tup (SOpd.dens w d) r
  | .fields n d k r => .fields n (fieldDens w d) k r
  | .mat a => .mat a
  | .read => .read
  | .letB b => .letB b
  | .scope n => .scope n
  | .seqB b => .seqB b
  | .assign p => .assign p
  | .loop t b => .loop t b
  | .brk => .brk
  | .ret => .ret
  | .leave d c r => .leave d (SV.dens w c) r

/-- `SFrame.den` for each context. -/
def SFrame.dens (w : World) (fs : List SFrame) : List Frame := fs.map (·.den w)

theorem SFrame.dens_cons {w : World} {f : SFrame} {fs : List SFrame} :
    SFrame.dens w (f :: fs) = f.den w :: SFrame.dens w fs := rfl

theorem SFrame.dens_append {w : World} {as bs : List SFrame} :
    SFrame.dens w (as ++ bs) = SFrame.dens w as ++ SFrame.dens w bs := List.map_append

/-- All variables are below `n`. -/
def SFrame.within (n : Nat) : SFrame → Bool
  | .args _ d _ => SV.withins n d
  | .tup d _ => SOpd.withins n d
  | .fields _ d _ _ => d.all fun x => x.2.within n
  | .leave _ c _ => SV.withins n c
  | _ => true

theorem SFrame.den_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) {f : SFrame}
    (b : f.within n = true) : f.den w = f.den w' := by
  cases f <;> simp only [within] at b <;> simp only [den]
  case args => rw [SV.dens_congr h b]
  case tup => rw [SOpd.dens_congr h b]
  case fields =>
    simp only [fieldDens]
    congr 1
    refine List.map_congr_left fun x m => ?_
    rw [SV.den_congr h (List.all_eq_true.mp b x m)]
  case leave => rw [SV.dens_congr h b]

/-- What a symbolic configuration looks at. -/
inductive SFocus where
  /-- An expression. -/
  | eval (e : Expr)
  /-- The body of a function. -/
  | enter (f : Nat)
  /-- A result. -/
  | give (o : SOpd)
  /-- `break`. -/
  | brk (v : SV)
  /-- `continue`. -/
  | cont
  /-- `return`. -/
  | ret (v : SV)
  /-- A panic with this data. -/
  | stop (d : List Term)
  /-- A withdrawal of gas failed. -/
  | out

/-- The focus in a world. -/
def SFocus.den (w : World) : SFocus → Focus
  | .eval e => .eval e
  | .enter f => .enter f
  | .give o => .give (.val (o.den w))
  | .brk v => .give (.jump (.brk (v.den w)))
  | .cont => .give (.jump .cont)
  | .ret v => .give (.jump (.ret (v.den w)))
  | .stop d => .stop (words w d)
  | .out => .out

/-- Replaces the variables. -/
def SFocus.subst (g : Nat → Term) : SFocus → SFocus
  | .eval e => .eval e
  | .enter f => .enter f
  | .give o => .give (o.subst g)
  | .brk v => .brk (v.subst g)
  | .cont => .cont
  | .ret v => .ret (v.subst g)
  | .stop d => .stop (d.map (Term.subst g))
  | .out => .out

/-- All variables are below `n`. -/
def SFocus.within (n : Nat) : SFocus → Bool
  | .eval _ | .enter _ | .cont | .out => true
  | .give o => o.within n
  | .brk v | .ret v => v.within n
  | .stop d => d.all (Term.below n)

theorem words_subst {w : World} {g : Nat → Term} (d : List Term) :
    words w (d.map (Term.subst g)) = words (fun i => (g i).eval w) d := by
  simp only [words, List.map_map]
  exact List.map_congr_left fun t _ => by simp only [Function.comp, Term.eval_subst]

theorem words_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) {d : List Term}
    (b : d.all (Term.below n) = true) : words w d = words w' d :=
  List.map_congr_left fun t m => by rw [Term.eval_congr h (List.all_eq_true.mp b t m)]

theorem SFocus.den_subst {w : World} {g : Nat → Term} (f : SFocus) :
    (f.subst g).den w = f.den fun i => (g i).eval w := by
  cases f <;> simp only [subst, den, SOpd.den_subst, SV.den_subst, words_subst]

theorem SFocus.den_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) {f : SFocus}
    (b : f.within n = true) : f.den w = f.den w' := by
  cases f <;> simp only [within] at b <;> simp only [den]
  case give => rw [SOpd.den_congr h b]
  case brk | ret => rw [SV.den_congr h b]
  case stop => rw [words_congr h b]

/-- A symbolic configuration. The gas account is not part of it. -/
structure SCfg where
  /-- The part that runs. -/
  focus : SFocus
  /-- What waits, innermost first. -/
  stack : List SFrame := []
  /-- The frame. -/
  env : List SV

/-- The configuration in a world, after `v` gas sites. -/
def SCfg.den (w : World) (v : Nat) (c : SCfg) : Cfg :=
  ⟨c.focus.den w, SFrame.dens w c.stack, ⟨SV.dens w c.env, v⟩⟩

/-- All variables are below `n`. -/
def SCfg.within (n : Nat) (c : SCfg) : Bool :=
  c.focus.within n && c.stack.all (·.within n) && SV.withins n c.env

theorem SCfg.den_congr {n : Nat} {w w' : World} (h : ∀ i < n, w i = w' i) {c : SCfg}
    (b : c.within n = true) (v : Nat) : c.den w v = c.den w' v := by
  simp only [within, Bool.and_eq_true] at b
  simp only [den, SFocus.den_congr h b.1.1, SV.dens_congr h b.2]
  congr 1
  exact List.map_congr_left fun f m => SFrame.den_congr h (List.all_eq_true.mp b.1.2 f m)

/-! ## Endings -/

/-- How a symbolic run ends: the focus of a configuration without contexts, and the frame. -/
structure SEnd where
  /-- A result, a jump or a panic. -/
  focus : SFocus
  /-- The frame. -/
  env : List SV

/-- The result in a world, after `v` gas sites. -/
def SEnd.den (w : World) (v : Nat) (e : SEnd) : Res Opd :=
  match e.focus with
  | .give o => .ok (o.den w) ⟨SV.dens w e.env, v⟩
  | .brk x => .jump (.brk (x.den w)) ⟨SV.dens w e.env, v⟩
  | .cont => .jump .cont ⟨SV.dens w e.env, v⟩
  | .ret x => .jump (.ret (x.den w)) ⟨SV.dens w e.env, v⟩
  | .stop d => .halt (.panic (words w d)) v
  | .out => .halt .outOfGas v
  | .eval _ | .enter _ => .stuck

/-- Replaces the variables. -/
def SEnd.subst (g : Nat → Term) (e : SEnd) : SEnd := ⟨e.focus.subst g, SV.substs g e.env⟩

theorem SEnd.den_subst {w : World} {g : Nat → Term} (v : Nat) (e : SEnd) :
    (e.subst g).den w v = e.den (fun i => (g i).eval w) v := by
  obtain ⟨f, env⟩ := e
  cases f <;> simp only [subst, SFocus.subst, den, SOpd.den_subst, SV.den_subst, SV.dens_substs,
    words_subst]

/-! ## Literals -/

mutual
/-- A literal as a symbolic value. -/
def SV.ofVal : Val → SV
  | .felt x => .felt (.num (x.val : Nat))
  | .int t z => .int t (.num z)
  | .tup vs => .tup (SV.ofVals vs)
  | .enm k v => .enm k (SV.ofVal v)
  | .arr vs => .arr (SV.ofVals vs)
/-- `ofVal` for each value. -/
def SV.ofVals : List Val → List SV
  | [] => []
  | v :: vs => SV.ofVal v :: SV.ofVals vs
end

mutual
theorem SV.den_ofVal {w : World} : ∀ v : Val, (SV.ofVal v).den w = v
  | .felt x => by simp only [ofVal, den, Term.eval, ofInt_val]
  | .int t z => rfl
  | .tup vs | .arr vs => by simp only [ofVal, den, SV.dens_ofVals vs]
  | .enm k v => by simp only [ofVal, den, SV.den_ofVal v]
theorem SV.dens_ofVals {w : World} : ∀ vs : List Val, SV.dens w (SV.ofVals vs) = vs
  | [] => rfl
  | v :: vs => by simp only [ofVals, dens, SV.den_ofVal v, SV.dens_ofVals vs]
end

/-! ## Steps -/

/-- The first step of an expression, as in `push`. -/
def SCfg.push : Expr → Option (SFocus × List SFrame)
  | .lit v => some (.give (.val (.ofVal v)), [])
  | .place p => some (.give (.place p), [])
  | .tuple [] => some (.give (.tup []), [])
  | .tuple (e :: es) => some (.eval e, [.tup [] es])
  | .prim p (e :: es) => some (.eval e, [.args (.prim p) [] es])
  | .call f (e :: es) rs => some (.eval e, [.args (.call f rs) [] es])
  | .struct ((k, e) :: es) => some (.eval e, [.fields (es.length + 1) [] k es])
  | .mat _ e arms => some (.eval e, [.mat arms])
  | .letE _ e b => some (.eval e, [.letB b])
  | .seq _ a b => some (.eval a, [.seqB b])
  | .assign p e => some (.eval e, [.assign p])
  | .brk e => some (.eval e, [.brk])
  | .ret e => some (.eval e, [.ret])
  | .cont => some (.cont, [])
  | _ => none

theorem SCfg.push_of {e : Expr} {g : SFocus} {fs : List SFrame} (h : SCfg.push e = some (g, fs))
    (w : World) : SourceSierra.push e = some (g.den w, SFrame.dens w fs) := by
  unfold push at h
  split at h <;> cases h <;>
    simp only [SourceSierra.push, SFocus.den, SOpd.den, SOpd.dens, SV.den_ofVal, SFrame.dens,
      List.map_cons, List.map_nil, SFrame.den, SV.dens, fieldDens]

/-- The result of one step. -/
inductive Move where
  /-- Go on. -/
  | go (c : SCfg)
  /-- Go on after a gas site. -/
  | tick (c : SCfg)
  /-- This fact must be decided first. -/
  | ask (f : Fact)
  /-- Not supported, with the reason. -/
  | refuse (why : String)

/-- The step for the result of an operation. -/
def SReply.move (r : SReply) (fs : List SFrame) (env : List SV) : Move :=
  match r with
  | .value v => .go ⟨.give (.val v), fs, env⟩
  | .panic d => .go ⟨.stop d, [], env⟩
  | .ask f => .ask f
  | .refuse why => .refuse why

/-- The step into a function. -/
def SCfg.callMove (P : Program) (facts : List Fact) (f : Nat) (rs : List Place) (vs : List SV)
    (fs : List SFrame) (env : List SV) : Move :=
  match P[f]?, SOpd.readPlaces env rs with
  | some d, some ws =>
    if SV.hasAll facts d.args vs && SV.hasAll facts d.refs ws then
      .go ⟨.enter f, .leave d env rs :: fs, vs ++ ws⟩
    else .refuse "argument types"
  | _, _ => .refuse "an unknown function or place"

/-- Puts struct fields into order, as `inOrder` does. -/
def ordered (n : Nat) (fs : List (Nat × SV)) : Option (List SV) :=
  (List.range n).mapM fun k => (fs.find? (·.1 = k)).map (·.2)

/-- Writes one place. -/
def writeOne (env : List SV) (p : Place) (v : SV) : Option (List SV) := do
  let old ← env[p.slot]?
  let new ← old.set p.path v
  some (env.set p.slot new)

/-- Writes several places in order. -/
def writes (env : List SV) : List (Place × SV) → Option (List SV)
  | [] => some env
  | (p, v) :: r => do writes (← writeOne env p v) r

/-- The step out of a function. -/
def SCfg.leaveMove (facts : List Fact) (v : SV) (d : Decl) (caller : List SV) (rs : List Place)
    (fs : List SFrame) (env : List SV) : Move :=
  let results := env.drop d.args.length
  if SV.has facts d.out v && SV.hasAll facts d.refs results then
    match writes caller (rs.zip results) with
    | some env => .go ⟨.give (.val v), fs, env⟩
    | none => .refuse "a ref place"
  else .refuse "result types"

/-- A context receives a value that must be read. -/
def SCfg.receive (P : Program) (facts : List Fact) (hints : List Division) (v : SV)
    (env : List SV) (fs : List SFrame) : SFrame → Move
  | .args h done (e :: es) => .go ⟨.eval e, .args h (done ++ [v]) es :: fs, env⟩
  | .args (.prim p) done [] => (SV.apply facts hints p (done ++ [v])).move fs env
  | .args (.call f rs) done [] => SCfg.callMove P facts f rs (done ++ [v]) fs env
  | .fields n done k ((l, e) :: es) =>
      .go ⟨.eval e, .fields n (done ++ [(k, v)]) l es :: fs, env⟩
  | .fields n done k [] => match ordered n (done ++ [(k, v)]) with
      | some vs => .go ⟨.give (.val (.tup vs)), fs, env⟩
      | none => .refuse "a missing field"
  | .mat arms => match v with
      | .enm k x => match arms[k]? with
        | some a => .go ⟨.eval a, .scope env.length :: .read :: fs, env ++ [x]⟩
        | none => .refuse "a missing arm"
      | _ => .refuse "a match on a value that is not an enum"
  | .read => .go ⟨.give (.val v), fs, env⟩
  | .letB b => .go ⟨.eval b, .scope env.length :: fs, env ++ [v]⟩
  | .assign p => match writeOne env p v with
      | some env => .go ⟨.give (.val .unit), fs, env⟩
      | none => .refuse "a place"
  | .brk => .go ⟨.brk v, fs, env⟩
  | .ret => .go ⟨.ret v, fs, env⟩
  | .leave d caller rs => SCfg.leaveMove facts v d caller rs fs env
  | .tup .. | .scope _ | .seqB _ | .loop .. => .refuse "a context that does not read"

/-- A jump leaves a context. -/
def SCfg.jumpMove (facts : List Fact) (j : SFocus) (env : List SV) (fs : List SFrame) :
    SFrame → Move
  | .scope n => .go ⟨j, fs, env.take n⟩
  | .leave d caller rs => match j with
      | .ret v => SCfg.leaveMove facts v d caller rs fs env
      | _ => .refuse "a stray jump"
  | .loop t b => match j with
      | .brk v => .go ⟨.give (.val v), fs, env⟩
      | .cont => .go ⟨.eval (.loop t b), fs, env⟩
      | _ => .go ⟨j, fs, env⟩
  | _ => .go ⟨j, fs, env⟩

/-- **One step.** -/
def SCfg.step (P : Program) (facts : List Fact) (hints : List Division) (c : SCfg) : Move :=
  match c.focus with
  | .stop _ | .out => .refuse "the run ended"
  | .enter f => match P[f]? with
    | some d => if d.site then .tick { c with focus := .eval d.body }
        else .go { c with focus := .eval d.body }
    | none => .refuse "an unknown function"
  | .eval (.call f [] rs) => SCfg.callMove P facts f rs [] c.stack c.env
  | .eval (.prim p []) => (SV.apply facts hints p []).move c.stack c.env
  | .eval (.struct []) => .go { c with focus := .give (.val (.tup [])) }
  | .eval (.loop t b) => .tick { c with focus := .eval b, stack := .loop t b :: c.stack }
  | .eval e => match SCfg.push e with
    | some (g, fs) =>
      match e with
      | .call f _ _ => if (P[f]?).isSome then .go ⟨g, fs ++ c.stack, c.env⟩
          else .refuse "an unknown function"
      | _ => .go ⟨g, fs ++ c.stack, c.env⟩
    | none => .refuse "an expression"
  | .give o => match c.stack with
    | [] => .refuse "the run ended"
    | .tup done (e :: es) :: fs => .go ⟨.eval e, .tup (done ++ [o]) es :: fs, c.env⟩
    | .tup done [] :: fs => .go ⟨.give (.tup (done ++ [o])), fs, c.env⟩
    | .seqB b :: fs => .go ⟨.eval b, fs, c.env⟩
    | .loop t b :: fs => .go ⟨.eval (.loop t b), fs, c.env⟩
    | .scope n :: fs => match o.close c.env n with
      | some p => .go ⟨.give p, fs, c.env.take n⟩
      | none => .refuse "a place"
    | f :: fs => match o.force c.env with
      | some v => SCfg.receive P facts hints v c.env fs f
      | none => .refuse "a place"
  | j => match c.stack with
    | [] => .refuse "the run ended"
    | f :: fs => SCfg.jumpMove facts j c.env fs f

/-! ## Soundness -/

variable {P : Program} {cut : Option Nat} {w : World} {facts : List Fact} {hints : List Division}

/-- What a step claims about the meaning. -/
def Move.Of (P : Program) (cut : Option Nat) (w : World) (v : Nat) (r : Res Opd) : Move → Prop
  | .go c => r = (c.den w v).den P cut
  | .tick c => cut ≠ some v → r = (c.den w (v + 1)).den P cut
  | .ask _ | .refuse _ => True

theorem SReply.move_of {r : SReply} {x : Reply} (h : r.Of w x) (fs : List SFrame) (env : List SV)
    (v : Nat) : (r.move fs env).Of P cut w v
      (resume P cut (SFrame.dens w fs) (result ⟨SV.dens w env, v⟩ x)) := by
  cases r with
  | value => simp only [SReply.Of] at h; subst h; rfl
  | panic => simp only [SReply.Of] at h; subst h; exact resume_halt
  | ask | refuse => trivial

theorem SCfg.callMove_of (h : Holds w facts) (f : Nat) (rs : List Place) (vs : List SV)
    (fs : List SFrame) (env : List SV) (v : Nat) :
    (SCfg.callMove P facts f rs vs fs env).Of P cut w v
      (resume P cut (SFrame.dens w fs) (Head.run P cut (.call f rs) (SV.dens w vs)
        ⟨SV.dens w env, v⟩)) := by
  unfold callMove
  split
  · next d ws hd hw =>
    split
    · next t =>
      simp only [Bool.and_eq_true] at t
      have refs := SOpd.readPlaces_sound (w := w) hw
      simp only [Move.Of]
      rw [head_call (s := ⟨SV.dens w env, v⟩) hd refs
        (by rw [SV.hasAll_sound h t.1, SV.hasAll_sound h t.2]; rfl)]
      simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, SV.dens_eq, List.map_append]
    · trivial
  · trivial

theorem ordered_sound {n : Nat} {fs : List (Nat × SV)} {vs : List SV}
    (h : ordered n fs = some vs) : inOrder n (fieldDens w fs) = some (SV.dens w vs) := by
  unfold ordered at h
  unfold inOrder
  rw [SV.dens_eq]
  generalize List.range n = ks at *
  induction ks generalizing vs with
  | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h ⊢; subst h; rfl
  | cons k ks ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨a, ha, as, has, rfl⟩ := h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    refine ⟨x.2.den w, ?_, _, ih has, rfl⟩
    simp only [fieldDens, List.find?_map, Function.comp_def, hx, Option.map_some]

theorem writeOne_sound {env env' : List SV} {p : Place} {x : SV}
    (h : writeOne env p x = some env') :
    ∃ old new, (SV.dens w env)[p.slot]? = some old ∧ old.set p.path (x.den w) = some new ∧
      SV.dens w env' = (SV.dens w env).set p.slot new := by
  simp only [writeOne, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨old, ho, new, hn, rfl⟩ := h
  exact ⟨_, _, SV.dens_get ho, SV.set_den hn, by simp only [SV.dens_eq, List.map_set]⟩

theorem writes_sound : ∀ {l : List Place} {vs env env' : List SV} {v : Nat},
    writes env (l.zip vs) = some env' →
    writeAll (l.zip (SV.dens w vs)) ⟨SV.dens w env, v⟩ = .ok () ⟨SV.dens w env', v⟩
  | [], _, _, _, _, h => by cases h; rfl
  | _ :: _, [], _, _, _, h => by cases h; rfl
  | p :: ps, x :: xs, env, env', v, h => by
    simp only [List.zip_cons_cons, writes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, h, r⟩ := h
    obtain ⟨old, new, a, b, c⟩ := writeOne_sound (w := w) h
    simp only [SV.dens, List.zip_cons_cons, writeAll]
    rw [bind_ok (writePlace_ok (s := ⟨SV.dens w env, v⟩) a b), ← c]
    exact writes_sound r

/-- One more value. -/
theorem dens_snoc (vs : List SV) (x : SV) :
    SV.dens w (vs ++ [x]) = SV.dens w vs ++ [x.den w] := by
  simp only [SV.dens_eq, List.map_append, List.map_cons, List.map_nil]

theorem dens_drop (n : Nat) (vs : List SV) : SV.dens w (vs.drop n) = (SV.dens w vs).drop n := by
  simp only [SV.dens_eq, List.map_drop]

theorem dens_take (n : Nat) (vs : List SV) : SV.dens w (vs.take n) = (SV.dens w vs).take n := by
  simp only [SV.dens_eq, List.map_take]

theorem SCfg.leaveMove_of (h : Holds w facts) {x : SV} {j : Flow Opd} {d : Decl}
    {caller env : List SV} {rs : List Place} {fs : List SFrame} {v : Nat}
    (r : (∃ o : Opd, j = .val o ∧ o.force (SV.dens w env) = some (x.den w)) ∨
      j = .jump (.ret (x.den w))) :
    (SCfg.leaveMove facts x d caller rs fs env).Of P cut w v
      ((⟨.give j, .leave d (SV.dens w caller) rs :: SFrame.dens w fs, ⟨SV.dens w env, v⟩⟩ :
        Cfg).den P cut) := by
  unfold leaveMove
  simp only
  split
  · next t =>
    simp only [Bool.and_eq_true] at t
    split
    · next env' put =>
      refine leave_val r ?_ (env := SV.dens w env') ?_
      · rw [SV.has_sound h t.1, ← dens_drop, SV.hasAll_sound h t.2]; rfl
      · rw [← dens_drop]; exact writes_sound put
    · trivial
  · trivial

theorem SCfg.receive_of (h : Holds w facts) {o : SOpd} {x : SV} {env : List SV}
    (r : o.force env = some x) (fs : List SFrame) (f : SFrame) (v : Nat) :
    (SCfg.receive P facts hints x env fs f).Of P cut w v
      (((⟨.give o, f :: fs, env⟩ : SCfg).den w v).den P cut) := by
  have r := SOpd.force_sound (w := w) r
  simp only [den, SFocus.den, SFrame.dens_cons]
  unfold receive
  split <;> simp only [SFrame.den]
  case h_1 =>
    exact (args_next r).trans (by
      simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, SV.dens_eq, List.map_append,
        List.map_cons, List.map_nil])
  case h_2 p done =>
    rw [args_prim r]
    have := SReply.move_of (P := P) (cut := cut) (SV.apply_of h hints p (done ++ [x])) fs env v
    rwa [dens_snoc] at this
  case h_3 f rs done =>
    have := callMove_of (P := P) (cut := cut) h f rs (done ++ [x]) fs env v
    rw [give_den]
    simp only [Frame.run, onVal]
    rw [bind_ok (force_ok r)]
    simp only [values, pure_run]
    rwa [dens_snoc] at this
  case h_4 =>
    exact (fields_next r).trans (by
      simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, fieldDens, List.map_append,
        List.map_cons, List.map_nil])
  case h_5 n done k =>
    split
    · next vs e =>
      refine fields_last r (vs := SV.dens w vs) ?_
      have := ordered_sound (w := w) e
      simpa only [fieldDens, List.map_append, List.map_cons, List.map_nil] using this
    · trivial
  case h_6 arms =>
    split
    · next k y =>
      split
      · next a e =>
        refine (mat_arm r e).trans ?_
        simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, SV.dens_eq, List.map_append,
          List.map_cons, List.map_nil, List.length_map]
      · trivial
    · trivial
  case h_7 => exact read_val r
  case h_8 =>
    refine (let_body r).trans ?_
    simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, SV.dens_eq, List.map_append,
      List.map_cons, List.map_nil, List.length_map]
  case h_9 p =>
    split
    · next env' e =>
      obtain ⟨old, new, a, b, c⟩ := writeOne_sound (w := w) e
      refine (assign_val r a b).trans ?_
      simp only [den, SFocus.den, SOpd.den, SV.den, SV.dens, c]
    · trivial
  case h_10 => exact brk_val r
  case h_11 => exact ret_val r
  case h_12 => exact leaveMove_of h (.inl ⟨_, rfl, r⟩)
  all_goals trivial

/-- The focus of a jump. -/
def SFocus.isJump : SFocus → Bool
  | .brk _ | .cont | .ret _ => true
  | _ => false

theorem SCfg.jumpMove_of (h : Holds w facts) {j : SFocus} (jump : j.isJump = true)
    (env : List SV) (fs : List SFrame) (f : SFrame) (v : Nat) :
    (SCfg.jumpMove facts j env fs f).Of P cut w v
      (((⟨j, f :: fs, env⟩ : SCfg).den w v).den P cut) := by
  obtain ⟨k, e⟩ : ∃ k, j.den w = .give (.jump k) := by
    cases j <;> first | exact ⟨_, rfl⟩ | cases jump
  unfold jumpMove
  split
  · simp only [Move.Of, den, e, SFrame.dens_cons, SFrame.den, dens_take]
    exact jump_scope
  · split
    · exact leaveMove_of h (.inr rfl)
    · trivial
  · next t b =>
    split
    · exact loop_break
    · exact loop_next (.inr rfl)
    · next no no' =>
      cases j with
      | brk v => exact (no v rfl).elim
      | cont => exact (no' rfl).elim
      | ret v => exact loop_return
      | _ => cases jump
  · next no no' no'' =>
    simp only [Move.Of, den, e, SFrame.dens_cons]
    refine jump_pass ?_
    cases f <;> first
      | rfl | exact (no _ rfl).elim | exact (no' _ _ _ rfl).elim | exact (no'' _ _ rfl).elim

/-- **A step is an equation of the reference semantics.** -/
theorem SCfg.step_sound (h : Holds w facts) (c : SCfg) (v : Nat) :
    (c.step P facts hints).Of P cut w v ((c.den w v).den P cut) := by
  obtain ⟨g, stack, env⟩ := c
  unfold step
  split
  · trivial
  · trivial
  · next f e =>
    simp only at e; subst e
    split
    · next d hd =>
      split
      · next site => exact fun here => enter_site (s := ⟨SV.dens w env, v⟩) hd site here
      · next site => exact enter_den hd (by simpa using site)
    · trivial
  · next f rs e =>
    simp only at e; subst e
    have := callMove_of (P := P) (cut := cut) h f rs [] stack env v
    have same : (((⟨.eval (.call f [] rs), stack, env⟩ : SCfg).den w v).den P cut) =
        resume P cut (SFrame.dens w stack) (Head.run P cut (.call f rs) (SV.dens w [])
          ⟨SV.dens w env, v⟩) := by
      refine congrArg (resume P cut _) ?_
      show Cairo.den P cut (Expr.call f [] rs) _ = _
      rw [den_unfold]
      simp only [Cairo.step, values, Head.run, SV.dens]
      cases P[f]? <;> rfl
    rwa [same]
  · next p e =>
    simp only at e; subst e
    have := SReply.move_of (P := P) (cut := cut) (SV.apply_of h hints p []) stack env v
    rwa [SV.dens, ← prim_nil] at this
  · next e => simp only at e; subst e; exact struct_nil
  · next t b e => simp only at e; subst e; exact fun here => loop_den (s := ⟨SV.dens w env, v⟩) here
  · next e _ _ _ _ eq =>
    simp only at eq; subst eq
    split
    · next g fs q =>
      have q := push_of q w
      have go : (∀ f as rs, e = .call f as rs → ∃ d, P[f]? = some d) →
          (Move.go ⟨g, fs ++ stack, env⟩).Of P cut w v
            (((⟨.eval e, stack, env⟩ : SCfg).den w v).den P cut) := fun known =>
        (push_den q known).trans (by simp only [den, SFrame.dens_append])
      split
      · split
        · next known =>
          exact go fun _ _ _ same => by cases same; exact Option.isSome_iff_exists.mp known
        · trivial
      · next no => exact go fun f as rs same => (no f as rs same).elim
    · trivial
  · next o e =>
    simp only at e; subst e
    simp only
    split
    · trivial
    · refine tup_next.trans ?_
      simp only [den, SFocus.den, SFrame.dens_cons, SFrame.den, SOpd.dens_append, SOpd.dens]
      rfl
    · refine tup_last.trans ?_
      simp only [den, SFocus.den, SOpd.den, SOpd.dens_append, SOpd.dens]
      rfl
    · exact seq_next
    · exact loop_next (.inl ⟨_, rfl⟩)
    · split
      · next p q =>
        refine (scope_val (SOpd.close_sound q)).trans ?_
        simp only [den, SFocus.den, dens_take]
        rfl
      · trivial
    · split
      · next x q => exact receive_of h q _ _ v
      · trivial
  · next no₁ no₅ no₂ _ _ _ _ no₃ no₄ =>
    simp only
    split
    · trivial
    · refine jumpMove_of h ?_ _ _ _ v
      cases g <;> first | rfl | skip
      · exact (no₃ _ rfl).elim
      · exact (no₂ _ rfl).elim
      · exact (no₄ _ rfl).elim
      · exact (no₁ _ rfl).elim
      · exact (no₅ rfl).elim

/-- The next step is a gas site. -/
def SCfg.atSite (P : Program) (c : SCfg) : Bool :=
  match c.focus with
  | .enter f => (P[f]?).any (·.site)
  | .eval (.loop _ _) => true
  | _ => false

/-- **A withdrawal that fails there ends the run.** -/
theorem SCfg.atSite_fail {c : SCfg} (h : c.atSite P = true) (v : Nat) :
    (c.den w v).den P (some v) = .halt .outOfGas v := by
  obtain ⟨g, stack, env⟩ := c
  unfold atSite at h
  split at h
  · next f e =>
    simp only at e; subst e
    obtain ⟨d, hd, site⟩ := Option.any_eq_true .. |>.mp h
    exact enter_fail (s := ⟨SV.dens w env, v⟩) hd site
  · next t b e => simp only at e; subst e; exact loop_fail (s := ⟨SV.dens w env, v⟩)
  · cases h

/-- The ending of a configuration that has nothing left to do. -/
def SCfg.ending? (c : SCfg) : Option SEnd :=
  match c.focus, c.stack with
  | .stop d, _ => some ⟨.stop d, []⟩
  | .out, _ => some ⟨.out, []⟩
  | .give o, [] => some ⟨.give o, c.env⟩
  | .brk x, [] => some ⟨.brk x, c.env⟩
  | .cont, [] => some ⟨.cont, c.env⟩
  | .ret x, [] => some ⟨.ret x, c.env⟩
  | _, _ => none

/-- A finished configuration has the meaning of its ending. -/
theorem SCfg.ending_sound {c : SCfg} {e : SEnd} (h : c.ending? = some e) (w : World) (v : Nat) :
    (c.den w v).den P cut = e.den w v ∧ (e.den w v).visits = some v := by
  obtain ⟨g, stack, env⟩ := c
  unfold ending? at h
  split at h <;> cases h
  · next q => simp only at q; subst q; exact ⟨stop_den, rfl⟩
  · next q => simp only at q; subst q; exact ⟨out_den, rfl⟩
  all_goals
    next q q' => simp only at q q'; subst q q'; exact ⟨rfl, rfl⟩

/-! ## Controls -/

/-- Runs until the end or the first question. -/
def SCfg.run (P : Program) (facts : List Fact) : Nat → SCfg → SCfg
  | 0, c => c
  | n + 1, c => match c.step P facts [] with
    | .go c' | .tick c' => SCfg.run P facts n c'
    | _ => c

private def seven : Expr := .seq .unit (.assign ⟨0, []⟩ (.lit (.felt 7))) (.place ⟨0, []⟩)

/-- `(x, { x = 7; x })` is `(7, 7)`, and `x - { x = 7; x }` is `1 - 7`, as in the reference. -/
example : ((SCfg.run [] [] 30 ⟨.eval (.letE .unit (.tuple [.place ⟨0, []⟩, seven])
      (.place ⟨1, []⟩)), [], [.felt (.num 1)]⟩).ending? matches
        some ⟨.give (.val (.tup [.felt (.num 7), .felt (.num 7)])), _⟩) = true ∧
    ((SCfg.run [] [] 30 ⟨.eval (.prim (.feltAr .sub) [.place ⟨0, []⟩, seven]), [],
      [.felt (.num 1)]⟩).ending? matches
        some ⟨.give (.val (.felt (.sub (.num 1) (.num 7)))), _⟩) = true := by decide +kernel

private def rounds : Expr := .loop .unit (.seq .never (.mat [.unit, .unit]
  (.prim (.eq .felt) [.place ⟨0, []⟩, .lit (.felt 2)])
  [.assign ⟨0, []⟩ (.prim (.feltAr .add) [.place ⟨0, []⟩, .lit (.felt 1)]), .brk (.lit .unit)])
  (.lit .unit))

/-- A loop runs round by round, and `break` leaves it. A failed withdrawal is an ending of its own,
different from a panic. -/
example : ((SCfg.run [] [] 60 ⟨.eval rounds, [], [.felt (.num 0)]⟩).ending? matches
      some ⟨.give (.val (.tup [])), [.felt (.add (.add (.num 0) (.num 1)) (.num 1))]⟩) = true ∧
    (⟨.eval rounds, [], [.felt (.num 0)]⟩ : SCfg).atSite [] = true ∧
    ((⟨.out, [.read], []⟩ : SCfg).ending? matches some ⟨.out, _⟩) = true := by decide +kernel

end HairyCairoSpec.SourceSierra
