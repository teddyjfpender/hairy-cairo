import HairyCairoSpec.Cairo.Reader

/-!
# The source as a machine

The validator runs source and Sierra side by side, so it needs a source state between two steps. A
`Cfg` is such a state: a focus, the contexts that wait for it, and the frame. `Cfg.den` gives it a
meaning in the reference semantics, and every step below is an equation of that meaning. This file
therefore adds no semantics of its own. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Cairo

/-- What waits for its operands. -/
inductive Head where
  /-- A corelib operation. -/
  | prim (p : Prim)
  /-- A call with its `ref` places. -/
  | call (f : Nat) (refs : List Place)

/-- One waiting context. -/
inductive Frame where
  /-- Read the operand, go on with the others, and then run the head. -/
  | args (h : Head) (done : List Val) (rest : List Expr)
  /-- Tuple members. They stay unread. -/
  | tup (done : List Opd) (rest : List Expr)
  /-- Struct fields, `n` in all. -/
  | fields (n : Nat) (done : List (Nat × Val)) (k : Nat) (rest : List (Nat × Expr))
  /-- Choose an arm. -/
  | mat (arms : List Expr)
  /-- Read the operand and leave its value. -/
  | read
  /-- Bind the value in a body. -/
  | letB (b : Expr)
  /-- Leave a scope that began above `base` slots. -/
  | scope (base : Nat)
  /-- Forget the value and go on. -/
  | seqB (b : Expr)
  /-- Write a place. -/
  | assign (p : Place)
  /-- The end of a loop round. -/
  | loop (t : Ty) (b : Expr)
  /-- `break`. -/
  | brk
  /-- `return`. -/
  | ret
  /-- Return to the caller. -/
  | leave (d : Decl) (caller : List Val) (refs : List Place)

variable (P : Program) (cut : Option Nat)

noncomputable section

/-- What a head does with its operands. -/
def Head.run : Head → List Val → M Opd
  | .prim p, vs => do pure (.val (← reply (p.eval vs)))
  | .call f rs, vs => do
      let d ← lift P[f]?
      let caller ← getEnv
      let ws ← lift (Place.readAll caller rs)
      require (Ty.hasAll d.args vs && Ty.hasAll d.refs ws)
      enter (visit cut) d.site
      setEnv (vs ++ ws)
      let out ← M.seq (value (den P cut d.body)) returned
      leaveCall d caller rs out

/-- Continue with a value, and pass jumps on. -/
def onVal {α β : Type} (k : α → M β) : Flow α → M β
  | .val a => k a
  | .jump j => M.jump j

/-- The meaning of a context, in the words of `Cairo.step`. -/
def Frame.run : Frame → Flow Opd → M Opd
  | .args h done rest => onVal fun o => do
      let v ← force o; let vs ← values (den P cut) rest; h.run P cut (done ++ v :: vs)
  | .tup done rest => onVal fun o => do
      let os ← operands (den P cut) rest; pure (.tup (done ++ o :: os))
  | .fields n done k rest => onVal fun o => do
      let v ← force o; let vs ← fieldValues (den P cut) rest
      pure (.val (.tup (← lift (inOrder n (done ++ (k, v) :: vs)))))
  | .mat arms => onVal fun o => do match ← force o with
      | .enm k v => do pure (.val (← value (inScope v (den P cut (← lift arms[k]?)))))
      | _ => stuck
  | .read => onVal fun o => do pure (.val (← force o))
  | .letB b => onVal fun o => do inScope (← force o) (den P cut b)
  | .scope base => leaveScope base
  | .seqB b => onVal fun _ => den P cut b
  | .assign p => onVal fun o => do writePlace p (← force o); pure (.val .unit)
  | .loop t b => fun
      | .val _ | .jump .cont => den P cut (.loop t b)
      | .jump (.brk v) => pure (.val v)
      | .jump (.ret v) => M.jump (.ret v)
  | .brk => onVal fun o => do M.jump (.brk (← force o))
  | .ret => onVal fun o => do M.jump (.ret (← force o))
  | .leave d caller rs => fun x => do
      let out ← M.seq (onVal force x) returned
      leaveCall d caller rs out

/-- What the machine looks at. -/
inductive Focus where
  /-- An expression. -/
  | eval (e : Expr)
  /-- A function whose frame is in place. Its gas site, if it has one, comes first. -/
  | enter (f : Nat)
  /-- A result or a jump. -/
  | give (x : Flow Opd)
  /-- A panic. No context can catch it. -/
  | stop (data : List Felt)
  /-- A withdrawal of gas failed. No context can catch it. -/
  | out

/-- A configuration. -/
structure Cfg where
  /-- The part that runs. -/
  focus : Focus
  /-- What waits, innermost first. -/
  stack : List Frame
  /-- The frame and the gas account. -/
  st : St

/-- The meaning of the focus. -/
def Focus.mean : Focus → M Opd
  | .eval e => den P cut e
  | .enter f => match P[f]? with
    | some d => do Cairo.enter (visit cut) d.site; den P cut d.body
    | none => stuck
  | .give (.val o) => pure o
  | .give (.jump j) => M.jump j
  | .stop d => panic d
  | .out => fun s => .halt .outOfGas s.visits

/-- A context receives a result. -/
def Frame.after (f : Frame) (r : Res Opd) : Res Opd := M.seq (fun _ => r) (f.run P cut) ⟨[], 0⟩

/-- All contexts receive a result, innermost first. -/
def resume : List Frame → Res Opd → Res Opd
  | [], r => r
  | f :: fs, r => resume fs (f.after P cut r)

/-- **The meaning of a configuration** is a value of the reference semantics. -/
def Cfg.den (c : Cfg) : Res Opd := resume P cut c.stack (c.focus.mean P cut c.st)

variable {P cut}

theorem after_seq (f : Frame) (m : M Opd) (s : St) :
    f.after P cut (m s) = M.seq m (f.run P cut) s := rfl

theorem resume_append {fs gs : List Frame} {r : Res Opd} :
    resume P cut (fs ++ gs) r = resume P cut gs (resume P cut fs r) := by
  induction fs generalizing r with
  | nil => rfl
  | cons f fs ih => exact ih

theorem resume_halt {fs : List Frame} {h : Halt} {n : Nat} :
    resume P cut fs (.halt h n) = .halt h n := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact ih

theorem give_den {x : Flow Opd} {f : Frame} {fs : List Frame} {s : St} :
    (⟨.give x, f :: fs, s⟩ : Cfg).den P cut = resume P cut fs (f.run P cut x s) := by
  cases x <;> rfl

theorem stop_den {d : List Felt} {fs : List Frame} {s : St} :
    (⟨.stop d, fs, s⟩ : Cfg).den P cut = .halt (.panic d) s.visits := resume_halt

theorem out_den {fs : List Frame} {s : St} :
    (⟨.out, fs, s⟩ : Cfg).den P cut = .halt .outOfGas s.visits := resume_halt

/-- The body of a function without a gas site. -/
theorem enter_den {f : Nat} {d : Decl} {fs : List Frame} {s : St} (h : P[f]? = some d)
    (free : d.site = false) :
    (⟨.enter f, fs, s⟩ : Cfg).den P cut = (⟨.eval d.body, fs, s⟩ : Cfg).den P cut := by
  simp only [Cfg.den, Focus.mean, h, free]; rfl

/-- The body of a function on a call cycle, after a withdrawal that does not fail. -/
theorem enter_site {f : Nat} {d : Decl} {fs : List Frame} {s : St} (h : P[f]? = some d)
    (site : d.site = true) (here : cut ≠ some s.visits) :
    (⟨.enter f, fs, s⟩ : Cfg).den P cut =
      (⟨.eval d.body, fs, { s with visits := s.visits + 1 }⟩ : Cfg).den P cut := by
  simp only [Cfg.den, Focus.mean, h, site, Cairo.enter, ite_true, bind, M.seq, visit, here,
    ite_false]

/-- The withdrawal that fails. -/
theorem enter_fail {f : Nat} {d : Decl} {fs : List Frame} {s : St} (h : P[f]? = some d)
    (site : d.site = true) :
    (⟨.enter f, fs, s⟩ : Cfg).den P (some s.visits) = .halt .outOfGas s.visits := by
  simp only [Cfg.den, Focus.mean, h, site, Cairo.enter, ite_true, bind, M.seq, visit,
    resume_halt]

/-! ## Entering an expression -/

/-- The first step of an expression. -/
def push : Expr → Option (Focus × List Frame)
  | .lit v => some (.give (.val (.val v)), [])
  | .place p => some (.give (.val (.place p)), [])
  | .tuple [] => some (.give (.val (.tup [])), [])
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
  | .cont => some (.give (.jump .cont), [])
  | _ => none

theorem seq_assoc {α β γ : Type} (m : M α) (k : Flow α → M β) (l : Flow β → M γ) :
    M.seq (M.seq m k) l = M.seq m fun x => M.seq (k x) l := by
  funext s; simp only [M.seq]; cases m s <;> rfl

theorem seq_ext {α β : Type} {m : M α} {k k' : Flow α → M β} (h : ∀ x, k x = k' x) :
    M.seq m k = M.seq m k' := congrArg _ (funext h)

theorem some_seq {α β : Type} (a : α) (k : Flow α → M β) :
    M.seq (lift (some a)) k = k (.val a) := rfl

theorem pure_seq {α β : Type} (a : α) (k : Flow α → M β) : M.seq (pure a) k = k (.val a) := rfl

/-- Closes an equation between two sequences of the same steps. -/
macro "steps" : tactic => `(tactic| repeat' first
  | rfl
  | (refine seq_ext fun x => ?_; cases x)
  | (simp only [onVal, seq_assoc, some_seq, pure_seq, List.append_assoc, List.singleton_append,
      List.nil_append]))

/-- **Entering an expression is an equation of `den`.** A call must name a function. -/
theorem push_den {e : Expr} {s : St} {g : Focus} {fs' fs : List Frame}
    (h : push e = some (g, fs'))
    (known : ∀ f as rs, e = .call f as rs → ∃ d, P[f]? = some d) :
    (⟨.eval e, fs, s⟩ : Cfg).den P cut = (⟨g, fs' ++ fs, s⟩ : Cfg).den P cut := by
  unfold push at h
  split at h <;> cases h <;>
    simp only [Cfg.den, List.nil_append, List.cons_append, resume, Focus.mean, after_seq] <;>
    refine congrArg _ ?_ <;> rw [den_unfold]
  case h_6 f e es rs =>
    obtain ⟨d, hd⟩ := known _ _ _ rfl
    refine congrFun ?_ s
    simp only [step, values, value, Frame.run, Head.run, hd, bind, some_seq]
    steps
  all_goals
    refine congrFun (g := ?_) ?_ s
    simp only [step, operands, values, fieldValues, value, bind, Frame.run, Head.run]
    steps

/-! ## Contexts that receive a value -/

section Give

variable {s : St} {o : Opd} {v : Val} {fs : List Frame}

theorem bind_ok {α β : Type} {m : M α} {k : α → M β} {a : α} {s t : St} (h : m s = .ok a t) :
    (m >>= k) s = k a t := by simp only [bind, M.seq, h]

section Run

variable {α β : Type} {k : α → M β} {a : α} {t : St}

theorem pure_run : ((pure a : M α) >>= k) t = k a t := rfl
theorem lift_run : (lift (some a) >>= k) t = k a t := rfl
theorem env_run {k : List Val → M β} : (getEnv >>= k) t = k t.env t := rfl
theorem set_run {k : Unit → M β} {e : List Val} :
    (setEnv e >>= k) t = k () { t with env := e } := rfl
theorem require_run {k : Unit → M β} : (require true >>= k) t = k () t := rfl

end Run

theorem force_ok (h : o.force s.env = some v) : force o s = .ok v s := by
  simp only [force, getEnv, bind, M.seq, h]; rfl

/-- Writing a place that exists. -/
theorem writePlace_ok {p : Place} {old new : Val} (found : s.env[p.slot]? = some old)
    (put : old.set p.path v = some new) :
    writePlace p v s = .ok () ⟨s.env.set p.slot new, s.visits⟩ := by
  simp only [writePlace, env_run, found, lift_run, put]; rfl

/-- The next operand. -/
theorem args_next {h : Head} {done : List Val} {e : Expr} {es : List Expr}
    (r : o.force s.env = some v) :
    (⟨.give (.val o), .args h done (e :: es) :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval e, .args h (done ++ [v]) es :: fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  show _ = resume P cut fs (M.seq (den P cut e) (Frame.run P cut _) s)
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  refine congrFun ?_ s
  simp only [values, value, bind]
  steps

/-- The result of an operation, in a state. -/
def result (s : St) : Reply → Res Opd
  | .value x => .ok (.val x) s
  | .panic d => .halt (.panic d) s.visits
  | .stuck => .stuck

/-- The last operand of an operation. -/
theorem args_prim {p : Prim} {done : List Val} (r : o.force s.env = some v) :
    (⟨.give (.val o), .args (.prim p) done [] :: fs, s⟩ : Cfg).den P cut =
      resume P cut fs (result s (p.eval (done ++ [v]))) := by
  rw [give_den]
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  simp only [values, Head.run, pure_run]
  cases p.eval (done ++ [v]) <;> rfl

/-- The gas site does not look at the frame. -/
theorem enter_env {β : Type} (site : Bool) (e : List Val) (k : M β) (t : St) :
    (Cairo.enter (visit cut) site >>= fun _ => setEnv e >>= fun _ => k) t =
      (Cairo.enter (visit cut) site >>= fun _ => k) { t with env := e } := by
  cases site with
  | false => rfl
  | true =>
    simp only [Cairo.enter, ite_true, bind, M.seq, visit]
    by_cases h : cut = some t.visits <;> simp only [h, ite_true, ite_false] <;> rfl

/-- A call with all its values. -/
theorem head_call {f : Nat} {rs : List Place} {vs ws : List Val} {d : Decl}
    (known : P[f]? = some d) (refs : Place.readAll s.env rs = some ws)
    (typed : (Ty.hasAll d.args vs && Ty.hasAll d.refs ws) = true) :
    resume P cut fs (Head.run P cut (.call f rs) vs s) =
      (⟨.enter f, .leave d s.env rs :: fs, ⟨vs ++ ws, s.visits⟩⟩ : Cfg).den P cut := by
  show _ = resume P cut fs (M.seq (Focus.mean P cut (.enter f)) (Frame.run P cut _) _)
  refine congrArg _ ?_
  simp only [Frame.run, Head.run, Focus.mean, known, lift_run, env_run, refs, typed, require_run,
    enter_env]
  cases d.site with
  | false =>
    refine congrFun (f := M.seq (value (den P cut d.body)) returned >>= fun out =>
      leaveCall d s.env rs out) ?_ _
    simp only [value, bind]
    steps
  | true =>
    by_cases h : cut = some s.visits
    · simp only [Cairo.enter, ite_true, bind, M.seq, visit, h]
    · have go : ∀ {β : Type} (k : M β), (Cairo.enter (visit cut) true >>= fun _ => k)
          ⟨vs ++ ws, s.visits⟩ = k ⟨vs ++ ws, s.visits + 1⟩ := fun k => by
        simp only [Cairo.enter, ite_true, bind, M.seq, visit, h, ite_false]
      have seq : ∀ {β : Type} (m : M Opd) (k : Flow Opd → M β),
          M.seq (Cairo.enter (visit cut) true >>= fun _ => m) k ⟨vs ++ ws, s.visits⟩ =
            M.seq m k ⟨vs ++ ws, s.visits + 1⟩ := fun m k => by simp only [M.seq, go]
      rw [go, seq]
      refine congrFun ?_ _
      simp only [value, bind]
      steps

/-- The last operand of a call. -/
theorem args_call {f : Nat} {rs : List Place} {done ws : List Val} {d : Decl}
    (r : o.force s.env = some v) (known : P[f]? = some d)
    (refs : Place.readAll s.env rs = some ws)
    (typed : (Ty.hasAll d.args (done ++ [v]) && Ty.hasAll d.refs ws) = true) :
    (⟨.give (.val o), .args (.call f rs) done [] :: fs, s⟩ : Cfg).den P cut =
      (⟨.enter f, .leave d s.env rs :: fs, ⟨done ++ [v] ++ ws, s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den, ← head_call known refs typed]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  simp only [values, pure_run]

theorem values_lits : ∀ vs : List Val, values (den P cut) (vs.map .lit) = pure vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, values, value, values_lits vs, den_unfold P cut (.lit v), step]
    rfl

/-- A call with literal arguments. The runner starts an entry like this. -/
theorem call_lits {f : Nat} {rs : List Place} {vs ws : List Val} {d : Decl}
    (known : P[f]? = some d) (refs : Place.readAll s.env rs = some ws)
    (typed : (Ty.hasAll d.args vs && Ty.hasAll d.refs ws) = true) :
    (⟨.eval (.call f (vs.map .lit) rs), fs, s⟩ : Cfg).den P cut =
      (⟨.enter f, .leave d s.env rs :: fs, ⟨vs ++ ws, s.visits⟩⟩ : Cfg).den P cut := by
  rw [← head_call known refs typed]
  refine congrArg (resume P cut fs) ?_
  simp only [Focus.mean]
  rw [den_unfold]
  simp only [step, values_lits, Head.run, known, lift_run, pure_run]

/-- An operation without operands. -/
theorem prim_nil {p : Prim} : (⟨.eval (.prim p []), fs, s⟩ : Cfg).den P cut =
    resume P cut fs (result s (p.eval [])) := by
  refine congrArg (resume P cut fs) ?_
  simp only [Focus.mean]
  rw [den_unfold]
  simp only [step, values, pure_run]
  cases p.eval [] <;> rfl

/-- A struct without fields. -/
theorem struct_nil : (⟨.eval (.struct []), fs, s⟩ : Cfg).den P cut =
    (⟨.give (.val (.val (.tup []))), fs, s⟩ : Cfg).den P cut := by
  refine congrArg (resume P cut fs) ?_
  show den P cut (.struct []) s = _
  rw [den_unfold]; rfl

/-- The next member of a tuple. -/
theorem tup_next {done : List Opd} {e : Expr} {es : List Expr} :
    (⟨.give (.val o), .tup done (e :: es) :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval e, .tup (done ++ [o]) es :: fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  show _ = resume P cut fs (M.seq (den P cut e) (Frame.run P cut _) s)
  refine congrArg _ (congrFun ?_ s)
  simp only [Frame.run, onVal, operands, bind]
  steps

/-- The last member of a tuple. -/
theorem tup_last {done : List Opd} :
    (⟨.give (.val o), .tup done [] :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.tup (done ++ [o]))), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; rfl

/-- The next field. -/
theorem fields_next {n k l : Nat} {done : List (Nat × Val)} {e : Expr} {es : List (Nat × Expr)}
    (r : o.force s.env = some v) :
    (⟨.give (.val o), .fields n done k ((l, e) :: es) :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval e, .fields n (done ++ [(k, v)]) l es :: fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  show _ = resume P cut fs (M.seq (den P cut e) (Frame.run P cut _) s)
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  refine congrFun ?_ s
  simp only [fieldValues, value, bind]
  steps

/-- The last field. -/
theorem fields_last {n k : Nat} {done : List (Nat × Val)} {vs : List Val}
    (r : o.force s.env = some v) (all : inOrder n (done ++ [(k, v)]) = some vs) :
    (⟨.give (.val o), .fields n done k [] :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.val (.tup vs))), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  simp only [fieldValues, pure_run, all, lift_run]; rfl

/-- The arm of a variant. -/
theorem mat_arm {arms : List Expr} {k : Nat} {x : Val} {a : Expr}
    (r : o.force s.env = some (.enm k x)) (arm : arms[k]? = some a) :
    (⟨.give (.val o), .mat arms :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval a, .scope s.env.length :: .read :: fs, ⟨s.env ++ [x], s.visits⟩⟩ :
        Cfg).den P cut := by
  rw [give_den]
  show _ = resume P cut fs (M.seq (M.seq (den P cut a) (Frame.run P cut (.scope s.env.length)))
    (Frame.run P cut .read) _)
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  simp only [arm, lift_run]
  have body : inScope x (den P cut a) s = M.seq (den P cut a) (leaveScope s.env.length)
      ⟨s.env ++ [x], s.visits⟩ := rfl
  simp only [value, bind, M.seq, body]
  cases den P cut a ⟨s.env ++ [x], s.visits⟩ with
  | ok a t => simp only; cases leaveScope s.env.length (.val a) t <;> rfl
  | jump j t => simp only; cases leaveScope s.env.length (.jump j) t <;> rfl
  | _ => rfl

/-- The value is read. -/
theorem read_val (r : o.force s.env = some v) :
    (⟨.give (.val o), .read :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.val v)), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]; rfl

/-- The body of a `let`. -/
theorem let_body {b : Expr} (r : o.force s.env = some v) :
    (⟨.give (.val o), .letB b :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval b, .scope s.env.length :: fs, ⟨s.env ++ [v], s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]; rfl

/-- The end of a scope. -/
theorem scope_val {n : Nat} {p : Opd} (r : o.close s.env n = some p) :
    (⟨.give (.val o), .scope n :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val p), fs, ⟨s.env.take n, s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, leaveScope, getEnv, setEnv, bind, M.seq, r]; rfl

/-- The second statement. -/
theorem seq_next {b : Expr} :
    (⟨.give (.val o), .seqB b :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval b, fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; rfl

/-- An assignment. -/
theorem assign_val {p : Place} {old new : Val} (r : o.force s.env = some v)
    (found : s.env[p.slot]? = some old) (put : old.set p.path v = some new) :
    (⟨.give (.val o), .assign p :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.val .unit)), fs, ⟨s.env.set p.slot new, s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]
  rw [bind_ok (writePlace_ok found put)]; rfl

/-- `break`. -/
theorem brk_val (r : o.force s.env = some v) :
    (⟨.give (.val o), .brk :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.jump (.brk v)), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]; rfl

/-- `return`. -/
theorem ret_val (r : o.force s.env = some v) :
    (⟨.give (.val o), .ret :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.jump (.ret v)), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  simp only [Frame.run, onVal]
  rw [bind_ok (force_ok r)]; rfl

/-- The end of a function body, by its value or by `return`. -/
theorem leave_val {d : Decl} {caller env : List Val} {rs : List Place} {x : Flow Opd}
    (r : (∃ o, x = .val o ∧ o.force s.env = some v) ∨ x = .jump (.ret v))
    (typed : (d.out.has v && Ty.hasAll d.refs (s.env.drop d.args.length)) = true)
    (put : writeAll (rs.zip (s.env.drop d.args.length)) ⟨caller, s.visits⟩ =
      .ok () ⟨env, s.visits⟩) :
    (⟨.give x, .leave d caller rs :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.val v)), fs, ⟨env, s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den]
  refine congrArg _ ?_
  have out : M.seq (onVal force x) returned s = .ok v s := by
    rcases r with ⟨o, rfl, r⟩ | rfl
    · simp only [onVal, M.seq, force_ok r]; rfl
    · rfl
  simp only [Frame.run]
  rw [bind_ok out]
  simp only [leaveCall]
  simp only [env_run, typed, require_run, set_run]
  rw [bind_ok put]
  rfl

/-- Contexts that a jump passes. -/
def Frame.passes : Frame → Bool
  | .args .. | .tup .. | .fields .. | .mat _ | .read | .letB _ | .seqB _ | .assign _ | .brk
  | .ret => true
  | _ => false

theorem jump_pass {j : Jump} {f : Frame} (h : f.passes = true) :
    (⟨.give (.jump j), f :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.jump j), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; cases f <;> first | rfl | cases h

theorem jump_scope {j : Jump} {n : Nat} :
    (⟨.give (.jump j), .scope n :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.jump j), fs, ⟨s.env.take n, s.visits⟩⟩ : Cfg).den P cut := by
  rw [give_den]; rfl

end Give

/-! ## Loops -/

/-- Entering a loop round, at a gas site that does not fail. -/
theorem loop_den {t : Ty} {b : Expr} {fs : List Frame} {s : St} (here : cut ≠ some s.visits) :
    (⟨.eval (.loop t b), fs, s⟩ : Cfg).den P cut =
      (⟨.eval b, .loop t b :: fs, { s with visits := s.visits + 1 }⟩ : Cfg).den P cut := by
  simp only [Cfg.den, resume, Focus.mean, after_seq]
  refine congrArg _ ?_
  rw [den_unfold]
  simp only [step, bind, M.seq, visit, here, ite_false]
  cases den P cut b _ with
  | ok => rfl
  | jump j => cases j <;> rfl
  | _ => rfl

/-- The next round, and the end of a loop by `break`. -/
theorem loop_next {t : Ty} {b : Expr} {fs : List Frame} {s : St} {x : Flow Opd}
    (go : (∃ o, x = .val o) ∨ x = .jump .cont) :
    (⟨.give x, .loop t b :: fs, s⟩ : Cfg).den P cut =
      (⟨.eval (.loop t b), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; rcases go with ⟨o, rfl⟩ | rfl <;> rfl

theorem loop_break {t : Ty} {b : Expr} {fs : List Frame} {s : St} {v : Val} :
    (⟨.give (.jump (.brk v)), .loop t b :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.val (.val v)), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; rfl

theorem loop_return {t : Ty} {b : Expr} {fs : List Frame} {s : St} {v : Val} :
    (⟨.give (.jump (.ret v)), .loop t b :: fs, s⟩ : Cfg).den P cut =
      (⟨.give (.jump (.ret v)), fs, s⟩ : Cfg).den P cut := by
  rw [give_den]; rfl

/-- The withdrawal that fails. -/
theorem loop_fail {t : Ty} {b : Expr} {fs : List Frame} {s : St} :
    (⟨.eval (.loop t b), fs, s⟩ : Cfg).den P (some s.visits) = .halt .outOfGas s.visits := by
  have : den P (some s.visits) (.loop t b) s = .halt .outOfGas s.visits := by
    rw [den_unfold]; simp [step, bind, M.seq, visit]
  simp only [Cfg.den, Focus.mean, this, resume_halt]

/-! ## Controls -/

/-- Operands are read at once: `x - { x = 7; x }` from `x = 1` is `1 - 7`. The machine keeps the
value read before the assignment. -/
example (n : Nat) : (⟨.give (.val (.place ⟨0, []⟩)), [.args (.prim (.feltAr .sub)) []
      [.seq .unit (.assign ⟨0, []⟩ (.lit (.felt 7))) (.place ⟨0, []⟩)]], ⟨[.felt 1], n⟩⟩ : Cfg).den
        P cut =
    (⟨.eval (.seq .unit (.assign ⟨0, []⟩ (.lit (.felt 7))) (.place ⟨0, []⟩)),
      [.args (.prim (.feltAr .sub)) [.felt 1] []], ⟨[.felt 1], n⟩⟩ : Cfg).den P cut :=
  args_next rfl

/-- A tuple member is not read, so in `(x, { x = 7; x })` the first member is the place. -/
example (n : Nat) (e : Expr) : (⟨.give (.val (.place ⟨0, []⟩)), [.tup [] [e]], ⟨[.felt 1], n⟩⟩ :
      Cfg).den P cut = (⟨.eval e, [.tup [.place ⟨0, []⟩] []], ⟨[.felt 1], n⟩⟩ : Cfg).den P cut :=
  tup_next

end

end HairyCairoSpec.SourceSierra
