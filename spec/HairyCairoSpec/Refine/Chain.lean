import HairyCairoSpec.Refine.Deferred
import HairyCairoSpec.Sierra.Libfuncs.Sqrt

/-! # Discharging a sequence of linear guarantees

All obligations must be consumed on the actual Sierra path. A valid
sequence can discard an unused division output before its checks.
Each consumer's typing precondition follows from facts established by
the producer alone. Neither a malformed hint nor a subsequent ill-typed
instruction can excuse a missing verification.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Sierra

/-- A token carries either two factors and a candidate product or a
candidate unsigned 32-bit value. -/
inductive TokenKind where
  /-- Checked by u128_mul_guarantee_verify. -/
  | product
  /-- Checked by bounded_int_guarantee_verify with bound 2^32. -/
  | word
  deriving DecidableEq, Repr

namespace TokenKind

/-- The consumer's semantics. -/
def verifier : TokenKind → LibfuncSem
  | .product => verifyMul
  | .word => verifyU32

/-- Only the arguments of the arithmetic operation need prior bounds. -/
def Ready : TokenKind → Value → Prop
  | .product, t => ∃ a b hi lo, t = [a, b, hi, lo] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128
  | .word, t => ∃ x, t = [x]

/-- These conclusions follow from the actual consumer equations. -/
def Valid : TokenKind → Value → Prop
  | .product, t => ∃ a b hi lo, t = [a, b, hi, lo] ∧ MulOK a b hi lo
  | .word, t => ∃ x, t = [x] ∧ x.val < 2 ^ 32

theorem pre {k : TokenKind} {t : Value} (h : k.Ready t) (r : Value) :
    k.verifier.pre [r, t] := by
  cases k with
  | product =>
    obtain ⟨a, b, hi, lo, rfl, ha, hb⟩ := h
    exact ⟨r, a, b, hi, lo, rfl, ha, hb⟩
  | word =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨r, x, rfl⟩

theorem post {k : TokenKind} {r t : Value} {b : Nat} {ws : List Value}
    (h : k.verifier.rel b [r, t] ws) : k.Valid t ∧ ∃ w, ws = [w] := by
  cases k with
  | product =>
    obtain ⟨_, p, x, y, hi, lo, eq, rfl, ok⟩ := h
    cases eq
    exact ⟨⟨x, y, hi, lo, rfl, ok⟩, _, rfl⟩
  | word =>
    obtain ⟨_, p, x, eq, rfl, ok⟩ := h
    cases eq
    exact ⟨⟨x, rfl, ok⟩, _, rfl⟩

end TokenKind

/-- The producer's local proof establishes a token shape and reduces its
strong result to validity of exactly these tokens. -/
structure Deferred where
  /-- Which verifier to use. -/
  kind : TokenKind
  /-- Ordinary results preceding the tokens. -/
  offset : Nat
  /-- How many verifiers are required. -/
  count : Nat
  /-- Whether reverse order is also allowed for the checks. -/
  back : Bool
  /-- Whether an unused ordinary result may be dropped before the checks. -/
  discard : Bool
  /-- Local output relation. -/
  weak : LibfuncSem
  /-- Final output relation. -/
  strong : LibfuncSem
  /-- Both meanings have identical typing preconditions. -/
  pre : weak.pre = strong.pre
  /-- Every local result can be strengthened after all checks succeed. -/
  prove : ∀ b ins outs, weak.pre ins → weak.rel b ins outs →
    b = 0 ∧ outs.length = offset + count ∧ (∀ t ∈ outs.drop offset, kind.Ready t) ∧
      ((∀ t ∈ outs.drop offset, kind.Valid t) → strong.rel b ins outs)

/-- A multiplication producer, checked immediately or after discarding one limb. -/
def productDeferred : Deferred where
  kind := .product
  offset := 2
  count := 1
  back := false
  discard := true
  weak := mulWitness
  strong := guaranteedMul
  pre := rfl
  prove := by
    rintro b ins outs typed ⟨rfl, a, y, hi, lo, rfl, rfl⟩
    obtain ⟨_, _, eq, ha, hy⟩ := typed
    cases eq
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro t ht
      simp only [List.drop_succ_cons, List.drop_zero, List.mem_singleton] at ht
      exact ⟨a, y, hi, lo, ht, ha, hy⟩
    · intro checked
      obtain ⟨_, _, _, _, eq, ok⟩ := checked [a, y, hi, lo] (by simp)
      cases eq
      exact ⟨rfl, a, y, hi, lo, rfl, rfl, ok⟩

variable {P Q : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

/-- Invert an invocation with exactly one fallthrough, preserving the
actual output environment for later verifiers. -/
theorem Continues.next {sem : ExecSem} {args xs : List Nat}
    (tail : Continues P H i V) (stmt : P i = some (.invoke sem args [(i+1, xs)]))
    (typed : ∀ vs, V.get args = some vs → (sem H).pre vs) :
    ∃ b vs ws, V.get args = some vs ∧ (sem H).rel b vs ws ∧
      Continues P H (i+1) ((V.drop args).setAll xs ws) := by
  have only : ∀ (b : Nat) t ys, [(i+1, xs)][b]? = some (t, ys) → t = i+1 ∧ ys = xs := by
    intro b t ys h
    cases b <;> simp at h
    exact ⟨h.1.symm, h.2.symm⟩
  rcases tail with ⟨vs, run⟩ | bad
  · cases run with
    | ret x _ | call x _ _ _ _ => rw [stmt] at x; cases x
    | invoke x vals _ rel target _ rest =>
      rw [stmt] at x
      cases x
      obtain ⟨rfl, rfl⟩ := only _ _ _ target
      exact ⟨_, _, _, vals, rel, .inl ⟨_, rest⟩⟩
  · cases bad with
    | here x vals ne =>
      rw [stmt] at x
      cases x
      exact False.elim (ne (typed _ vals))
    | invoke x vals _ rel target _ rest =>
      rw [stmt] at x
      cases x
      obtain ⟨rfl, rfl⟩ := only _ _ _ target
      exact ⟨_, _, _, vals, rel, .inr rest⟩
    | callIn x _ _ | callRet x _ _ _ _ => rw [stmt] at x; cases x

/-- An ill-typed continuation can only pass a total single-exit instruction
by reaching the successor. This is needed for calls into verifier helpers. -/
theorem IllTyped.nextOf {sem : ExecSem} {args xs : List Nat}
    (bad : IllTyped P H i V) (stmt : P i = some (.invoke sem args [(i+1, xs)]))
    (typed : ∀ vs, V.get args = some vs → (sem H).pre vs) :
    ∃ W, IllTyped P H (i+1) W := by
  cases bad with
  | here x vals ne =>
    rw [stmt] at x
    cases x
    exact False.elim (ne (typed _ vals))
  | @invoke _ _ _ _ _ b _ _ _ _ x _ _ _ target _ rest =>
    rw [stmt] at x
    cases x
    cases b <;> simp at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨_, rest⟩
  | callIn x _ _ | callRet x _ _ _ _ => rw [stmt] at x; cases x

/-- An exact call whose callee cannot be ill-typed has to return, even on
a path that becomes ill-typed later in the caller. -/
theorem Continues.call {entry : Nat} {ps args xs : List Nat}
    (tail : Continues P H i V) (stmt : P i = some (.call entry ps args xs))
    (safe : ∀ vs, V.get args = some vs → ¬ IllTyped P H entry (Env.ofList ps vs)) :
    ∃ vs rets, V.get args = some vs ∧ Returns P H entry (Env.ofList ps vs) rets ∧
      rets.length = xs.length ∧ Continues P H (i+1) ((V.drop args).setAll xs rets) := by
  rcases tail with ⟨_, run⟩ | bad
  · cases run with
    | ret x _ | invoke x _ _ _ _ _ _ => rw [stmt] at x; cases x
    | call x vals callee len rest =>
      rw [stmt] at x
      cases x
      exact ⟨_, _, vals, callee, len, .inl ⟨_, rest⟩⟩
  · cases bad with
    | here x _ _ | invoke x _ _ _ _ _ _ => rw [stmt] at x; cases x
    | callIn x vals callee =>
      rw [stmt] at x
      cases x
      exact False.elim (safe _ vals callee)
    | callRet x vals callee len rest =>
      rw [stmt] at x
      cases x
      exact ⟨_, _, vals, callee, len, .inr rest⟩

namespace Chain

theorem identity_typed {x : Nat} (vs : List Value) (get : V.get [x] = some vs) :
    identity.pre vs := by
  simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at get
  obtain ⟨v, _, _, rfl, rfl⟩ := get
  exact ⟨v, rfl⟩

theorem restored {x : Nat} {v : Value} (h : V.get [x] = some [v]) (xs : List Nat) :
    ((V.drop [x]).set x v).get xs = V.get xs := by
  have actual : V.find? x = some v := by
    simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, read, _, rfl, eq⟩ := h
    cases eq
    exact read
  have same : ((V.drop [x]).set x v).find? = V.find? := by
    funext z
    by_cases h : z = x
    · subst z; simp [Env.find?_set, actual]
    · simp [Env.find?_set, Env.find?_drop, h]
  exact congrArg (fun f => xs.mapM f) same

/-- The complete callee, including the checked store and return. -/
def VerifyBody (P : Nat → Option PStmt) (k : TokenKind) (entry p q : Nat) : Prop :=
  p ≠ q ∧ ∃ a b,
    P entry = some (.invoke (fun _ => k.verifier) [p, q] [(entry+1, [a])]) ∧
    P (entry+1) = some (.invoke (fun _ => identity) [a] [(entry+2, [b])]) ∧
    P (entry+2) = some (.ret [b])

/-- The token's factor bounds discharge the callee's only nontrivial typing
obligation. Its successful return therefore certifies the actual product. -/
theorem VerifyBody.sound {entry p q : Nat} {k : TokenKind} {y : Value}
    (body : VerifyBody P k entry p q) (ready : k.Ready y) (H : RunContext) (arg : Value) :
    let V := Env.ofList [p,q] [arg,y]
    (¬ IllTyped P H entry V) ∧ (∀ ret, Returns P H entry V ret → k.Valid y) := by
  obtain ⟨distinct, a, b, verify, store, done⟩ := body
  let W := Env.ofList [p, q] [arg, y]
  have get : W.get [p,q] = some [arg,y] := by
    simp [W, Env.ofList, Env.setAll, Env.get, Env.find?_set, distinct]
  have typed : ∀ vs, W.get [p,q] = some vs → k.verifier.pre vs := by
    intro vs read
    cases Option.some.inj (get.symm.trans read)
    exact TokenKind.pre ready _
  constructor
  · intro bad
    obtain ⟨_, bad⟩ := bad.nextOf verify typed
    obtain ⟨_, bad⟩ := bad.nextOf store identity_typed
    cases bad with
    | here x _ _ | invoke x _ _ _ _ _ _ | callIn x _ _ | callRet x _ _ _ _ =>
      rw [done] at x; cases x
  · intro ret run
    have tail : Continues P H entry W := .inl ⟨_, run⟩
    obtain ⟨_, _, _, read, rel, _⟩ := tail.next verify typed
    cases Option.some.inj (get.symm.trans read)
    exact (TokenKind.post (k := k) rel).1

/-- A verifier may be inlined or invoked through a completely checked helper. -/
def Consumer (P : Nat → Option PStmt) (k : TokenKind) (i r t w : Nat) : Prop :=
  P i = some (.invoke (fun _ => k.verifier) [r, t] [(i+1, [w])]) ∨
  ∃ entry p q, P i = some (.call entry [p,q] [r,t] [w]) ∧ VerifyBody P k entry p q

theorem Consumer.sound {k : TokenKind} {r t w : Nat} {y : Value}
    (stmt : Consumer P k i r t w) (tail : Continues P H i V)
    (hy : V.find? t = some y) (ready : k.Ready y) :
    k.Valid y ∧ ∃ v, Continues P H (i+1) ((V.drop [r,t]).set w v) := by
  have shape : ∀ vs, V.get [r, t] = some vs → ∃ arg, vs = [arg, y] := by
    intro vs get
    simp only [Env.get, List.mapM_cons, List.mapM_nil, hy, Option.bind_some,
      Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at get
    obtain ⟨arg, _, _, ⟨_, rfl, rfl⟩, rfl⟩ := get
    exact ⟨arg, rfl⟩
  rcases stmt with direct | ⟨entry, p, q, call, body⟩
  · obtain ⟨_, _, _, read, rel, after⟩ := tail.next direct (by
      intro vs get
      obtain ⟨_, rfl⟩ := shape vs get
      exact TokenKind.pre ready _)
    obtain ⟨_, rfl⟩ := shape _ read
    obtain ⟨ok, v, rfl⟩ := TokenKind.post (k := k) rel
    exact ⟨ok, v, after⟩
  · obtain ⟨_, rets, read, run, len, after⟩ := tail.call call (by
      intro vs get
      obtain ⟨arg, rfl⟩ := shape vs get
      exact (body.sound ready H arg).1)
    obtain ⟨arg, rfl⟩ := shape _ read
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨(body.sound ready H arg).2 _ run, v, after⟩


theorem untouched {t : Nat} {xs : List Nat} {ys : List Value} (h : t ∉ xs) :
    (V.setAll xs ys).find? t = V.find? t := by
  induction xs generalizing V ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    cases ys with
    | nil => rfl
    | cons y ys => rw [Env.setAll, ih h.2, Env.find?_set, ite_eq_right h.1]

theorem getAfter {t : Nat} {xs : List Nat} (v : Value) (h : t ∉ xs) :
    (V.set t v).get xs = V.get xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    have tail := ih h.2
    simp only [Env.get] at tail
    simp only [Env.get, List.mapM_cons, Env.find?_set, ite_eq_right (Ne.symm h.1), tail]

theorem getDropped {xs args : List Nat}
    (fresh : ∀ x ∈ args, x ∉ xs) : (V.drop args).get xs = V.get xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have absent : x ∉ args := fun h => fresh x h (by simp)
    have tail := ih (fun t ht h => fresh t ht (List.mem_cons_of_mem _ h))
    simp only [Env.get] at tail
    simp [Env.get, List.mapM_cons, Env.find?_drop, tail,
      absent]

theorem getWritten {xs : List Nat} {ys : List Value} (n : Nat)
    (len : ys.length = xs.length) (fresh : (xs.drop n).Nodup) :
    (V.setAll xs ys).get (xs.drop n) = some (ys.drop n) := by
  induction xs generalizing V n ys with
  | nil => cases ys <;> simp_all [Env.get]
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      cases n with
      | zero =>
        simp only [List.drop_zero, List.nodup_cons] at fresh
        have sub := ih (V := V.set x y) 0 len fresh.2
        simp only [Env.get, List.drop_zero] at sub
        simp only [List.drop_zero, Env.setAll, Env.get, List.mapM_cons, untouched fresh.1,
          Env.find?_set, ↓reduceIte, sub, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | succ n => exact ih n len fresh

theorem getReverse {xs : List Nat} {ys : List Value} (get : V.get xs = some ys) :
    V.get xs.reverse = some ys.reverse := by
  induction xs generalizing ys with
  | nil => cases get; rfl
  | cons x xs ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at get
    obtain ⟨y, hy, ys, hys, rfl⟩ := get
    have sub := ih hys
    simp only [Env.get] at sub
    simp [Env.get, List.reverse_cons, List.mapM_append, List.mapM_cons, hy, sub]

/-- A linear sequence of verifiers. No consumer may overwrite a token
needed later. The input range-check variable is immaterial. -/
inductive Checks (P : Nat → Option PStmt) (k : TokenKind) : Nat → List Nat → Prop
  /-- No pending checks. -/
  | done (i : Nat) : Checks P k i []
  /-- A stack store rebinds the same name to the exact same value. -/
  | save {i x : Nat} {xs : List Nat} :
    P i = some (.invoke (fun _ => identity) [x] [(i+1,[x])]) →
    Checks P k (i+1) xs → Checks P k i xs
  /-- The next verifier consumes one token and preserves all remaining tokens. -/
  | step {i r t w : Nat} {rest : List Nat} :
    Consumer P k i r t w →
    (∀ x ∈ [w, r, t], x ∉ rest) → Checks P k (i+1) rest → Checks P k i (t :: rest)

variable {k : TokenKind} {xs : List Nat} {ys : List Value}

theorem Checks.valid (plan : Checks P k i xs) (tail : Continues P H i V)
    (get : V.get xs = some ys) (ready : ∀ t ∈ ys, k.Ready t) :
    ∀ t ∈ ys, k.Valid t := by
  induction plan generalizing V ys with
  | done i => cases get; simp
  | @save i x xs stmt _ ih =>
    obtain ⟨_, _, _, input, ⟨_, v, rfl, rfl⟩, after⟩ := tail.next stmt identity_typed
    exact ih after ((restored input xs).trans get) ready
  | @step i r t w rest stmt fresh _ ih =>
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at get
    obtain ⟨y, hy, ys, hys, rfl⟩ := get
    simp only [List.forall_mem_cons] at ready ⊢
    obtain ⟨ok, v, after⟩ := stmt.sound tail hy ready.1
    have kept := getDropped (V := V) (xs := rest) (args := [r, t])
      (fun x hx => fresh x (List.mem_cons_of_mem _ hx))
    have saved := getAfter (V := V.drop [r, t]) v (fresh w (by simp))
    exact ⟨ok, ih after (saved.trans (kept.trans hys)) ready.2⟩

/-- A division can immediately discard its unused quotient or remainder. -/
def Plan (P : Nat → Option PStmt) (k : TokenKind) (i : Nat) (xs : List Nat) : Prop :=
  Checks P k i xs ∨ (∃ x, x ∉ xs ∧ P i = some (.invoke (fun _ => dropValue) [x] [(i+1, [])]) ∧
    Checks P k (i+1) xs)

theorem Plan.valid (plan : Plan P k i xs) (tail : Continues P H i V)
    (get : V.get xs = some ys) (ready : ∀ t ∈ ys, k.Ready t) :
    ∀ t ∈ ys, k.Valid t := by
  rcases plan with direct | ⟨x, fresh, drop, rest⟩
  · exact direct.valid tail get ready
  · obtain ⟨_, _, _, _, ⟨_, _, rfl⟩, after⟩ := tail.next drop (by
      intro vs get
      simp only [Env.get, List.mapM_cons, List.mapM_nil, Option.pure_def,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at get
      obtain ⟨v, _, _, rfl, rfl⟩ := get
      exact ⟨v, rfl⟩)
    have kept := getDropped (V := V) (xs := xs) (args := [x]) (by simpa)
    exact rest.valid after (kept.trans get) ready

/-- The checker derives this plan only from the source instructions. -/
theorem strengthen {d : Deferred} {args : List Nat}
    (producer : P i = some (.invoke (fun _ => d.weak) args [(i+1, xs)]))
    (fresh : (xs.drop d.offset).Nodup)
    (plan : Plan P d.kind (i+1) (xs.drop d.offset) ∨
      (d.back = true ∧ Plan P d.kind (i+1) (xs.drop d.offset).reverse))
    (strict : Q i = some (.invoke (fun _ => d.strong) args [(i+1, xs)])) :
    StrengthensAt P Q i := by
  refine Or.inr ⟨_, _, _, _, producer, strict, fun _ => d.pre, ?_⟩
  intro H b ins outs t ids V typed rel target len tail
  obtain ⟨rfl, _, ready, proof⟩ := d.prove _ _ _ typed rel
  cases target
  have get := getWritten (V := V) d.offset len fresh
  apply proof
  rcases plan with forward | ⟨_, backward⟩
  · exact forward.valid tail get ready
  · simpa only [List.mem_reverse] using backward.valid tail (getReverse get)
      (by simpa only [List.mem_reverse] using ready)

end Chain

end HairyCairoSpec.Refine
