import HairyCairoSpec.Refine.ChargedLocal

/-! # Mutual recursion with checked entry reserves

A charged function starts with a 64-bit live counter plus its prepaid
reserve. Each charged call must strictly decrease their sum. Nested calls
can return some of their reservation as live gas, so subsequent calls must
pay for that refund in their own proof of descent.
-/

namespace HairyCairoSpec.Refine.Charged.Network

open Sierra TypedFlow Math.Charged

/-- The implementation receives no external recursion limit. -/
abbrev Dispatch := Signature → List Value → Answer

/-- The rank comes from the actual arguments and the declared reservation. -/
def rank (s : Signature) (args : List Value) : Nat := counter args + s.room

/-- Full outcome and all-context relation at the current environment. -/
def Correct (P : Nat → Option PStmt) (s : Signature) (start i : Nat)
    (V : Env Value) (o : Answer) : Prop :=
  Allowed s start o ∧ Exact P i V o.render

variable {P : Nat → Option PStmt} {s child : Signature} {book xs : List Signature}
  {i t start n g : Nat} {V W : Env Value} {T : Env Ty} {d : Int} {call : Dispatch}

theorem Correct.before {o : Answer} (ok : Correct P s start t W o)
    (prev : ∀ out, Exact P t W out → Exact P i V out) : Correct P s start i V o :=
  ⟨ok.1,prev _ ok.2⟩

/-- Induction hypothesis over every declaration in the same checked book. -/
def Verified (P : Nat → Option PStmt) (book : List Signature) (n : Nat) (call : Dispatch) :=
  ∀ {s}, s ∈ book → ∀ {vs}, Legal s vs → rank s vs < n →
    Correct P s (counter vs) s.entry (Env.ofList s.ps vs) (call s vs)

/-- A checked function suffix, parametric in the interpretation of all
strictly smaller calls. No non-decreasing calls are assumed correct. -/
structure Flow (P : Nat → Option PStmt) (book : List Signature)
    (s : Signature) (i : Nat) (T : Env Ty) (g : Nat) (d : Int) where
  /-- Exact continuation on the current live arguments. -/
  run : Dispatch → Env Value → Answer
  /-- Uninitialized contents cannot influence the answer. -/
  blind : ∀ call {V W}, Agree T V W → run call V = run call W
  /-- The cumulative offset and prepaid amount bound every transfer. -/
  valid : ∀ {n call}, Verified P book n call → ∀ {start V},
    State s start T g d V → start + s.room ≤ n → Correct P s start i V (run call V)

/-- A declaration-indexed fold over one complete set of functions.
The calls may refer to entries anywhere in the same set. -/
structure Bodies (P : Nat → Option PStmt) (book xs : List Signature) where
  /-- Unfold each of the selected bodies exactly once. -/
  step : Dispatch → Dispatch
  /-- One unfolding increases the verified rank by one. -/
  valid : ∀ {n call}, Verified P book n call → Verified P xs (n+1) (step call)

private def noResult : Answer := ⟨0,0,.payload⟩

/-- No function is callable in the empty suffix. -/
def Bodies.nil : Bodies P book [] where
  step _ _ _ := noResult
  valid := by intro _ _ _ _ member; cases member

/-- Insert one body with its exact initial environment and gas binding. -/
def Bodies.cons (flow : Flow P book s s.entry (Env.ofList s.ps s.ins) g 0)
    (owner : ∀ vs, Legal s vs → ∃ x, (Env.ofList s.ps vs).find? g = some [x] ∧ x.val = counter vs)
    (rest : Bodies P book xs) : Bodies P book (s::xs) where
  step call f vs :=
    if f = s then flow.run call (Env.ofList s.ps vs) else rest.step call f vs
  valid := by
    intro n call previous f present vs legal small
    by_cases h : f = s
    · subst f
      simp only [ite_true]
      obtain ⟨x,read,eq⟩ := owner vs legal
      exact flow.valid previous
        ⟨legal.1.env _,legal.2,⟨x,read,by unfold Within; omega⟩⟩ (Nat.le_of_lt_succ small)
    · simp only [h,ite_false]
      exact rest.valid previous ((List.mem_cons.mp present).resolve_left h) legal small

private def invoke (bodies : Bodies P book book) : Nat → Dispatch
  | 0, _, _ => noResult
  | n+1, f, vs => bodies.step (invoke bodies n) f vs

private theorem invoke_verified (bodies : Bodies P book book) (n : Nat) :
    Verified P book n (invoke bodies n) := by
  induction n with
  | zero => intro _ _ _ _ small; omega
  | succ n ih =>
    intro f member vs legal small
    rw [invoke]
    exact bodies.valid ih member legal small

/-- Derive the all-input strict theorem without an externally chosen
unrolling bound. The fallback at rank zero is unreachable. -/
def Bodies.program (bodies : Bodies P book book) (member : s ∈ book) : Program P s where
  run vs := invoke bodies (rank s vs + 1) s vs
  valid := fun {_} legal => invoke_verified bodies _ member legal (Nat.lt_succ_self _)

/-- A nested call receives the exact live token and must have a smaller
rank. When it returns, its reserve bounds any cumulative credit. -/
theorem reduce {vs : List Value} (state : State s start T g d V)
    (funded : start + s.room ≤ n) (ok : Typed child.ins vs) (live : Within start d (counter vs))
    (strict : d + child.room < s.room) (member : child ∈ book) (previous : Verified P book n call) :
    Correct P child (counter vs) child.entry (Env.ofList child.ps vs) (call child vs) ∧
      Within start (d + child.room) (call child vs).gas.val := by
  have room := state.funded
  unfold Within at live
  have legal : Legal child vs := ⟨ok,by unfold Admits at *; omega⟩
  have proof := previous member legal (by unfold rank; omega)
  have bound := proof.1.2.2
  exact ⟨proof,by unfold Within; omega⟩

end HairyCairoSpec.Refine.Charged.Network
