import HairyCairoChecker.SierraCasm.AutomaticOutcome
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Checked allocation and execution for nondeterministic returns

The address used to render a Sierra outcome must be the address actually
returned on the machine stack. Bind the contents of the one-cell allocation
to the same memory, without pretending that Sierra constrains the word.
-/

namespace HairyCairoChecker.V1.AutomaticOutcome

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- The optional word is absent exactly on the success branch. -/
def payload (image : Array Felt) (t : Registers) (ptr : Felt) (o : Outcome) (word : Option Felt) : Prop :=
  match o with
  | .success _ => word = none
  | .emptySpan .. => word = none ∧ t.ap ≤ ptr.val ∧ ptr.val ≤ image.size
  | _ => t.ap ≤ ptr.val ∧ ptr.val + 1 < PRIME ∧ ptr.val < image.size ∧ image[ptr.val]? = word

instance (image : Array Felt) (t : Registers) (ptr : Felt) (o : Outcome) (word : Option Felt) :
    Decidable (payload image t ptr o word) := by
  cases o <;> unfold payload <;> infer_instance

/-- An actual allocated result with exact CPU and typed Sierra evidence. -/
structure Realized (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (image : Array Felt) (steps : Nat) (args : List Sierra.Value) (r : Report)
    (ptr : Felt) (word : Option Felt) (o : Outcome) (e : Nat) (t : Registers) : Prop where
  /-- All declarations, entries and backend obligations. -/
  accepted : check p c cert md = .ok r
  /-- Evaluation on the actual input. -/
  evaluated : evaluate p md f args = .ok o
  /-- Constructed execution through RET. -/
  machine : Automatic.Machine p c cert md f args image steps r e t
  /-- Exact selected family member on the returning frame. -/
  result : (stackRef (o.render ptr).flatten.length).eval (Automatic.memoryAt image) t =
    some (o.render ptr).flatten
  /-- Allocated error word when applicable. -/
  data : payload image t ptr o word

/-- Check the actual raw return, including the chosen pointers, against a typed outcome. -/
def realize (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (image : Array Felt) (steps : Nat) (args : List Sierra.Value) {r : Report}
    (accepted : check p c cert md = .ok r) (ptr : Felt) (word : Option Felt) :
    Except String {o // ∃ e t, Realized p c cert md f image steps args r ptr word o e t} := do
  let ⟨o,ho⟩ ← Automatic.attach (evaluate p md f args)
  let ⟨(e,t),w⟩ ← Automatic.machineRun p c cert md f image steps args r
  if h : (stackRef (o.render ptr).flatten.length).eval (Automatic.memoryAt image) t =
      some (o.render ptr).flatten ∧ payload image t ptr o word then
    return ⟨o, e, t, accepted, ho, w, h.1, h.2⟩
  else throw "OBL-OUTCOME-RUN: allocation or return mismatch"

/-- The checked result has an execution and inhabits the declared postcondition.
Every raw Sierra return lies in the same family. Every legal rendering is
possible at the Sierra level. The actual machine realizes this particular one. -/
theorem Realized.total {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {image : Array Felt} {steps : Nat} {args : List Sierra.Value} {r : Report}
    {ptr : Felt} {word : Option Felt} {o : Outcome} {e : Nat} {t : Registers}
    (h : Realized p c cert md f image steps args r ptr word o e t) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    Automatic.Admissible p f args ∧ (∃ goal, post p f = some goal ∧ goal.Admit o) ∧
    Casm.Run (Automatic.memoryAt image) (steps+1) (Automatic.start c e args) (Automatic.exit t) ∧
    payload image t ptr o word ∧
    (stackRef (o.render ptr).flatten.length).eval (Automatic.memoryAt image) t =
      some (o.render ptr).flatten ∧
    ∀ H, ¬ IllTyped P H f.entry V ∧ Returns P H f.entry V (o.render ptr) ∧
      ∀ ys, Returns P H f.entry V ys ↔ ∃ q, ys = o.render q := by
  obtain ⟨ha,good,_⟩ := evaluate_sound h.evaluated ⟨Automatic.memoryAt image,1⟩
  refine ⟨ha,good,Automatic.finish h.machine.path h.machine.last,h.data,h.result,fun H => ?_⟩
  have all := (evaluate_sound h.evaluated H).2.2
  exact ⟨all.safe, (all.exact _).mpr ⟨ptr,rfl⟩, all.exact⟩


private theorem sameCells {pad : Option Nat} {x y m n : Felt}
    (eq : errorCells pad x (x+m) = errorCells pad y (y+n)) : m = n := by
  have h := congrArg Book.ends eq
  rw [Book.ends_errorCells, Book.ends_errorCells, Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [← Book.size_of_ends x m, h, Book.size_of_ends]

private theorem splitLast {α : Type} {xs ys : List α} {x y : α} (h : xs ++ [x] = ys ++ [y]) :
    xs = ys ∧ x = y := by
  obtain ⟨a,b⟩ := List.append_inj' h rfl
  exact ⟨a,by simpa using b⟩

-- The selector separates a success from a panic.
private theorem notBoth {ts : List Ty} {id : Nat} {t : Ty} {vs ws : List Sierra.Value} {n : Nat} {a b : Felt}
    (typed : Typed (ts ++ [successTy id t]) vs) (eq : vs = ws ++ [errorCells (some n) a b])
    (len : ws.length = ts.length) : False := by
  obtain ⟨v,at',ok⟩ := Aligned.index typed (List.getElem?_concat_length (l := ts) (a := successTy id t))
  subst eq
  rw [← len, List.getElem?_concat_length] at at'
  cases at'
  obtain ⟨_,h,_⟩ := (success_iff (id := id)).mp ok
  exact absurd (List.cons.inj h).1 (by decide)

/-- A well-typed raw return determines the semantic outcome. The only
freedom left by the family is the location of the terminal array. -/
theorem unambiguous {post : Post} {a b : Outcome} {x y : Felt}
    (left : post.Admit a) (right : post.Admit b) (eq : a.render x = b.render y) : a = b := by
  cases post with
  | payload =>
    cases a <;> cases b <;> first | rfl | contradiction
  | ordinary data =>
    cases a <;> cases b <;> first | contradiction | exact congrArg _ eq
  | result id data rc =>
    cases a <;> cases b <;> try contradiction
    · exact congrArg _ eq
    · rename_i r pad
      obtain ⟨q,v,rfl,_,rfl⟩ := Post.Admit.success left
      obtain ⟨hr,_⟩ := (show r.isSome = q.isSome ∧ pad = data.cells.length - 2 from right)
      cases q <;> cases r <;> simp_all [Outcome.render, PRIME_eq]
    · rename_i r pad _
      obtain ⟨q,v,rfl,_,rfl⟩ := Post.Admit.success right
      obtain ⟨hr,_⟩ := (show r.isSome = q.isSome ∧ pad = data.cells.length - 2 from left)
      cases q <;> cases r <;> simp_all [Outcome.render, PRIME_eq]
    · rename_i r pad r' pad'
      obtain ⟨hr,rfl⟩ := (show r.isSome = rc ∧ pad = data.cells.length - 2 from left)
      obtain ⟨hr',rfl⟩ := (show r'.isSome = rc ∧ pad' = data.cells.length - 2 from right)
      cases r <;> cases r' <;> simp_all [Outcome.render]
  | contract =>
    cases a <;> cases b <;> try contradiction
    · obtain ⟨_,_,_,rfl,_,rfl,rfl⟩ := left
      obtain ⟨_,_,_,rfl,_,rfl,rfl⟩ := right
      simp_all [Outcome.render, errorCells]
    · obtain ⟨_,_,_,rfl,_,rfl,rfl⟩ := left
      simp [Outcome.render, errorCells, PRIME_eq] at eq
    · obtain ⟨_,_,_,rfl,_,rfl,rfl⟩ := right
      simp [Outcome.render, errorCells, PRIME_eq] at eq
    · simp_all [Outcome.render]
  | panicking ts r =>
    cases r with
    | none =>
      cases a <;> cases b <;> try contradiction
      rename_i vs pad m vs' pad' n
      obtain ⟨_,rfl⟩ := left
      obtain ⟨_,rfl⟩ := right
      obtain ⟨rfl,cells⟩ := splitLast eq
      rw [sameCells cells]
    | some q =>
      cases a <;> cases b <;> try contradiction
      · exact congrArg _ eq
      · obtain ⟨typed,rfl⟩ := right
        exact (notBoth left eq typed.length).elim
      · obtain ⟨typed,rfl⟩ := left
        exact (notBoth right eq.symm typed.length).elim
      · rename_i vs pad m vs' pad' n
        obtain ⟨_,rfl⟩ := left
        obtain ⟨_,rfl⟩ := right
        obtain ⟨rfl,cells⟩ := splitLast eq
        rw [sameCells cells]

/-- Total semantic typing modulo the free allocation address. Quantifies
over every input and context, independently of the replay workload. -/
theorem typedOutcome {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {f : SFunc} {args : List Sierra.Value}
    (h : check p c cert md = .ok r) (hf : f ∈ p.funcs) (ha : Automatic.Admissible p f args)
    (H : RunContext) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    ¬ IllTyped P H f.entry V ∧ ∃ goal o, post p f = some goal ∧ goal.Admit o ∧
      evaluate p md f args = .ok o ∧
      (∀ x, Returns P H f.entry V (o.render x)) ∧
      ∀ other y, goal.Admit other → Returns P H f.entry V (other.render y) → other = o := by
  obtain ⟨_,safe,o,ev,⟨g,post,ok⟩,all,only⟩ := progress h hf ha H
  refine ⟨safe,g,o,post,ok,ev,all,fun other y good run => ?_⟩
  obtain ⟨_,same⟩ := only _ run
  exact unambiguous good ok same

end HairyCairoChecker.V1.AutomaticOutcome
