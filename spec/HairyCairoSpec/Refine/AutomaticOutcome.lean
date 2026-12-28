import HairyCairoSpec.Refine.Recorded
import HairyCairoSpec.Refine.AllPaths
import HairyCairoSpec.Refine.AutomaticOption
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # Exact return families for a single allocation at a terminal error

The Sierra address of an empty array is arbitrary. A one-cell append fixes
the second pointer by field addition. Neither memory contents nor freshness
are part of those value relations. A family records all raw returns, even
at the last field element. A metered wrapper may also return an empty
span at a free pointer on success.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- The cells of a panic value between two pointers. The bare array and the panic
tuple have no selector. The error arm of a result has one, and zero padding. -/
def errorCells (pad : Option Nat) (a b : Felt) : Value :=
  match pad with
  | none => [a,b]
  | some n => 1 :: (List.replicate n 0 ++ [a,b])

/-- An observable return, retaining every cell other than the free pointer. -/
inductive Outcome where
  /-- Exact ordinary data, including the zero selector and any range pointer. -/
  | success (values : List Value)
  /-- A one-element error tuple, before the enum wrapper. -/
  | payload
  /-- The one-element error arm of a two-way result. -/
  | failure (rc : Option Felt) (padding : Nat)
  /-- Ordinary leading values, such as the remaining gas, and then a panic value
  whose array has the given size in cells. -/
  | panic (values : List Value) (padding : Option Nat) (size : Felt)
  /-- A metered success with empty returned calldata. The two pointers coincide. -/
  | emptySpan (rc gas system : Felt)
  deriving DecidableEq

/-- Raw Sierra return for any choice of allocation pointer. -/
def Outcome.render (p : Felt) : Outcome → List Value
  | .success values => values
  | .payload => [[p,p+1]]
  | .failure rc n => rc.toList.map (fun x => [x]) ++ [1 :: (List.replicate n 0 ++ [p,p+1])]
  | .panic values pad size => values ++ [errorCells pad p (p+size)]
  | .emptySpan rc gas system => [[rc],[gas],[system],[0,p,p]]

/-- Return signatures are separate from ordinary, admissible parameter types. -/
inductive Post where
  /-- The unwrapped error tuple. -/
  | payload
  /-- A helper returning ordinary data only, with any implicit arguments first. -/
  | ordinary (types : List Ty)
  /-- The actual enum, its success data and optional range pointer. -/
  | result (id : Nat) (data : Ty) (rc : Bool)
  /-- Ordinary leading results of any types, then a panic value: the raw tuple, or
  an enum with its identity and success data. -/
  | panicking (types : List Ty) (result : Option (Nat × Ty))
  /-- RangeCheck, GasBuiltin, System and a panic result with a returned felt span. -/
  | contract
  deriving DecidableEq

/-- Ordinary result types for a successful return. -/
def successPost (id : Nat) (data : Ty) (rc : Bool) : List Ty :=
  (if rc then [scalar .rc] else []) ++ [successTy id data]

/-- The postcondition determines both the arity and the exact selector and padding. -/
def Post.Admit : Post → Outcome → Prop
  | .payload, .payload => True
  | .ordinary ts, .success vs => Typed ts vs
  | .result id t rc, .success vs => Typed (successPost id t rc) vs
  | .result _ t rc, .failure r n => r.isSome = rc ∧ n = t.cells.length - 2
  | .panicking ts (some (id,t)), .success vs => Typed (ts ++ [successTy id t]) vs
  | .panicking ts r, .panic vs pad _ => Typed ts vs ∧ pad = r.map fun x => x.2.cells.length - 2
  | .contract, .emptySpan _ gas _ => gas.val < 2^64
  | .contract, .panic vs pad size =>
    ∃ rc gas sys : Felt, vs = [[rc],[gas],[sys]] ∧ gas.val < 2^64 ∧ pad = some 0 ∧ size = 1
  | _, _ => False

/-- Number of distinct Sierra return variables. -/
def Post.arity : Post → Nat
  | .ordinary ts => ts.length
  | .result _ _ true => 2
  | .panicking ts _ => ts.length + 1
  | .contract => 4
  | _ => 1

theorem Post.Admit.length {goal : Post} {out : Outcome} (h : goal.Admit out) (p : Felt) :
    (out.render p).length = goal.arity := by
  cases goal with
  | payload => cases out <;> first | rfl | contradiction
  | ordinary ts =>
    cases out with
    | success vs => exact (show Typed ts vs from h).length
    | _ => contradiction
  | result id t b =>
    cases out with
    | payload => contradiction
    | success vs =>
      change Typed (successPost id t b) vs at h
      cases b <;> exact h.length
    | failure r n =>
      obtain ⟨rfl, _⟩ := (show r.isSome = b ∧ n = t.cells.length - 2 from h)
      cases r <;> rfl
    | panic | emptySpan => contradiction
  | contract =>
    cases out with
    | emptySpan => rfl
    | panic vs pad size =>
      obtain ⟨_,_,_,rfl,_,_,_⟩ := h
      rfl
    | _ => contradiction
  | panicking ts r =>
    cases out with
    | success vs =>
      cases r with
      | none => contradiction
      | some x =>
        have len := (show Typed (ts ++ [successTy x.1 x.2]) vs from h).length
        simpa [Outcome.render, Post.arity] using len
    | panic vs pad size =>
      have len : vs.length = ts.length := by
        cases r <;> exact (And.left h : Typed ts vs).length
      simp [Outcome.render, Post.arity, len]
    | _ => cases r <;> contradiction

/-- On success the selector is literally zero, the data is right-aligned,
and the range pointer is present precisely when required by the ABI. -/
theorem Post.Admit.success {id : Nat} {t : Ty} {rc : Bool} {vs : List Value}
    (h : (Post.result id t rc).Admit (.success vs)) :
    ∃ (q : Option Felt) (data : Value), q.isSome = rc ∧ Good t.cells data ∧
      vs = q.toList.map (fun x => [x]) ++ [0 :: (List.replicate (2-t.cells.length) 0 ++ data)] := by
  change Typed (successPost id t rc) vs at h
  cases rc with
  | false =>
    obtain ⟨_,rfl,ok⟩ := one h
    obtain ⟨v,rfl,shape⟩ := (success_iff (id := id) (t := t)).mp ok
    exact ⟨none,v,rfl,shape,rfl⟩
  | true =>
    obtain ⟨q,_,rfl,_,hs⟩ := takeCell h
    obtain ⟨_,rfl,ok⟩ := one hs
    obtain ⟨v,rfl,shape⟩ := (success_iff (id := id) (t := t)).mp ok
    exact ⟨some q,v,rfl,shape,rfl⟩

/-- A success that carries the range pointer, with typed data. -/
theorem Post.Admit.checked {id : Nat} {t : Ty} {vs : List Value} (flat : t.flat)
    (h : (Post.result id t true).Admit (.success vs)) : ∃ (q : Felt) (data : Value),
      vs = [[q], 0 :: (List.replicate (2-t.cells.length) 0 ++ data)] ∧ data.length = t.cells.length ∧
      Typed [t] [data] := by
  obtain ⟨_ | q, data, present, legal, rfl⟩ := h.success
  · contradiction
  · exact ⟨q, data, rfl, legal.length, .cons (Ty.ofFlat flat legal) .nil⟩

/-- A success without a range pointer, with typed data. -/
theorem Post.Admit.plain {id : Nat} {t : Ty} {vs : List Value} (flat : t.flat)
    (h : (Post.result id t false).Admit (.success vs)) : ∃ data : Value,
      vs = [0 :: (List.replicate (2-t.cells.length) 0 ++ data)] ∧ data.length = t.cells.length ∧
      Typed [t] [data] := by
  obtain ⟨_ | q, data, present, legal, rfl⟩ := h.success
  · exact ⟨data, rfl, legal.length, .cons (Ty.ofFlat flat legal) .nil⟩
  · contradiction

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}

/-- No bad input on any path, with exactly the displayed set of returns. -/
structure Family (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value)
    (out : Outcome) : Prop where
  /-- All permitted choices have well-founded continuations. -/
  allPaths : AllPaths P H i V
  /-- Both soundness and realizability for the entire family. -/
  exact : ∀ vs, Returns P H i V vs ↔ ∃ p, vs = out.render p

variable {out : Outcome} {args xs ps : List Nat} {vals : List Value}

theorem Family.safe (h : Family P H i V out) : ¬ IllTyped P H i V := h.allPaths.safe

theorem Family.success {vs ys : List Value} (h : Family P H i V (.success vs)) :
    Returns P H i V ys ↔ ys = vs := by
  simp [h.exact, Outcome.render]

/-- A failing family genuinely permits distinct raw payloads in the same context. -/
theorem Family.multiple (h : Family P H i V out)
    (err : out = .payload ∨ ∃ rc pad, out = .failure rc pad) :
    ∃ xs ys, Returns P H i V xs ∧ Returns P H i V ys ∧ xs ≠ ys := by
  refine ⟨out.render 0, out.render 1, (h.exact _).mpr ⟨0,rfl⟩, (h.exact _).mpr ⟨1,rfl⟩, ?_⟩
  rcases err with rfl | ⟨rc,pad,rfl⟩ <;> simp [Outcome.render, show (0 : Felt) ≠ 1 by decide]

theorem Family.invoke {sem : ExecSem} {brs : List (Nat × List Nat)} {b t : Nat}
    {ys : List Value} (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (pre : (sem H).pre vals) (det : (sem H).Deterministic) (rel : (sem H).rel b vals ys)
    (br : brs[b]? = some (t,xs)) (len : ys.length = xs.length)
    (tail : Family P H t ((V.drop args).setAll xs ys) out) : Family P H i V out := by
  constructor
  · exact .deterministic hp hv pre det rel br len tail.allPaths
  · exact fun vs => (returns_forced hp hv pre det rel br len).trans (tail.exact vs)

/-- The callee may allocate once. Its continuation must be deterministic
for each raw return and must preserve the very same choice of address. -/
theorem Family.call {entry : Nat} {ret : Outcome}
    (hp : P i = some (.call entry ps args xs)) (hv : V.get args = some vals)
    (callee : Family P H entry (Env.ofList ps vals) ret)
    (len : ∀ p, (ret.render p).length = xs.length)
    (resume : ∀ p, Total P H (i+1) ((V.drop args).setAll xs (ret.render p)) (out.render p)) :
    Family P H i V out := by
  constructor
  · refine .call hp hv callee.allPaths ?_ ?_
    · intro _ r
      obtain ⟨p,rfl⟩ := (callee.exact _).mp r
      exact len p
    · intro _ r
      obtain ⟨p,rfl⟩ := (callee.exact _).mp r
      exact (resume p).allPaths
  · intro vs
    constructor
    · intro done
      obtain ⟨_, r, _, result⟩ := (returns_call hp hv).mp done
      obtain ⟨p, rfl⟩ := (callee.exact _).mp r
      exact ⟨p, (resume p).unique result⟩
    · rintro ⟨p, rfl⟩
      exact .call hp hv ((callee.exact _).mpr ⟨p,rfl⟩) (len p) (resume p).returns

/-- Every permitted result of one step leads to the same family. -/
theorem Family.choose {sem : ExecSem} {brs : List (Nat × List Nat)}
    (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (pre : (sem H).pre vals) (real : ∃ b outs, (sem H).rel b vals outs)
    (shape : ∀ b outs, (sem H).rel b vals outs →
      ∃ t xs, brs[b]? = some (t,xs) ∧ outs.length = xs.length)
    (tails : ∀ b outs t xs, (sem H).rel b vals outs → brs[b]? = some (t,xs) →
      Family P H t ((V.drop args).setAll xs outs) out) : Family P H i V out := by
  constructor
  · exact .invoke hp hv pre real shape fun _ _ _ _ rel br => (tails _ _ _ _ rel br).allPaths
  · intro vs
    constructor
    · intro done
      obtain ⟨_, _, _, _, _, rel, br, _, rest⟩ := (returns_invoke hp hv).mp done
      exact ((tails _ _ _ _ rel br).exact _).mp rest
    · intro shown
      obtain ⟨_,_,rel⟩ := real
      obtain ⟨_,_,br,len⟩ := shape _ _ rel
      exact .invoke hp hv pre rel br len (((tails _ _ _ _ rel br).exact _).mpr shown)

/-- A single fallthrough producing one variable. -/
def Bind (P : Nat → Option PStmt) (i : Nat) (s : LibfuncSem) (args : List Nat) (x : Nat) :=
  P i = some (.invoke (fun _ => s) args [(i+1,[x])])

/-- Allocate one terminal span. Every pointer is possible, and all remaining
instructions are deterministic once that pointer has been fixed. -/
theorem Family.allocate {x : Nat} (hp : Bind P i arrayNew [] x)
    (body : ∀ p, Total P H (i+1) ((V.drop []).set x [p,p]) (out.render p)) :
    Family P H i V out := by
  unfold Bind at hp
  constructor
  · refine .invoke (vals := []) hp rfl rfl ⟨0,[[0,0]],rfl,rfl,0,rfl⟩ ?_ ?_
    · intro _ _ rel
      obtain ⟨rfl,_,p,rfl⟩ := rel
      exact ⟨_,_,rfl,rfl⟩
    · intro _ _ _ _ rel branch
      obtain ⟨rfl,_,p,rfl⟩ := rel
      cases branch
      exact (body p).allPaths
  · intro vs
    constructor
    · intro done
      obtain ⟨_, _, _, _, _, rel, branch, _, result⟩ := (returns_invoke hp (vals := []) rfl).mp done
      obtain ⟨rfl, _, p, rfl⟩ := rel
      cases branch
      exact ⟨p, (body p).unique result⟩
    · rintro ⟨p, rfl⟩
      exact .invoke hp (vals := []) (outs := [[p,p]]) rfl rfl ⟨rfl,rfl,p,rfl⟩ rfl rfl (body p).returns


private theorem next {a : LibfuncSem} {x : Nat} {v : Value} {vs : List Value}
    (hp : Bind P i a args x) (hv : V.get args = some vals)
    (pre : a.pre vals) (det : a.Deterministic) (rel : a.rel 0 vals [v])
    (tail : Total P H (i+1) ((V.drop args).set x v) vs) : Total P H i V vs :=
  .invoke hp hv pre det rel rfl rfl tail

private theorem save {x : Nat} {v : Value} {vs : List Value} (hp : Bind P i identity [x] x)
    (hv : V.find? x = some v) (tail : Total P H (i+1) ((V.drop [x]).set x v) vs) :
    Total P H i V vs :=
  next (vals := [v]) hp (by simp [Env.get, hv]) ⟨v, rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ tail

/-- A checked helper, parameterized by the actual input and temporary names. -/
structure MakePayload (P : Nat → Option PStmt) (i a b c d e : Nat) : Prop where
  /-- The fresh allocation and later marker cannot shadow live data. -/
  fresh : a ≠ b ∧ c ≠ d
  /-- Allocate an empty array. -/
  alloc : Bind P i arrayNew [] b
  /-- Append one field element. -/
  append : Bind P (i+1) arrayAppend [b,a] c
  /-- The zero-sized marker. -/
  marker : Bind P (i+2) structConstruct [] d
  /-- The tuple, with the marker first. -/
  pack : Bind P (i+3) structConstruct [d,c] e
  /-- Store it at the final stack location. -/
  store : Bind P (i+4) identity [e] e
  /-- Return exactly that binding. -/
  ret : P (i+5) = some (.ret [e])

/-- After the allocation at `p` everything is determined. -/
theorem MakePayload.after {a b c d e : Nat} {v : Felt}
    (m : MakePayload P i a b c d e) (hv : V.find? a = some [v]) (p : Felt) :
    Total P H (i+1) ((V.drop []).set b [p,p]) [[p,p+1]] := by
  refine next (vals := [[p,p],[v]]) (v := [p,p+1]) m.append ?_
    ⟨p,p,[v],rfl⟩ arrayAppend_det ⟨rfl,p,p,[v],rfl,rfl⟩ ?_
  · simp [Env.get, Env.find?_set, Env.find?_drop, m.fresh.1, hv]
  refine next (vals := []) (v := []) m.marker rfl trivial structConstruct_det ⟨rfl,rfl⟩ ?_
  refine next (vals := [[],[p,p+1]]) (v := [p,p+1]) m.pack ?_ trivial structConstruct_det
    ⟨rfl,rfl⟩ ?_
  · simp [Env.get, Env.find?_set, Env.find?_drop, m.fresh.2]
  exact save (v := [p,p+1]) m.store (by simp [Env.find?_set])
    (.ret m.ret (by simp [Env.get, Env.find?_set]))

theorem MakePayload.family {a b c d e : Nat} {v : Felt}
    (m : MakePayload P i a b c d e) (hv : V.find? a = some [v]) :
    Family P H i V .payload :=
  Family.allocate m.alloc (m.after hv)

/-! ## The word of a panic

The relation of `array_append` does not say what the payload holds. A recorded execution
(`Refine/Recorded`) does, and the word it has at the returned pointer is a function of the inputs. -/

/-- An execution whose appends in `append` put their element where the end pointer says. -/
abbrev Placed (append : Nat → Bool) (P : Nat → Option PStmt) : Nat → Option PStmt :=
  recordedProgram append P AppendPlaced

/-- The values `vs` render the outcome, and a panic has the word `w` at the pointer they contain. -/
def Outcome.Speaks (heap : Heap) (vs : List Value) (w : Felt) : Outcome → Prop
  | .success _ | .emptySpan .. => True
  | .panic front pad size => size = 1 ∧ ∃ p, vs = (Outcome.panic front pad size).render p ∧ heap p.val = some w
  | out => ∃ p, vs = out.render p ∧ heap p.val = some w

theorem MakePayload.speaks {a b c d e : Nat} {v : Felt} {append : Nat → Bool} {vs : List Value}
    (m : MakePayload P i a b c d e) (hv : V.find? a = some [v]) (on : append (i+1) = true)
    (run : Returns (Placed append P) H i V vs) : Outcome.payload.Speaks H.heap vs v := by
  obtain ⟨_, _, _, _, _, _, _, rel, _, branch, _, tail⟩ := run.invoked m.alloc
  obtain ⟨rfl, _, p, rfl⟩ := rel
  cases branch
  have same := (m.after hv p).unique tail.unrecorded
  obtain ⟨vals, _, _, _, _, get, _, _, placed, _⟩ := tail.invoked m.append
  have known : ((V.drop []).setAll [b] [[p,p]]).get [b,a] = some [[p,p],[v]] := by
    simp [Env.get, Env.setAll, Env.find?_set, Env.find?_drop, m.fresh.1, hv]
  cases known.symm.trans get
  exact ⟨p, same, (placed on p p [v] rfl).1⟩

/-- Statements of two flows, each once. -/
def joinSites (xs ys : List Nat) : List Nat := xs ++ ys.filter (!xs.contains ·)

theorem joinSites_all {xs ys : List Nat} {append : Nat → Bool}
    (on : ∀ j ∈ joinSites xs ys, append j = true) :
    (∀ j ∈ xs, append j = true) ∧ ∀ j ∈ ys, append j = true := by
  refine ⟨fun j h => on j (List.mem_append_left _ h), fun j h => ?_⟩
  by_cases old : j ∈ xs
  · exact on j (List.mem_append_left _ old)
  · exact on j (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simpa using old⟩))

/-- Wrapping the error result is terminal. No pointer can influence control flow. -/
inductive Wrap (P : Nat → Option PStmt) (i x y pad : Nat) : Option Nat → Prop where
  /-- No range pointer to return. -/
  | plain : Bind P i (enumInit 1 pad) [x] y → Bind P (i+1) identity [y] y →
      P (i+2) = some (.ret [y]) → Wrap P i x y pad none
  /-- Preserve the range pointer, stored immediately before the enum. -/
  | checked {r : Nat} : r ≠ x → r ≠ y → Bind P i (enumInit 1 pad) [x] y →
      Bind P (i+1) identity [r] r → Bind P (i+2) identity [y] y →
      P (i+3) = some (.ret [r,y]) → Wrap P i x y pad (some r)

private def pointer (V : Env Value) (r : Option Nat) : Option Felt :=
  r.map fun k => part ((V.find? k).getD []) 0

/-- The only binding which can remain live across the error call. -/
def resources (r : Option Nat) : Env Ty := r.toList.map fun k => (k, scalar .rc)

theorem Wrap.total {r : Option Nat} {x y pad : Nat} (w : Wrap P i x y pad r)
    (fit : Fits (resources r) V) (p : Felt) :
    Total P H i (V.set x [p,p+1]) (Outcome.render p (.failure (pointer V r) pad)) := by
  let result := (1 : Felt) :: (List.replicate pad 0 ++ [p,p+1])
  cases w with
  | plain init store ret =>
    refine next (vals := [[p,p+1]]) (v := result) init (by simp [Env.get, Env.find?_set])
      ⟨_,rfl⟩ (enumInit_det 1 pad) ⟨rfl,_,rfl,rfl⟩ ?_
    refine save (v := result) store (by simp [Env.find?_set]) (.ret ret ?_)
    simp [Env.get, Env.find?_set, Outcome.render, pointer, result]
  | @checked r hx hy init rc store ret =>
    obtain ⟨v, hv, valid⟩ := fit r _ (show (resources (some r)).find? r = some (scalar .rc) by
      simp [resources, Env.find?])
    cases valid with | @cons _ _ q _ _ tail =>
    cases tail
    refine next (vals := [[p,p+1]]) (v := result) init (by simp [Env.get, Env.find?_set])
      ⟨_,rfl⟩ (enumInit_det 1 pad) ⟨rfl,_,rfl,rfl⟩ ?_
    refine save (v := [q]) rc ?_ (save (v := result) store ?_ (.ret ret ?_))
    · simp [Env.find?_set, Env.find?_drop, hx, hy, hv]
    · simp [Env.find?_set, Env.find?_drop, Ne.symm hy]
    · simp [Env.get, Env.find?_set, Env.find?_drop, Outcome.render, pointer, hv, result, part, hy]

variable {T : Env Ty} {goal : Post} {ts : List Ty}

/-- A checked, executable family for every environment covered by a type map. -/
structure Flow (P : Nat → Option PStmt) (i : Nat) (T : Env Ty) (goal : Post) where
  /-- Calculate the observable result, without making a choice of pointer. -/
  run : Env Value → Outcome
  /-- Every permitted initial environment and context is covered. -/
  valid : ∀ V, Fits T V → goal.Admit (run V) ∧ ∀ H, Family P H i V (run V)
  /-- The contents of slots and tokens cannot influence the outcome. -/
  blind : ∀ {V W}, Fits T V → Fits T W → Alike T V W → run V = run W
  /-- The appends that write a payload. -/
  sites : List Nat
  /-- The word of the panic, if there is one. -/
  says : Env Value → Felt
  /-- It is in the memory of every execution that records these appends. -/
  told : ∀ {V append H vs}, Fits T V → (∀ j ∈ sites, append j = true) →
    Returns (Placed append P) H i V vs → (run V).Speaks H.heap vs (says V)
  /-- Neither slots nor tokens can influence the word. -/
  mute : ∀ {V W}, Fits T V → Fits T W → Alike T V W → says V = says W

/-- The private allocation block consumes one field binding. -/
def Flow.helper {a b c d e : Nat} (m : MakePayload P i a b c d e)
    (ht : T.find? a = some (scalar .field)) : Flow P i T .payload where
  run _ := .payload
  valid := by
    intro V fit
    obtain ⟨_, hv, shape⟩ := fit a _ ht
    cases shape with | cons _ tail =>
    cases tail
    exact ⟨trivial, fun _ => m.family hv⟩
  blind _ _ _ := rfl
  sites := [i+1]
  says V := part ((V.find? a).getD []) 0
  told := by
    intro V append H vs fit on run
    obtain ⟨_, hv, shape⟩ := fit a _ ht
    cases shape with | cons _ tail =>
    cases tail
    rw [hv]
    exact m.speaks hv (on _ (List.mem_singleton_self _)) run
  mute _ _ same := by rw [same a _ ht rfl]

private def returnSuccess (hp : P i = some (.ret args)) (ht : T.get args = some ts)
    (read : ts.all Ty.readable)
    (allowed : ∀ vs, Typed ts vs → goal.Admit (.success vs)) : Flow P i T goal where
  run V := .success ((V.get args).getD [])
  valid := by
    intro V fit
    obtain ⟨vs, hv, ok⟩ := fit.get ht
    rw [hv]
    refine ⟨allowed vs ok, fun H => ?_⟩
    have run : Total P H i V vs := .ret hp hv
    refine ⟨run.allPaths, fun _ => ⟨fun r => ⟨0, run.unique r⟩, ?_⟩⟩
    rintro ⟨_, rfl⟩
    exact run.returns
  blind _ _ same := by rw [same.get ht read]
  sites := []
  says _ := 0
  told _ _ _ := trivial
  mute _ _ _ := rfl

/-- Success uses precisely the ordinary zero-selector postcondition. -/
def Flow.ret {id : Nat} {t : Ty} {rc : Bool}
    (hp : P i = some (.ret args)) (ht : T.get args = some (successPost id t rc))
    (read : (successPost id t rc).all Ty.readable) : Flow P i T (.result id t rc) :=
  returnSuccess hp ht read fun _ ok => ok

/-- An ordinary successful return contains no extra selector or free pointer. -/
def Flow.retOrdinary (hp : P i = some (.ret args)) (ht : T.get args = some ts)
    (read : ts.all Ty.readable) : Flow P i T (.ordinary ts) :=
  returnSuccess hp ht read fun _ ok => ok

private theorem untouched {α : Type} {y : Nat} : ∀ (xs : List Nat) (vs : List α) (V : Env α),
    y ∉ xs → (V.setAll xs vs).find? y = V.find? y
  | [], _, _, _ => by simp [Env.setAll]
  | _ :: _, [], _, _ => by simp [Env.setAll]
  | x :: xs, v :: vs, V, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Env.setAll, untouched xs vs _ h.2, Env.find?_set, ite_eq_right h.1]

private theorem readBack (V : Env Value) (nodup : xs.Nodup) (h : vals.length = xs.length) :
    (V.setAll xs vals).get xs = some vals := by
  induction xs generalizing V vals with
  | nil => cases vals <;> simp_all [Env.get]
  | cons x xs ih =>
    cases vals with
    | nil => simp at h
    | cons v vals =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp nodup
      have tail := ih (V.set x v) rest (by simpa using h)
      simp only [Env.get] at tail
      simp [Env.get, Env.setAll, tail, untouched xs vals _ absent, Env.find?_set]

variable {entry : Nat}

/-- A tail call forwards every return, in order and with no leftover live data. -/
def Flow.forward (hp : P i = some (.call entry ps args xs)) (ht : T.get args = some ts)
    (read : ts.all Ty.readable)
    (callee : Flow P entry (Env.ofList ps ts) goal)
    (len : goal.arity = xs.length) (nodup : xs.Nodup) (hr : P (i+1) = some (.ret xs)) :
    Flow P i T goal where
  run V := callee.run (Env.ofList ps ((V.get args).getD []))
  valid := by
    intro V fit
    obtain ⟨vs, hv, ok⟩ := fit.get ht
    rw [hv]
    obtain ⟨post, run⟩ := callee.valid _ (ok.env ps)
    have sizes := fun p => (post.length p).trans len
    exact ⟨post, fun H => .call hp hv (run H) sizes
      (fun p => .ret hr (readBack _ nodup (sizes p)))⟩
  blind _ _ same := by rw [same.get ht read]
  sites := callee.sites
  says V := callee.says (Env.ofList ps ((V.get args).getD []))
  told := by
    intro V append H vs fit on run
    obtain ⟨ws, hv, ok⟩ := fit.get ht
    simp only [hv, Option.getD_some]
    obtain ⟨_, zs, get, inner, len', tail⟩ := run.called hp
    cases hv.symm.trans get
    have done : Total P H (i+1) ((V.drop args).setAll xs zs) zs := .ret hr (readBack _ nodup len')
    cases done.unique tail.unrecorded
    exact callee.told (ok.env ps) on inner
  mute _ _ same := by rw [same.get ht read]

/-- Only a payload-producing callee can be used to initialize the error arm. -/
def Flow.wrap {r : Option Nat} {id x y : Nat} {data : Ty}
    (hp : P i = some (.call entry ps args [x])) (ht : T.get args = some ts)
    (read : ts.all Ty.readable)
    (callee : Flow P entry (Env.ofList ps ts) .payload)
    (rest : T.drop args = resources r) (w : Wrap P (i+1) x y (data.cells.length - 2) r) :
    Flow P i T (.result id data r.isSome) where
  run V := .failure (pointer (V.drop args) r) (data.cells.length - 2)
  valid := by
    intro V fit
    obtain ⟨vs, hv, ok⟩ := fit.get ht
    obtain ⟨post, run⟩ := callee.valid _ (ok.env ps)
    have same : callee.run (Env.ofList ps vs) = .payload := by
      cases eq : callee.run (Env.ofList ps vs) <;> rw [eq] at post <;> first | rfl | contradiction
    rw [same] at run
    have fits : Fits (resources r) (V.drop args) := rest ▸ fit.drop args
    refine ⟨⟨by simp [pointer], rfl⟩, fun H => ?_⟩
    exact .call hp hv (run H) (fun _ => rfl) (w.total fits)
  blind _ _ same := by
    have same := rest ▸ same.drop args
    congr 1
    cases r with
    | none => rfl
    | some k =>
      simp only [pointer, Option.map_some,
        same k (scalar .rc) (by simp [resources, Env.find?]) rfl]
  sites := callee.sites
  says V := callee.says (Env.ofList ps ((V.get args).getD []))
  told := by
    intro V append H vs fit on run
    obtain ⟨ws, hv, ok⟩ := fit.get ht
    simp only [hv, Option.getD_some]
    obtain ⟨_, zs, get, inner, _, tail⟩ := run.called hp
    cases hv.symm.trans get
    have post := (callee.valid _ (ok.env ps)).1
    have same : callee.run (Env.ofList ps ws) = .payload := by
      cases eq : callee.run (Env.ofList ps ws) <;> rw [eq] at post <;> first | rfl | contradiction
    have word := callee.told (ok.env ps) on inner
    rw [same] at word
    obtain ⟨p, rfl, word⟩ := word
    exact ⟨p, (w.total (rest ▸ fit.drop args) p).unique tail.unrecorded, word⟩
  mute _ _ same := by rw [same.get ht read]

/-- All typed successors must yield outcomes in the same postcondition. -/
structure Arms (P : Nat → Option PStmt) (T : Env Ty) (goal : Post)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) where
  /-- Compute the outcome at the selected successor. -/
  run : Nat → Env Value → List Value → Outcome
  /-- No unreachable arm is skipped. -/
  valid : ∀ {b ts V ys}, sigs[b]? = some ts → Fits T V → Typed ts ys →
    goal.Admit (run b V ys) ∧ ∃ t xs, brs[b]? = some (t,xs) ∧ ys.length = xs.length ∧
    ∀ H, Family P H t (V.setAll xs ys) (run b V ys)
  /-- No branch depends on the contents of a slot or token. -/
  blind : ∀ {b ts V W ys zs}, sigs[b]? = some ts → Fits T V → Fits T W → Typed ts ys →
    Typed ts zs → Alike T V W → Same ts ys zs → run b V ys = run b W zs
  /-- The appends that write a payload in some arm. -/
  sites : List Nat
  /-- The word of a panic at the selected successor. -/
  says : Nat → Env Value → List Value → Felt
  /-- Each arm keeps its word. -/
  told : ∀ {b ts V ys t xs append H vs}, sigs[b]? = some ts → Fits T V → Typed ts ys →
    brs[b]? = some (t,xs) → (∀ j ∈ sites, append j = true) →
    Returns (Placed append P) H t (V.setAll xs ys) vs → (run b V ys).Speaks H.heap vs (says b V ys)
  /-- As for the outcome. -/
  mute : ∀ {b ts V W ys zs}, sigs[b]? = some ts → Fits T V → Fits T W → Typed ts ys →
    Typed ts zs → Alike T V W → Same ts ys zs → says b V ys = says b W zs

variable {brs : List (Nat × List Nat)} {sigs : List (List Ty)}

/-- Empty remainder of a branch table. -/
def Arms.nil : Arms P T goal [] [] where
  run _ _ _ := .payload
  valid := by intro b _ _ _ h; cases b <;> cases h
  blind := by intros; rfl
  sites := []
  says _ _ _ := 0
  told := by intro b _ _ _ _ _ _ _ _ h; cases b <;> cases h
  mute := by intros; rfl

/-- Check a branch and the remainder of the table. -/
def Arms.cons {t : Nat} (len : ts.length = xs.length)
    (head : Flow P t (T.setAll xs ts) goal) (tail : Arms P T goal brs sigs) :
    Arms P T goal ((t,xs) :: brs) (ts :: sigs) where
  run b V ys := match b with
    | 0 => head.run (V.setAll xs ys)
    | n+1 => tail.run n V ys
  valid := by
    rintro (_ | b) _ V ys hb hv hy
    · cases hb
      obtain ⟨post, run⟩ := head.valid _ (hv.setAll xs hy)
      exact ⟨post, _, _, rfl, hy.length.trans len, run⟩
    · exact tail.valid hb hv hy
  blind := by
    rintro (_ | b) _ V W ys zs hb hv hw hy hz same eq
    · cases hb
      exact head.blind (hv.setAll xs hy) (hw.setAll xs hz) (same.setAll xs hy.length hz.length eq)
    · exact tail.blind hb hv hw hy hz same eq
  sites := joinSites head.sites tail.sites
  says b V ys := match b with
    | 0 => head.says (V.setAll xs ys)
    | n+1 => tail.says n V ys
  told := by
    rintro (_ | b) _ V ys _ _ _ _ _ hb hv hy branch on run
    · cases hb
      cases branch
      exact head.told (hv.setAll xs hy) (joinSites_all on).1 run
    · exact tail.told hb hv hy branch (joinSites_all on).2 run
  mute := by
    rintro (_ | b) _ V W ys zs hb hv hw hy hz same eq
    · cases hb
      exact head.mute (hv.setAll xs hy) (hw.setAll xs hz) (same.setAll xs hy.length hz.length eq)
    · exact tail.mute hb hv hw hy hz same eq

/-- Interpret one step. Every other permitted choice has the same family. -/
def Flow.take {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Step sem)
    (ht : T.get args = some r.inputs) (arms : Arms P (T.drop args) goal brs r.outputs) :
    Flow P i T goal where
  run V :=
    let o := r.eval ((V.get args).getD [])
    arms.run o.1 (V.drop args) o.2
  valid := by
    intro V fit
    obtain ⟨vs, hv, ok⟩ := fit.get ht
    rw [hv]
    obtain ⟨ts, hb, hy, h⟩ := r.valid vs ok
    have live := fit.drop args
    refine ⟨(arms.valid hb live hy).1, fun H => .choose hp hv (h H).1 ⟨_,_,(h H).2.1⟩ ?_ ?_⟩
    · intro b ys rel
      obtain ⟨rfl, typed, _⟩ := (h H).2.2 b ys rel
      obtain ⟨_, t, xs, br, len, _⟩ := arms.valid hb live typed
      exact ⟨t,xs,br,len⟩
    · intro b ys t xs rel br
      obtain ⟨rfl, typed, same⟩ := (h H).2.2 b ys rel
      obtain ⟨_, _, _, br', _, runs⟩ := arms.valid hb live typed
      cases Option.some.inj (br.symm.trans br')
      have eq := arms.blind hb live live hy typed Alike.refl same
      simp only [Option.getD_some]
      rw [eq]
      exact runs H
  blind := by
    intro V W hv hw same
    obtain ⟨_, _, he, hf, eq, _, hb, hy⟩ := r.alike ht hv hw same
    simp only [he, hf, Option.getD_some, eq]
    exact arms.blind hb (hv.drop args) (hw.drop args) hy hy (same.drop args) .refl
  sites := arms.sites
  says V :=
    let o := r.eval ((V.get args).getD [])
    arms.says o.1 (V.drop args) o.2
  told := by
    intro V append H vs fit on run
    obtain ⟨ws, hv, ok⟩ := fit.get ht
    simp only [hv, Option.getD_some]
    obtain ⟨_, hb, hy, step⟩ := r.valid ws ok
    obtain ⟨_, _, _, _, _, get, _, rel, _, branch, _, tail⟩ := run.invoked hp
    cases hv.symm.trans get
    obtain ⟨rfl, typed, same⟩ := (step H).2.2 _ _ rel
    have live := fit.drop args
    rw [arms.blind hb live live hy typed Alike.refl same, arms.mute hb live live hy typed Alike.refl same]
    exact arms.told hb live typed branch on tail
  mute := by
    intro V W hv hw same
    obtain ⟨_, _, he, hf, eq, _, hb, hy⟩ := r.alike ht hv hw same
    simp only [he, hf, Option.getD_some, eq]
    exact arms.mute hb (hv.drop args) (hw.drop args) hy hy (same.drop args) .refl

/-- Every ordinary instruction uses the existing deterministic rule unchanged. -/
def Flow.invoke {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (ht : T.get args = some r.inputs) (read : r.inputs.all Ty.readable)
    (arms : Arms P (T.drop args) goal brs r.outputs) : Flow P i T goal :=
  .take hp (r.step read) ht arms

/-- Safety is itself an invariant, by contraposition of the four error constructors. -/
def safeTyping (P : Nat → Option PStmt) (H : RunContext) : Typing P H where
  holds i V := ¬ IllTyped P H i V
  inputs ok hp hv := Classical.byContradiction fun hn => ok (.here hp hv hn)
  next ok hp hv pre rel br len bad := ok (.invoke hp hv pre rel br len bad)
  enter ok hp hv bad := ok (.callIn hp hv bad)
  resume ok hp hv ret len bad := ok (.callRet hp hv ret len bad)

end HairyCairoSpec.Refine.TypedFlow
