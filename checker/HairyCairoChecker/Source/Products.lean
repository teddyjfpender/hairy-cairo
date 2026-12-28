import HairyCairoChecker.Source.Derive

/-!
# Two compiled programs for one source

Each of two compiled programs is checked against the same source, so both give the same results. No simulation
between the two is needed or trusted. A policy then compares the lengths of the constructed runs. These lengths
are numbers of steps: they are neither gas charges nor times.
-/

namespace HairyCairoChecker.Source.Infer

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Symbolic
open HairyCairoChecker.V1
open HairyCairoSpec.Source.FieldProgram (Function)
open SymbolicTrace (values)

/-- Independently selected entry and checked backend. -/
structure Product where
  /-- Lowered program. -/
  p : V1.Sierra
  /-- Loaded machine program. -/
  c : V1.Casm
  /-- Backend certificate. -/
  cert : Cert
  /-- Consumer metadata. -/
  md : Meta
  /-- Backend result. -/
  r : Report
  /-- Selected method. -/
  f : SFunc
  /-- Exact replay of this backend. -/
  accepted : Automatic.check p c cert md = .ok r

/-- The consumer chooses the comparison, independently of either product. -/
inductive Policy where
  /-- Require only functional preservation. -/
  | equivalent
  /-- Require weak improvement on each input. -/
  | nonIncreasing
  /-- Require strict improvement on each input. -/
  | strict
  deriving DecidableEq

/-- Count executed instructions including the outer RET. -/
def Policy.allows (policy : Policy) (before after : Nat) : Prop :=
  match policy with
  | .equivalent => True
  | .nonIncreasing => after ≤ before
  | .strict => after < before

/-- Conservative inclusive bounds over all leaves, even unreachable ones. -/
def Cover.bounds : Cover → Nat × Nat
  | .leaf _ n => (n+1,n+1)
  | .branch _ l r =>
    let (a,b) := l.bounds
    let (c,d) := r.bounds
    (min a c,max b d)

theorem Cover.bounded (t : Cover) (e : Valuation) :
    t.bounds.1 ≤ t.cost e + 1 ∧ t.cost e + 1 ≤ t.bounds.2 := by
  induction t with
  | leaf => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | branch x l r hl hr =>
    simp only [bounds,cost]
    split <;> omega

private def Improves (policy : Policy) (a b : Cover) :=
  ∀ e, policy.allows (a.cost e + 1) (b.cost e + 1)

-- A cheap sufficient condition when control flow has been rewritten.
private def byBounds (a b : Cover) : (p : Policy) → Option (PLift (Improves p a b))
  | .equivalent => some ⟨fun _ => trivial⟩
  | .nonIncreasing =>
    if h : b.bounds.2 ≤ a.bounds.1 then
      some ⟨fun e => Nat.le_trans (b.bounded e).2 (Nat.le_trans h (a.bounded e).1)⟩
    else none
  | .strict =>
    if h : b.bounds.2 < a.bounds.1 then
      some ⟨fun e => Nat.lt_of_le_of_lt (b.bounded e).2 (Nat.lt_of_lt_of_le h (a.bounded e).1)⟩
    else none

-- Correlate paths only after proving that their predicates agree on all inputs.
private def compareCost (policy : Policy) : (a b : Cover) → Option (PLift (Improves policy a b))
  | .branch x l r, .branch y s t => do
    if let some proof := byBounds (.branch x l r) (.branch y s t) policy then return proof
    let ⟨eq⟩ ← sameTest x y
    let ⟨left⟩ ← compareCost policy l s
    let ⟨right⟩ ← compareCost policy r t
    return ⟨by
      intro e
      simp only [Cover.cost,eq e]
      split
      · exact left e
      · exact right e⟩
  | a,b => byBounds a b policy

/-- Common ABI and input ordering for both machines. -/
def arguments (fn : Function) (e : Valuation) :=
  values e (inputs 0 (List.replicate fn.arity 1))

/-- Each product independently realizes the consumer result at the stated cost. -/
def Product.Satisfies (a : Product) (fn : Function) (tree : Cover) :=
  ∀ e, Timed a.p a.c a.cert a.md a.r a.f (arguments fn e) [[fn.body.eval e]] (tree.cost e)

/-- Every pair of permitted returning runs, including different memories and bases,
agrees on its observable scalar and independently restores both caller frames. -/
theorem agreement {a b : Product} {fn : Function} {l r : Cover}
    (left : a.Satisfies fn l) (right : b.Satisfies fn r) (e : Valuation)
    {m n i j s t u v}
    (ra : Automatic.Run a.p a.c a.cert a.md a.r a.f (arguments fn e) m i s t)
    (rb : Automatic.Run b.p b.c b.cert b.md b.r b.f (arguments fn e) n j u v) :
    (stackRef 1).eval m t = (stackRef 1).eval n v ∧ t.fp = s.fp ∧ v.fp = u.fp := by
  obtain ⟨x,h⟩ := (left e).1.sound _ _ _ _ ra
  obtain ⟨y,k⟩ := (right e).1.sound _ _ _ _ rb
  exact ⟨x.trans y.symm,h,k⟩

private def build (a : Product) (fn : Function) (budget : Budget) :
    Except String {result : Cover × Nat // a.Satisfies fn result.1} := do
  let some ⟨o,_⟩ := Automatic.entryOf a.p a.cert a.f | throw "uncertified entry"
  let (tree,n) ← propose a.c o (inputs 0 (List.replicate fn.arity 1)) budget
  let ⟨checked⟩ ← checkTimed a.accepted a.f fn o tree
  return ⟨(tree,n),checked⟩

/-- The trees and search counts for one source declaration. -/
abbrev Pair := (Cover × Nat) × (Cover × Nat)

/-- Both machines satisfy the same declaration, under the same valuation. -/
def Related (a b : Product) (fn : Function) (policy : Policy) (pair : Pair) : Prop :=
  a.Satisfies fn pair.1.1 ∧ b.Satisfies fn pair.2.1 ∧
    ∀ e, policy.allows (pair.1.1.cost e + 1) (pair.2.1.cost e + 1)

private def compareFn (a b : Product) (fn : Function) (policy : Policy) (budget : Budget) :
    Except String {pair : Pair // Related a b fn policy pair} := do
  let ⟨l,h⟩ ← (build a fn budget).mapError fun e => s!"baseline statement {a.f.entry}: {e}"
  let ⟨r,k⟩ ← (build b fn budget).mapError fun e => s!"candidate statement {b.f.entry}: {e}"
  let some ⟨cost⟩ := compareCost policy l.1 r.1
    | throw s!"unproved per-input step policy, baseline {l.1.bounds}, candidate {r.1.bounds}"
  return ⟨(l,r),h,k,cost⟩

/-- Single consumer-selected entry, allowing different function IDs and helper sets. -/
def compareProducts (a b : Product) (bytes : ByteArray) (entry : String)
    (policy : Policy) (budget : Budget := {}) :
    Except String {pair : Pair // ∃ fn, HairyCairoSpec.Source.FieldProgram.read bytes entry = .ok fn ∧
      Related a b fn policy pair} := do
  let ⟨fn,parsed⟩ ← Automatic.attach (HairyCairoSpec.Source.FieldProgram.read bytes entry)
  let ⟨pair,h⟩ ← compareFn a b fn policy budget
  return ⟨pair,fn,parsed,h⟩

/-- Declaration name, ordinal and both replay trees. -/
abbrev Row := String × Nat × Pair

/-- A lockstep proof consumes each declaration and both complete function tables.
There is no constructor for skipped, repeated or extra rows. -/
inductive Covers (a b : Product) (policy : Policy) :
    Nat → List (String × Function) → List SFunc → List SFunc → List Row → Prop where
  /-- All three lists exhausted. -/
  | done {i} : Covers a b policy i [] [] [] []
  /-- The next two IDs must equal the declaration ordinal. -/
  | next {i name fn fs x y xs ys pair rows} :
    x.id = i → y.id = i →
    Related {a with f := x} {b with f := y} fn policy pair →
    Covers a b policy (i+1) fs xs ys rows →
    Covers a b policy i ((name,fn)::fs) (x::xs) (y::ys) ((name,i,pair)::rows)

private def compareRows (a b : Product) (policy : Policy) (budget : Budget) :
    (i : Nat) → (fs : List (String × Function)) → (xs ys : List SFunc) →
    Except String {rows : List Row // Covers a b policy i fs xs ys rows}
  | _,[],[],[] => pure ⟨[],.done⟩
  | i,(name,fn)::fs,x::xs,y::ys => do
    if h : x.id = i ∧ y.id = i then
      let ⟨p,ok⟩ ← (compareFn {a with f := x} {b with f := y} fn policy budget).mapError
        fun e => s!"{name} (id {i}): {e}"
      let ⟨rows,tail⟩ ← compareRows a b policy budget (i+1) fs xs ys
      return ⟨(name,i,p)::rows,.next h.1 h.2 ok tail⟩
    else throw s!"{name}: expected declaration id {i}, got {x.id} and {y.id}"
  | i,_,_,_ => throw s!"source and target function counts differ at declaration {i}"

/-- Full-unit preservation for native products with declaration-order IDs. -/
def compareAll (a b : Product) (bytes : ByteArray) (policy : Policy) (budget : Budget := {}) :
    Except String {rows : List Row // ∃ fs, HairyCairoSpec.Source.FieldProgram.readAll bytes = .ok fs ∧
      fs ≠ [] ∧ Covers a b policy 0 fs a.p.funcs b.p.funcs rows} := do
  let ⟨fs,parsed⟩ ← Automatic.attach (HairyCairoSpec.Source.FieldProgram.readAll bytes)
  match h : fs with
  | [] => throw "empty source"
  | f::rest =>
    let ⟨rows,proof⟩ ← compareRows a b policy budget 0 (f::rest) a.p.funcs b.p.funcs
    return ⟨rows,f::rest,h ▸ parsed,List.cons_ne_nil _ _,proof⟩

end HairyCairoChecker.Source.Infer
