import HairyCairoSpec.Cairo.Core

/-!
# Static check of a core program

`Program.check` types every function body against its declaration, without inference, because the
core carries the types it needs. Jumps have every type, since control never reaches what follows
them. The check does not trust the elaborator: it runs on its output and recomputes which
functions lie on a call cycle.

Nothing here is trusted. `Sound.lean` proves that a checked program is never stuck, and `Halts.lean`
that a run of it ends when its gas counter is finite or when `Program.halts` holds without one.
Whether the sites are where upstream withdraws gas is tested, not proved. See
docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- The type of a field. -/
def Ty.at : Ty → List Nat → Option Ty
  | t, [] => some t
  | .tup ts, k :: ks => ts[k]?.bind (·.at ks)
  | _, _ :: _ => none

/-- The type of a place in a frame. -/
def Place.ty (Γ : List Ty) (p : Place) : Option Ty := Γ[p.slot]?.bind (·.at p.path)

/-- What an expression can refer to. -/
structure Scope where
  /-- The functions. -/
  program : Program
  /-- The result type of the running function. -/
  out : Ty
  /-- The type of `break` values, inside a loop. -/
  loop : Option Ty := none

mutual
/-- The expression has the type `t` in the frame `Γ`. -/
def Expr.ok (S : Scope) (Γ : List Ty) : Expr → Ty → Bool
  | .lit v, t => t.has v
  | .place p, t => decide (p.ty Γ = some t)
  | .tuple es, .tup ts => Expr.okAll S Γ es ts
  | .tuple _, _ => false
  | .struct fs, .tup ts =>
      decide (fs.length = ts.length ∧ (fs.map (·.1)).Nodup) && Expr.okFields S Γ fs ts
  | .struct _, _ => false
  | .prim p es, t => match p.sig with
      | some (ts, out) => decide (out = t) && Expr.okAll S Γ es ts
      | none => false
  | .call f as rs, t => match S.program[f]? with
      | some d => decide (d.out = t ∧ rs.map (Place.ty Γ) = d.refs.map some) &&
          Expr.okAll S Γ as d.args
      | none => false
  | .mat ts e arms, t => Expr.ok S Γ e (.enm ts) && Expr.okArms S Γ arms ts t
  | .letE s e b, t => Expr.ok S Γ e s && Expr.ok S (Γ ++ [s]) b t
  | .seq s a b, t => Expr.ok S Γ a s && Expr.ok S Γ b t
  | .assign p e, t => decide (t = .unit) && match p.ty Γ with
      | some s => Expr.ok S Γ e s
      | none => false
  | .loop s b, t => decide (s = t) && Expr.ok { S with loop := some s } Γ b .unit
  | .brk e, _ => match S.loop with
      | some s => Expr.ok S Γ e s
      | none => false
  | .cont, _ => S.loop.isSome
  | .ret e, _ => Expr.ok S Γ e S.out
/-- Each expression has the type at its position. -/
def Expr.okAll (S : Scope) (Γ : List Ty) : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, t :: ts => Expr.ok S Γ e t && Expr.okAll S Γ es ts
  | _, _ => false
/-- Each field has the type at its index. -/
def Expr.okFields (S : Scope) (Γ : List Ty) : List (Nat × Expr) → List Ty → Bool
  | [], _ => true
  | (k, e) :: es, ts => (match ts[k]? with | some t => Expr.ok S Γ e t | none => false) &&
      Expr.okFields S Γ es ts
/-- There is one arm for each payload type, and each arm has the type `t`. -/
def Expr.okArms (S : Scope) (Γ : List Ty) : List Expr → List Ty → Ty → Bool
  | [], [], _ => true
  | a :: as, s :: ts, t => Expr.ok S (Γ ++ [s]) a t && Expr.okArms S Γ as ts t
  | _, _, _ => false
end

/-! ## Call cycles -/

mutual
/-- The functions that an expression calls. -/
def Expr.calls : Expr → List Nat
  | .lit _ | .place _ | .cont => []
  | .tuple es | .prim _ es => Expr.callsAll es
  | .struct fs => Expr.callsFields fs
  | .call f as _ => f :: Expr.callsAll as
  | .mat _ e arms => e.calls ++ Expr.callsAll arms
  | .letE _ a b | .seq _ a b => a.calls ++ b.calls
  | .assign _ e | .loop _ e | .brk e | .ret e => e.calls
/-- The functions that several expressions call. -/
def Expr.callsAll : List Expr → List Nat
  | [] => []
  | e :: es => e.calls ++ Expr.callsAll es
/-- The functions that field expressions call. -/
def Expr.callsFields : List (Nat × Expr) → List Nat
  | [] => []
  | (_, e) :: es => e.calls ++ Expr.callsFields es
end

/-- The functions reached from `fs` in at most `n` more calls. -/
def Program.reach (P : Program) : Nat → List Nat → List Nat
  | 0, fs => fs
  | n + 1, fs =>
      P.reach n (fs ++ ((fs.filterMap (P[·]?)).flatMap (·.body.calls)).eraseDups).eraseDups

/-- The function can call itself, directly or through others. -/
def Program.cyclic (P : Program) (f : Nat) : Bool :=
  match P[f]? with
  | some d => (P.reach P.length d.body.calls.eraseDups).contains f
  | none => false

/-! ## Termination -/

mutual
/-- The expression ends if the calls in `done` end. With a gas counter a loop ends too, because
each round withdraws gas. -/
def Expr.settles (m : Mode) (done : Nat → Bool) : Expr → Bool
  | .lit _ | .place _ | .cont => true
  | .tuple es | .prim _ es => Expr.settlesAll m done es
  | .struct fs => Expr.settlesFields m done fs
  | .call f as _ => done f && Expr.settlesAll m done as
  | .mat _ e arms => e.settles m done && Expr.settlesAll m done arms
  | .letE _ a b | .seq _ a b => a.settles m done && b.settles m done
  | .assign _ e | .brk e | .ret e => e.settles m done
  | .loop _ b => decide (m = .metered) && b.settles m done
/-- `Expr.settles` for each expression. -/
def Expr.settlesAll (m : Mode) (done : Nat → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.settles m done && Expr.settlesAll m done es
/-- `Expr.settles` for each field. -/
def Expr.settlesFields (m : Mode) (done : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: es => e.settles m done && Expr.settlesFields m done es
end

/-- A call needs no other reason to end: its function is in `fs`, or it withdraws gas first. -/
def Program.free (P : Program) (m : Mode) (fs : List Nat) (f : Nat) : Bool :=
  fs.contains f || (decide (m = .metered) && match P[f]? with | some d => d.site | none => false)

/-- The functions that are known to end after `n` rounds. Each round adds those that call only
functions known before. -/
def Program.settled (P : Program) (m : Mode) : Nat → List Nat
  | 0 => []
  | n + 1 =>
      let fs := P.settled m n
      (List.range P.length).filter fun f => match P[f]? with
        | some d => d.body.settles m (P.free m fs)
        | none => false

/-- Every function is known to end. Without a gas counter this needs a program without loops and
without call cycles. With one it needs a gas site on each call cycle. -/
def Program.halts (P : Program) (m : Mode) : Bool :=
  (List.range P.length).all (P.settled m P.length).contains

/-! ## Programs -/

/-- The declaration at index `f` is well typed, and its gas site is where a cycle needs it. -/
def Decl.ok (P : Program) (f : Nat) (d : Decl) : Bool :=
  Expr.ok ⟨P, d.out, none⟩ (d.args ++ d.refs) d.body d.out && d.site == P.cyclic f

/-- Every declaration is well typed, and a gas counter ends every run. -/
def Program.check (P : Program) : Bool :=
  ((List.range P.length).all fun f => match P[f]? with | some d => d.ok P f | none => false) &&
    P.halts .metered

end HairyCairoSpec.Cairo
