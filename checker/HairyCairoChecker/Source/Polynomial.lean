import HairyCairoSpec.Refine.SymbolicStep
import HairyCairoChecker.Opt.Canon

/-!
# Comparing terms as polynomials

The replay of a derived program has to decide whether two terms are equal, or whether they vanish together, under
the facts of a path. If the facts of the path do not settle this, the tests here compare the polynomials of the
terms, with the checked algebra of the loop optimizer.
-/

namespace HairyCairoChecker.Source.Infer

open HairyCairoSpec HairyCairoSpec.Refine.Symbolic HairyCairoSpec.Opt

private def valuation (e : Valuation) : Val
  | .arg i => e i.toNat
  | _ => 0

-- Bound expansion before multiplying any lists. Saturate both degree and
-- term count, including for terms whose coefficients subsequently cancel.
private def size : Term → Nat × Nat
  | .lit _ | .atom _ => (1,1)
  | .plus x y | .minus x y =>
    let (a,b) := size x
    let (c,d) := size y
    (min 257 (a+c),max b d)
  | .times x y =>
    let (a,b) := size x
    let (c,d) := size y
    (min 257 (a*c),min 65 (b+d))

private def reflect : (x : Term) → {p : Poly // ∀ e, x.eval e = Poly.eval (valuation e) p}
  | .lit x => ⟨Poly.const x,fun _ => (Poly.eval_const ..).symm⟩
  | .atom i => ⟨Poly.atom (.arg i),fun e => (Poly.eval_atom (valuation e) (.arg i)).symm⟩
  | .plus x y =>
    let ⟨a,h⟩ := reflect x
    let ⟨b,k⟩ := reflect y
    ⟨Poly.add a b,fun e => by rw [Term.eval,h e,k e,Poly.eval_add]⟩
  | .minus x y =>
    let ⟨a,h⟩ := reflect x
    let ⟨b,k⟩ := reflect y
    ⟨Poly.sub a b,fun e => by rw [Term.eval,h e,k e,Poly.eval_sub]⟩
  | .times x y =>
    let ⟨a,h⟩ := reflect x
    let ⟨b,k⟩ := reflect y
    ⟨Poly.mul a b,fun e => by rw [Term.eval,h e,k e,Poly.eval_mul]⟩

private def fitsPoly (x : Term) : Bool :=
  let (n,d) := size x
  n ≤ 256 && d ≤ 64

/-- Zero tests may reverse the sign of a difference. This is weaker than value equality. -/
def sameTest (x y : Term) : Option (PLift (∀ e, x.eval e = 0 ↔ y.eval e = 0)) := do
  if h : x = y then return ⟨fun _ => by rw [h]⟩
  guard (fitsPoly x && fitsPoly y)
  let ⟨a,h⟩ := reflect x
  let ⟨b,k⟩ := reflect y
  if eq : Opt.eqPM a b then
    return ⟨fun e => by rw [h e,k e]; exact Opt.eqPM_sound _ _ _ eq⟩
  none

/-- Use the path decision for a provably equivalent predicate. -/
def decideTest (m : Image) (x : Term) :
    Option {b : Bool // ∀ e, Valid m.facts e → (x.eval e = 0 ↔ b = true)} := do
  if let some answer := m.zero x then return answer
  if let some ⟨eq⟩ := sameTest x (.lit 0) then
    return ⟨true,fun e _ => ⟨fun _ => rfl,fun _ => (eq e).mpr rfl⟩⟩
  m.facts.findSome? fun fact => do
    let y ← match fact with
      | .same y _ | .nonzero y => some y
      | _ => none
    let ⟨eq⟩ ← sameTest x y
    let ⟨b,h⟩ ← m.zero y
    return ⟨b,fun e ok => (eq e).trans (h e ok)⟩

/-- Full value equality requires a vanishing difference for every valuation. -/
def sameValue (m : Image) (x y : Term) :
    Option (PLift (∀ e, Valid m.facts e → x.eval e = y.eval e)) := do
  if let some answer := m.equal x y then return answer
  guard (fitsPoly x && fitsPoly y)
  let ⟨a,h⟩ := reflect x
  let ⟨b,k⟩ := reflect y
  if eq : Opt.eqP a b then
    return ⟨fun e _ => by rw [h e,k e]; exact Opt.eqP_sound _ _ _ eq⟩
  none

end HairyCairoChecker.Source.Infer
