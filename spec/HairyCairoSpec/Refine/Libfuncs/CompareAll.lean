import HairyCairoSpec.Refine.Flow
import HairyCairoSpec.Refine.Libfuncs.Limbs

/-! # Inlined strict limb comparison

The fallthrough of each test continues to the next lower limb, ending
in an impossible assertion. Each nonzero jump instead enters its own
one-cell write block after that assertion. The first unequal limb
determines the block. All earlier jumps and AP increments count.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace LimbPair

variable {mem : Memory} {s : Registers} {n i k : Nat} {rc : CellRef} {base : Felt}

/-- The actual failure assertion of the CASM builder. -/
def fail : Check := plus ⟨.fp, -1⟩ ⟨.fp, -1⟩ (.imm 1) false

theorem fail_impossible (h : fail.Holds mem s) : False := by
  obtain ⟨q, hq, _⟩ := id h
  have eq := Option.some.inj ((read_plus h hq rfl).symm.trans hq)
  have nz : Felt.ofInt 1 ≠ 0 := by decide
  grind

/-- Bytes past the failure are reachable by other jumps. Only the
fallthrough to the failure itself is impossible. -/
def barrier (d : Nat) (labels : List Instr) : Flow where
  start := d
  finish := d
  skip := 0
  steps := .fixed 1
  code := (Flow.checks d [fail]).code ++ labels
  ready := true
  Holds := fun _ _ => False
  run := by
    intro mem s t u inside n bound ap fp limit small _ valid loaded hin run out
    simp only [List.all_append, Bool.and_eq_true] at valid
    simp only [size_append] at limit small hin
    obtain ⟨holds, _⟩ := (Flow.checks d [fail]).run bound ap fp
      (by change t.pc + codeSize (Flow.checks d [fail]).code + 0 < _; omega)
      (by change codeSize (Flow.checks d [fail]).code + 0 < _; omega)
      rfl valid.1 (loaded_appendCode.mp loaded).1 (fun j hj => hin j (by omega)) run out
    exact False.elim (fail_impossible holds.1)

/-- On finding a difference, constrain exactly that cell. Finish any
remaining AP increments and skip the lower-priority landing blocks. -/
def landing (n : Nat) (rc : CellRef) (k i : Nat) : Flow :=
  let d := min n (2 * (n-i))
  let check := Flow.checks d [atPtr (tmp i) rc k (d < n)]
  if i = 0 then check
  else check.seq (Flow.jump (min n (d+1)) (3*i-2) (d+1 < n))

theorem landing_record (hk : k < 2^15) (hp : rc.read mem s = some base)
    {x : Felt} (hx : (tmp i).read mem s = some x)
    (h : (landing n rc k i).Holds mem s) :
    Circuit.Record96 mem (base + Felt.ofInt k) x := by
  refine ⟨base, k, hk, rfl, ?_⟩
  unfold landing at h
  dsimp only at h
  split at h
  · exact read_atPtr h.1 hp hx
  · exact read_atPtr h.1.1 hp hx

/-- Build the high-to-low tests over an exact pair encoding. The final
landing contains only a write. All others have a write and a jump.
The shared fork verifies the actual target bytes and allocation depths. -/
def descend (n : Nat) (rc : CellRef) (k : Nat) : Nat → RefExpr → Option Flow
  | 0, _ => some (barrier n ((List.range n).reverse.flatMap fun j => (landing n rc k j).code))
  | i+1, r => do
    let p ← ofRef (i+1) r
    if r = p.cells ∧ p.left.length = i ∧ p.right.length = i then
      let z ← descend n rc k i (p.left ++ p.right)
      let d := min n (2*(n-(i+1)))
      let a := Flow.checks d [diff (tmp i) p.y (.deref p.x) (d < n)]
      let jump := Flow.shared (tmp i) (min n (d+1)) (d+1 < n) z (landing n rc k i)
        (z.code.length - (2*i+1))
      return a.seq jump
    else none

theorem descend_strict (hk : k < 2^15) (hp : rc.read mem s = some base)
    {r : RefExpr} {v : Value} {flow : Flow} (h : descend n rc k i r = some flow)
    (hv : r.eval mem s = some v) (run : flow.Holds mem s) :
    Circuit.Strict mem (base + Felt.ofInt k) i v := by
  induction i generalizing r v flow with
  | zero =>
    rw [descend] at h
    cases h
    exact False.elim run
  | succ i ih =>
    rw [descend] at h
    obtain ⟨p, _, step⟩ := Option.bind_eq_some_iff.mp h
    split at step
    case isFalse => cases step
    rename_i shape
    obtain ⟨rfl, hl, hr⟩ := shape
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at step
    obtain ⟨z, next, rfl⟩ := step
    obtain ⟨as, bs, x, y, rfl, ha, hb, hx, hy⟩ := read_limb_pair (xs := p.left)
      (ys := p.right) (a := p.x) (b := p.y) hv
    have la := congrArg Nat.succ ((mapM_length ha).trans hl)
    have lb := congrArg Nat.succ ((mapM_length hb).trans hr)
    have hd := read_diff run.1.1 hy hx
    rcases run.2 with ⟨he, tail⟩ | ⟨d, he, nz, landed⟩
    · have zero := Option.some.inj (hd.symm.trans he)
      refine .more (w := as ++ bs)
        ⟨as, bs, x, y, rfl, la, lb, Or.inl ⟨rfl, by grind, rfl⟩⟩ (ih next ?_ tail)
      unfold RefExpr.eval at ha hb ⊢
      simp [List.mapM_append, ha, hb]
    · have eq := Option.some.inj (he.symm.trans hd)
      subst d
      exact .done ⟨as, bs, x, y, rfl, la, lb,
        Or.inr ⟨rfl, fun e => nz (by rw [e, Fin.sub_self]), rfl⟩⟩
        (landing_record hk hp hd landed)

end LimbPair

/-- V2 compares all declared limbs and writes the first unequal difference. -/
def u96AllImpl (n : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, args] => do
    let (rc,k) ← r.asBuffer
    if k < 2^15 then
      let flow ← LimbPair.descend n rc k n args
      flow.build [advance rc k 1] none 0
    else none
  | _ => none

theorem u96AllImpl_sound {n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : u96AllImpl n ins = some c) : c.ImplementsH (Circuit.compareAll n) ins := by
  unfold u96AllImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨⟨rc,k⟩, hr, step⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at step
  split at step
  case isFalse => cases step
  rename_i hk
  obtain ⟨flow, next, ok⟩ := Option.bind_eq_some_iff.mp step
  apply Flow.sound ok
  intro mem s vs e run
  obtain ⟨base,_,hp,tail,rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨v,_,hv,done,rfl⟩ := evalRefs_cons.mp tail
  cases done
  exact ⟨[[base + Felt.ofInt k + Felt.ofNat' 1]],
    evalRefs_cons.mpr ⟨_, _, eval_advance _ _ hp, rfl, rfl⟩, rfl, _, v, rfl, rfl,
    LimbPair.descend_strict hk hp next hv run⟩

end HairyCairoSpec.Refine
