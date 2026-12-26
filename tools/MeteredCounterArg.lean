import MeteredCounterU128

/-! Every admitted stateful wrapper checks its first u128 argument.
No private hint may redirect the CPU to the malformed argument path. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Method
set_option maxRecDepth 8192

private def site : Method → U128.Site
  | .initialize => .constructorArg
  | .increase => .increaseArg
  | .decrease => .decreaseArg

variable {meth : Method} {m : Store} {g v last n : Nat} {args : Array Felt}
local notation "pc" => meth.row.offset
local macro "sameOp" k:ident : term => `(by cases ($k) <;> rfl)
local macro "inside" k:ident : term => `(by cases ($k) <;> decide)
local macro "win" k:ident : term =>
  `(by cases ($k) <;> exact Window.mk (by decide) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

private theorem valid (ctx : Entered m args g) (run : Walk m last n (reg (pc+18) 12 7))
    (small : v < 2^128) (read : Read m 10 (word v)) : False := by
  have env : (site meth).Env m := by
    cases meth <;> exact ⟨ctx.program,ctx.rc,ctx.returnPc,ctx.checked⟩
  refine U128.validBranch (last := last) (n := n) env ?_ small ?_
  · cases meth <;> exact run
  · cases meth <;> exact read

/-- The exact stack before the wrapper checks whether the second word
is present. Only the constructor expects a second word. -/
structure Loaded (m : Store) (g v len : Nat) : Prop where
  gas : Read m 8 (word g)
  value : Read m 10 (word v)
  next : Read m 12 (ptr 4 1)
  endPtr : Read m 13 (ptr 4 len)
  remaining : Read m 14 (word (len-1))

theorem argument (ctx : Entered m args (g+meth.fee)) (run : Walk m last n (reg pc 7 7))
    (len : args.size = 1 ∨ args.size = 2) (arg : args[0]? = some (Felt.ofNat v))
    (small : v < 2^128) :
    Loaded m g v args.size ∧ ∃ k, Walk m last k (reg (pc+43) 15 7) ∧ n = k+11 := by
  have p := ctx.program
  obtain ⟨gas,read,_,r16,t0⟩ := load ctx run len arg
  obtain ⟨_,_,_,tail,t16⟩ := jumpIf p r16 11 6 22 true (win meth) (sameOp meth)
    (immediate p (pc+17) 22 (inside meth) (sameOp meth)) (sameOp meth) (sameOp meth) (sameOp meth)
  split at tail
  · exact False.elim (valid (meth := meth) ctx tail small read)
  obtain ⟨_,_,_,_,r39,t38⟩ := indexed p tail 10 0 2 1 false ctx.rc
    (win meth) (sameOp meth) (sameOp meth) (sameOp meth) (sameOp meth)
  obtain ⟨_,_,_,next,b,inc,r41,t39⟩ := addCell p r39 12 3 ⟨0,pc+40⟩ (win meth) (sameOp meth)
    (immediate p (pc+40) 1 (inside meth) (sameOp meth)) (sameOp meth) (pc+41) (sameOp meth)
  rw [stack b ctx.lo] at inc
  rw [plusOne inc] at next
  obtain ⟨_,hi,r42,t41⟩ := copyCell p r41 13 6 ⟨1,4⟩ (win meth) (sameOp meth)
    ctx.hi (sameOp meth) (pc+42) (sameOp meth)
  obtain ⟨_,_,k,h,d,dist,r43,t42⟩ := addCell p r42 13 14 ⟨1,12⟩ (win meth)
    (sameOp meth) next (sameOp meth) (pc+43) (sameOp meth)
  rw [stack h hi] at dist
  have endEq : args.size = 1+(args.size-1) := by omega
  rw [endEq] at dist
  rw [distance (a := 1) (b := args.size-1) (by omega) dist] at d
  exact ⟨⟨gas,read,next,hi,d⟩,k,r43,by omega⟩

#print axioms argument
end MeteredCounter.Method
