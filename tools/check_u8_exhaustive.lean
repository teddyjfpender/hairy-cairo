import HairyCairoChecker.SierraCasm.AutomaticRun
import Lean

/-! # Exhaustive proof-carrying replay of compiled u8 overflowing addition

Each accepted image is keyed by the parsed Sierra, CASM and certificate.
All 65,536 pairs use the standard open-execution checker. The frame and temporary
cells supply untrusted witnesses.
-/

namespace ExhaustiveAdd

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1

/-- The first argument is an explicit range-check pointer. -/
def inputs (x y : Felt) : List Sierra.Value := [[128], [x], [y]]

/-- Increment the pointer once and return the remainder and carry as a tuple. -/
def answer (x y : Felt) : List Sierra.Value :=
  let n := x.val + y.val
  [[129], [Felt.ofNat' (n % 256), Felt.ofNat' (n / 256)]]

open HairyCairoSpec.Math.Unsigned

/-- The quotient and remainder construction agrees with the independently
specified carry, and reconstruction uniquely determines the result. -/
theorem answer_contract (x y : Felt) (hx : x.val < 256) (hy : y.val < 256) :
    let z := unsignedAdd 8 x.val y.val
    Sum 256 x.val y.val z ∧ (∀ r, Sum 256 x.val y.val r → r = z) ∧
      answer x y = [[129], [Felt.ofNat' z.value, Felt.ofNat' z.overflow.toNat]] := by
  have law := add_spec hx hy
  refine ⟨law, fun _ hr => hr.unique law, ?_⟩
  have carry : (x.val + y.val) / 256 = (decide (256 ≤ x.val + y.val)).toNat := by
    by_cases h : 256 ≤ x.val + y.val
    · rw [decide_eq_true h, Bool.toNat_true]
      omega
    · rw [decide_eq_false h, Bool.toNat_false]
      omega
  dsimp only [answer]
  rw [carry]
  rfl

/-- The carry arm executes an extra jump. The final RET follows separately. -/
def steps (x y : Felt) : Nat := 7 + (x.val + y.val) / 256

/-- Ordinary integer interpretation of all three cells and count through RET.
Neither field reduction nor an arbitrary nonzero overflow flag is possible. -/
theorem answer_law {x y : Felt} (hx : x.val < 256) (hy : y.val < 256) :
    let n := x.val + y.val
    (answer x y).flatten.map Fin.val = [129, n % 256, if n < 256 then 0 else 1] ∧
      steps x y + 1 = if n < 256 then 8 else 9 := by
  have space : 256 < PRIME := by decide
  let n := x.val + y.val
  have bound : n < 512 := by unfold n; omega
  change [129, (Felt.ofNat' (n % 256)).val, (Felt.ofNat' (n / 256)).val] =
    [129, n % 256, if n < 256 then 0 else 1] ∧ 7 + n / 256 + 1 = if n < 256 then 8 else 9
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (show n % 256 < PRIME by omega),
    Nat.mod_eq_of_lt (show n / 256 < PRIME by omega)]
  by_cases small : n < 256
  · simp [small, Nat.div_eq_of_lt small]
  · simp [small, show n / 256 = 1 by omega]

/-- Actual program words, three arguments, saved pointers, temporaries,
stack outputs and one explicit range-check cell at address 128. -/
def image (c : V1.Casm) (x y : Felt) : Array Felt :=
  let n := x.val + y.val
  let z := Felt.ofNat' (n % 256)
  let checked := if n < 256 then Felt.ofNat' (n + (2^128 - 256)) else z
  let temps := if n < 256 then #[1, checked, z] else #[0, Felt.ofNat' n, z]
  let saved := Felt.ofNat' (c.bytecode.size + 12)
  #[0] ++ c.bytecode.map Felt.ofInt ++ #[128, x, y, saved, saved] ++ temps ++
    #[129, z, Felt.ofNat' (n / 256)] ++ Array.replicate (128 - (c.bytecode.size + 12)) 0 ++ #[checked]

variable {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {f : SFunc}

/-- Every bounded input is accepted with the exact mathematical answer. -/
def Verified (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (f : SFunc) : Prop :=
  ∀ x y : Felt, x.val < 256 → y.val < 256 →
    Automatic.checkRun p c cert {} f (image c x y) (steps x y) (inputs x y) = .ok (answer x y)

/-- This includes the loaded bytecode, entry parameter cells, all prefix
range obligations, exact step count, final stack, saved pointers and RET. -/
theorem Verified.execution (h : Verified p c cert f) (x y : Felt)
    (hx : x.val < 256) (hy : y.val < 256) :
    ∃ r e t, Automatic.Execution p c cert {} f (inputs x y) (image c x y) (steps x y)
      (answer x y) r e t :=
  Automatic.checkRun_sound (h x y hx hy)

/-- Complete machine execution and unique, well-typed Sierra return. -/
theorem Verified.total (h : Verified p c cert f) (x y : Felt)
    (hx : x.val < 256) (hy : y.val < 256) :
    let mem := Automatic.memoryAt (image c x y)
    let V := Refine.Env.ofList (f.params.map (·.1)) (inputs x y)
    ∃ e t, (f, some e) ∈ p.funcs.zip cert.entries ∧
      Casm.Run mem (steps x y + 1) (Automatic.start c e (inputs x y)) (Automatic.exit t) ∧
      (stackRef 3).eval mem t = some (answer x y).flatten ∧
      ∀ H, Automatic.Admissible p f (inputs x y) ∧ ¬ IllTyped (strictMeaning p {}) H f.entry V ∧
        Returns (strictMeaning p {}) H f.entry V (answer x y) ∧
        ∀ other, Returns (strictMeaning p {}) H f.entry V other → other = answer x y :=
  Automatic.checkRun_total (h x y hx hy)

/-- The constructed execution also fixes the answer for every other
returning image satisfying the backend premises, including other hints. -/
theorem Verified.all_runs (h : Verified p c cert f) (x y : Felt)
    (hx : x.val < 256) (hy : y.val < 256)
    {r : Report} {mem : Memory} {base : Nat} {s t : Registers}
    (accepted : Automatic.check p c cert {} = .ok r)
    (other : Automatic.Run p c cert {} r f (inputs x y) mem base s t) :
    (stackRef 3).eval mem t = some (answer x y).flatten ∧ t.fp = s.fp := by
  obtain ⟨_, _, _, exec⟩ := h.execution x y hx hy
  exact Automatic.check_evaluated_sound accepted exec.evaluated other

private def pair (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (f : SFunc) (x y : Felt) : Bool :=
  match Automatic.checkRun p c cert {} f (image c x y) (steps x y) (inputs x y) with
  | .ok vs => decide (vs = answer x y)
  | .error _ => false

private def exhaustive (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (f : SFunc) : Bool :=
  (List.range 256).all fun x => (List.range 256).all fun y =>
    pair p c cert f (Felt.ofNat' x) (Felt.ofNat' y)

private theorem representative (x : Felt) : Felt.ofNat' x.val = x :=
  Fin.ext ((Felt.val_ofNat' _).trans (Nat.mod_eq_of_lt x.isLt))

private theorem exhaustive_sound (ok : exhaustive p c cert f) : Verified p c cert f := by
  intro x y hx hy
  have row := List.all_eq_true.mp ok x.val (List.mem_range.mpr hx)
  have entry := List.all_eq_true.mp row y.val (List.mem_range.mpr hy)
  rw [representative x, representative y] at entry
  unfold pair at entry
  split at entry
  · rename_i vs he
    exact he.trans (congrArg Except.ok (of_decide_eq_true entry))
  · contradiction

/-- Verify the entry shape and return evidence indexed by the complete artifacts. -/
def verify (p : V1.Sierra) (c : V1.Casm) (cert : Cert) :
    Except String {f // Verified p c cert f} := do
  let [f] := p.funcs | throw "expected one function"
  let some (.invoke id _ _) := p.stmts[f.entry]? | throw "missing primitive"
  let some d := p.libfuncs.lookup id | throw "missing declaration"
  unless d.generic == "u8_overflowing_add" && d.args.isEmpty do throw "expected u8_overflowing_add"
  let some ins := Automatic.inputDomains p f | throw "unsupported input domain"
  let some outs := Automatic.outputDomains p f | throw "unsupported output domain"
  unless ins.map (·.cells) == [[.rc], [.word 8], [.word 8]] &&
      outs.map (·.cells) == [[.rc], [.word 8, .bit]] do throw "wrong signature"
  if ok : exhaustive p c cert f then return ⟨f, exhaustive_sound ok⟩
  else throw "u8 execution rejected or disagreed with the mathematical answer"

private def data (file : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))

-- This executable gate is outside the package-wide audit. Check the
-- decision procedure and its execution and mathematical theorems here.
run_cmd do
  for decl in [``verify, ``answer_contract, ``answer_law, ``Verified.execution,
      ``Verified.total, ``Verified.all_runs] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

end ExhaustiveAdd

open ExhaustiveAdd HairyCairoChecker

/-- Require a complete proof separately for every supplied artifact directory. -/
def main (roots : List String) : IO Unit := do
  if roots.isEmpty then throw (IO.userError "supply at least one u8 artifact directory")
  for dir in roots do
    let p ← IO.ofExcept (V1.Sierra.parse (← data s!"{dir}/program.sierra.json"))
    let c ← IO.ofExcept (V1.Casm.parse (← data s!"{dir}/program.casm.json"))
    let cert ← IO.ofExcept (V1.Cert.parse (← data s!"{dir}/cert.json"))
    let checked ← IO.ofExcept ((verify p c cert).mapError fun e => s!"{dir} {e}")
    IO.println s!"{dir} function {checked.val.id} passed all 65536 ordered u8 pairs through RET."
