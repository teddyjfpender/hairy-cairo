import HairyCairoChecker.Source.SplitLaw

/-! Execute the pinned four-word split, including a decomposition that satisfies
the instruction equations but fails the range-check builtin. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoChecker.V1 HairyCairoChecker.Source

-- The signed field representation is exact on the whole declared interval.
open HairyCairoSpec.Refine.TypedFlow in
private theorem crossing_exact {lo hi : Int}
    {h : -(2^127) ≤ lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 2^127} {nz : Bool} {x : Felt} :
    (Cell.crossing lo hi h nz).ok x ↔ ∃ z, lo ≤ z ∧ z ≤ hi ∧ (nz → z ≠ 0) ∧ x = Felt.ofInt z := by
  constructor
  · intro hc
    refine ⟨Sierra.asInt x, hc.1, hc.2.1, ?_, (Sierra.ofInt_asInt x).symm⟩
    intro hn eq
    have t := Sierra.ofInt_asInt x
    rw [eq] at t
    exact hc.2.2 hn (by rw [← t]; rfl)
  · rintro ⟨z, hl, hu, ne, rfl⟩
    have rep := Sierra.asInt_ofInt (n := z) (by omega) (by omega)
    rw [Cell.ok, rep]
    refine ⟨hl, hu, fun hn e => ne hn ?_⟩
    have zero : Felt.ofInt z = 0 := Fin.ext e
    rw [zero, show Sierra.asInt 0 = 0 by decide] at rep
    exact rep.symm

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def replay (p : Sierra) (c : Casm) (t : Cert) (f : SFunc)
    (a b u d : Felt) (valid : Bool) : IO Unit := do
  let k := Felt.ofNat' (2^32)
  let bias := Felt.ofNat' (2^128 - 2^32)
  let q := d*k + u
  let r := q*k + b
  let x := r*k + a
  let code := #[0] ++ c.bytecode.map Felt.ofInt
  let rc := Felt.ofNat' (code.size + 18)
  let args := [[rc], [x]]
  let image := code ++ #[rc, x, rc, rc, r*k, q*k, d*k, r, q, a, b, u, d,
    a+bias, b+bias, u+bias, d+bias, rc+8, a, a+bias, b, b+bias, u, u+bias, d, d+bias]
  if valid then
    let some token := Automatic.wordToken p | throw (IO.userError "no token type")
    let (_, words) := (Refine.TypedFlow.produceWords token).eval [[x]]
    require (words == [[a],[b],[u],[d]]) "incorrect little-endian decomposition"
    match Automatic.checkRun p c t {} f image 20 args with
    | .ok vs => require (vs == [[rc+8]]) "incorrect verifier pointer advance"
    | .error err => throw (IO.userError err)
  else
    -- The bad limb is 2^32. Its adjusted copy is exactly 2^128.
    require (x.val < 2^128 && a.val == 2^32 && (a+bias).val == 2^128) "bad control input"
    let some ⟨e, _⟩ := Automatic.entryOf p t f | throw (IO.userError "missing entry")
    let mut state := Automatic.start c e args
    for _ in [:21] do
      let some ⟨next, _⟩ := Automatic.hop (Automatic.memoryAt image) state
        | throw (IO.userError "raw machine step failed")
      state := next
    require (state.pc == rc.val && state.ap == rc.val && state.fp == rc.val) "did not execute RET"
    let .error err := Automatic.checkRun p c t {} f image 20 args
      | throw (IO.userError "accepted out-of-range limb")
    require (err.endsWith "invalid machine execution or step count (including range checks)") err

private def refusals (p : Sierra) (c : Casm) (t : Cert) (f entry : SFunc) : IO Unit := do
  let i := f.entry
  let some (.invoke lf args [⟨none, [a,b,u,d]⟩]) := p.stmts[i]? | throw (IO.userError "split changed")
  let some (.invoke vf [rc,_] [⟨none, [w]⟩]) := p.stmts[i+1]? | throw (IO.userError "verifier changed")
  let reject := fun (q : Sierra) => do
    require (!pairedAt q {} i) "paired invalid producer"
    let .error err := Automatic.evaluate q {} f [[7],[0]] | throw (IO.userError "weak producer admitted")
    require (err.endsWith "no typing rule for u128_to_u32_guarantees or its arguments") err
  let edit := fun j stmt => reject {p with stmts := p.stmts.set! j stmt}
  edit i (.invoke lf args [⟨none,[a,a,u,d]⟩])
  edit i (.invoke lf args [⟨some (i+2),[a,b,u,d]⟩])
  edit (i+1) (.invoke vf [rc,b] [⟨none,[w]⟩])
  edit (i+1) (.invoke vf [rc,a] [⟨none,[b]⟩])
  edit (i+1) (.invoke vf [rc,a] [⟨some (i+3),[w]⟩])
  edit (i+4) (.ret [w])
  reject {p with libfuncs := p.libfuncs.map fun (j,l) =>
    (j, if j == vf then {l with args := l.args.reverse} else l)}
  let some token := Automatic.wordToken p | throw (IO.userError "missing guarantee")
  let ref := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson token)])]
  require (Automatic.resultDomain p token).isNone "external guarantee"
  for (name, op) in [("drop", HairyCairoChecker.Impl.drop), ("dup", .dup), ("snapshot_take", .dup)] do
    require (Automatic.ruleFor p ⟨name, [ref]⟩ op).isNone s!"accepted {name} for a guarantee"
  for flags in [[true,true,false,false],[true,false,true,false]] do
    let q := {p with declared := p.declared.map fun (n, fs) => (n, if n == token then flags else fs)}
    let .error e := Automatic.check q c t {} | throw (IO.userError "forged token properties")
    require (e.endsWith s!"inconsistent or unsupported properties for BoundedIntGuarantee at {token}") e
  let .error e := Automatic.evaluate p {} f [[0], [Felt.ofNat' (2^128)]]
    | throw (IO.userError "out-of-range split input")
  require (e.endsWith "arguments outside semantic domain") e
  -- A positive field residue cannot stand in for a negative bounded literal.
  let limbs := (List.range 8).map fun j => (PRIME - 3) / 2^(32*j) % 2^32
  let alias := Lean.Json.mkObj [("Value", .arr #[.num 1, Lean.toJson limbs])]
  let q := {p with types := p.types.map fun (n, t) => (n,
    if t.generic == "Const" && (t.args[1]? >>= valueArg) == some (-3) then
      {t with args := t.args.take 1 ++ [alias]} else t)}
  let .error e := Automatic.evaluate q {} entry [[17]] | throw (IO.userError "unreduced literal")
  require (e.endsWith "no typing rule for const_as_immediate or its arguments") e

private def load (path : String) : IO Lean.Json := do
  let .ok j := Lean.Json.parse (← IO.FS.readFile path) | throw (IO.userError s!"invalid JSON {path}")
  return j

/-- Exercise the program and its certificate from the same pinned profile. -/
def main (args : List String) : IO Unit := do
  let [dir, cert] := args | throw (IO.userError "expected directory and certificate")
  let .ok p := Sierra.parse (← load s!"{dir}/program.sierra.json") | throw (IO.userError "bad Sierra")
  let .ok c := Casm.parse (← load s!"{dir}/program.casm.json") | throw (IO.userError "bad CASM")
  let .ok t := Cert.parse (← load cert) | throw (IO.userError "bad certificate")
  let [test, split, entry] := p.funcs | throw (IO.userError "expected three functions")
  let report ← IO.ofExcept (Automatic.check p c t {})
  require (CompiledSplit.ValidLayout p c t {} report split) "unexpected split layout"
  for f in [test, entry] do
    require (!CompiledSplit.ValidLayout p c t {} report f) "accepted a different entry"
  let changed := {c with bytecode := c.bytecode.set! 7 (c.bytecode[7]! + 1)}
  require (!CompiledSplit.ValidLayout p changed t {} report split) "accepted changed split code"
  for n in [0, 1, 2^32-1, 2^32, 2^64, 2^96, 0x0123456789abcdef0011223344556677, 2^128-1] do
    if h : n < 2^128 then
      let x : Fin (2^128) := ⟨n, h⟩
      let img := CompiledSplit.image c x
      let out ← IO.ofExcept (Automatic.checkRun p c t {} split img 20 (CompiledSplit.inputs x))
      require (out == [[90]] && img.size == 90 &&
        SplitLaw.readCells (Automatic.memoryAt img) 82 == some (SplitLaw.cells n))
        "incorrect constructed split or range cells"
    else throw (IO.userError "invalid test word")
  let k := Felt.ofNat' (2^32)
  replay p c t split 0 0 0 0 true
  replay p c t split 0 1 0 0 true
  replay p c t split (k-1) (k-1) (k-1) (k-1) true
  replay p c t split 1 2 3 4 true
  replay p c t split k 0 0 0 false
  for i in [:13] do
    let n := (i : Int) - 6
    let x := Felt.ofInt n
    match Automatic.evaluate p {} test [[x]] with
    | .ok vs => require (-5 ≤ n && n ≤ 5 && vs == [[if n = 0 then 1000 else x]]) "wrong zero test"
    | .error e => require ((n < -5 || 5 < n) && e.endsWith "arguments outside semantic domain") e
  let .ok vs := Automatic.evaluate p {} entry [[17]] | throw (IO.userError "main failed")
  require (vs == [[33], [1000, Felt.ofInt (-3), 4]]) "incorrect main result"
  refusals p c t split entry
  IO.println s!"{dir}: checked bounded words, paired verifiers and RC replay"
