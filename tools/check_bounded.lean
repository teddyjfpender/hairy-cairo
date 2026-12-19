import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Check a positive interval, its distinct NonZero wrapper, and its widening to
felt252 on the actual compiler output. No fixture ID or declaration order is assumed. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoChecker.V1

private theorem positive_nonzero {lo hi : Int} {valid : 0 < lo ∧ lo ≤ hi ∧ hi < PRIME}
    {wrapped : Bool} {x : Felt} (hx : (Refine.TypedFlow.Cell.positive lo hi valid wrapped).ok x) :
    x ≠ 0 := by
  rintro rfl
  exact (Int.not_lt_of_ge (show lo ≤ 0 from hx.1)) valid.1

private def value (n : Int) : Lean.Json :=
  let limbs := (List.range 8).map fun i => n.natAbs / 2^(32*i) % 2^32
  let digits := (limbs.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

private def change (decls : List (Nat × Decl)) (generic : String) (k : Decl → Decl) :=
  decls.map fun (id, d) => (id, if d.generic == generic then k d else d)

private def typeRef (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def addType (p : Sierra) (id : Nat) (decl : Decl) : Sierra :=
  let types := p.types ++ [(id, decl)]
  {p with types, sizes := typeSizes (types.map fun (i, d) => ⟨i, d.generic, d.args.map typeArgOf⟩)}

private def refusal (p : Sierra) (f : SFunc) (args : List Value) (reason : String) : IO Unit := do
  let .error err := Automatic.evaluate p {} f args
    | throw (IO.userError s!"unexpected acceptance, expected {reason}")
  unless err.endsWith reason do throw (IO.userError s!"{err}, expected {reason}")

private def check (dir cert : String) : IO Unit := do
  let read := fun path => do
    let .ok j := Lean.Json.parse (← IO.FS.readFile path) | throw (IO.userError s!"invalid JSON {path}")
    pure j
  let .ok p := Sierra.parse (← read s!"{dir}/program.sierra.json") | throw (IO.userError "bad Sierra")
  let .ok c := Casm.parse (← read s!"{dir}/program.casm.json") | throw (IO.userError "bad CASM")
  let .ok t := Cert.parse (← read cert) | throw (IO.userError "bad certificate")
  let [known, entry] := p.funcs | throw (IO.userError "expected two functions")
  let image := #[0] ++ c.bytecode.map Felt.ofInt
  let replay := fun f cells steps args x => do
    match Automatic.checkRun p c t {} f (image ++ cells) steps args with
    | .ok vs => unless vs == [[x]] do throw (IO.userError "wrong returned value")
    | .error err => throw (IO.userError err)
  -- The saved frame pointer and return PC are both final AP.
  let top := Felt.ofNat' (image.size + 4)
  for i in [1:43] do
    let x := Felt.ofNat' i
    replay known #[x, top, top, x] 1 [[x]] x
  let final := Felt.ofNat' (image.size + 6)
  replay entry #[final, final, 17, Felt.ofNat' (image.size + 2), 7, 17] 4 [] 17
  for x in [0, 43, Felt.ofInt (-1)] do
    refusal p known [[x]] "arguments outside semantic domain"
  let prime : Int := PRIME
  for (lo, hi) in [(1, prime-1), (prime-1, prime-1), (17, 17)] do
    let types := change p.types "BoundedInt" fun d => {d with args := [value lo, value hi]}
    let q := {p with types := change types "Const" fun d => {d with args := d.args.take 1 ++ [value hi]}}
    let .ok [[x]] := Automatic.evaluateClosed q {} entry | throw (IO.userError "refused legal endpoint")
    unless x.val == hi.toNat do throw (IO.userError "incorrect endpoint")
  for (lo, hi) in [(0, 42), (-1, 42), (43, 42), (1, prime), (1, prime+42), (1-prime, 42)] do
    let types := change p.types "BoundedInt" fun d => {d with args := [value lo, value hi]}
    -- [-1,42] is a legal signed interval. It still cannot be wrapped without a zero test.
    refusal {p with types} known [[17]] (if lo == -1 then
      "no typing rule for bounded_int_wrap_non_zero or its arguments" else "unsupported parameter or return type")
  for k in [0, 43, (PRIME : Int) + 17, 17 - (PRIME : Int)] do
    let types := change p.types "Const" fun d => {d with args := d.args.take 1 ++ [value k]}
    refusal {p with types} entry [] "no typing rule for const_as_immediate or its arguments"
  for (fromName, toName) in [("bounded_int_wrap_non_zero", "unwrap_non_zero"),
      ("unwrap_non_zero", "bounded_int_wrap_non_zero")] do
    let libfuncs := change p.libfuncs fromName fun d => {d with generic := toName}
    refusal {p with libfuncs} known [[17]] s!"incorrect inputs for {toName}"
  let types := p.types.filter fun (_, d) => d.generic != "NonZero"
  refusal {p with types} known [[17]] "no typing rule for bounded_int_wrap_non_zero or its arguments"
  let libfuncs := change p.libfuncs "upcast" fun d => {d with args := d.args.reverse}
  refusal {p with libfuncs} known [[17]] "no typing rule for upcast or its arguments"
  let some (id, bounded) := p.types.find? (·.2.generic == "BoundedInt")
    | throw (IO.userError "missing bounded type")
  let fresh := (p.types.map Prod.fst).foldl max 0 + 1
  refusal (addType p fresh bounded) known [[17]] "unsupported parameter or return type"
  refusal (addType p fresh ⟨"NonZero", [typeRef id]⟩) known [[17]]
    "no typing rule for bounded_int_wrap_non_zero or its arguments"
  refusal (addType p fresh ⟨"felt252", []⟩) known [[17]] "no typing rule for upcast or its arguments"
  let other := addType p fresh ⟨"BoundedInt", [value 1, value 43]⟩
  let libfuncs := change other.libfuncs "upcast" fun d =>
    {d with args := typeRef fresh :: d.args.drop 1}
  refusal {other with libfuncs} known [[17]] "incorrect inputs for upcast"
  IO.println s!"{dir}: 42 open runs, 1 closed run through RET, legal endpoints and 21 refusals passed."

/-- The certificate must be generated from the same pinned profile as the supplied fixture. -/
def main (args : List String) : IO Unit := do
  let [dir, cert] := args | throw (IO.userError "usage: check_bounded.lean <case> <certificate>")
  check dir cert
