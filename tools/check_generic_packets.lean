import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Held-out test for opaque-leaf packet movement (layout domain).

Packet rows keep their receipt and their nominal source closure: the
layout domain only widens the type trees the packet route accepts, so
that members other than products and sums are opaque slots with the
checker's own widths and recomputed permissions.

1. Withhold the independent store rules. Every single-field result store
   (`StoreResult`, for example `PanicResult`) becomes a packet row, only with
   the receipt and only under the receipt-bound packet version.
2. `store_temp<Felt252Dict<u128>>` is outside the exact tree. The layout
   domain resolves it and the receipt-bound packet route covers it.
3. Changing the declared permission, the size table or the type table of
   the opaque operand is refused. Permissions are recomputed from the
   declarations with upstream's type rules, so falsely granting a store,
   drop or copy permission is refused too.
-/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open Lean (Json)

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] generic packets: {label}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (p : V1.Sierra) (t : Cert) (m k : Json) (sh : String) : Except String Meta := do
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"] ["token_usages"]
  t.upstream.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh do throw "metadata or digest"
  let supplied ← (← m.getObjValAs? (List Json) "gas").mapM fun row => do
    certFields row "gas" ["statement","amount"]
    pure ((← row.getObjValAs? Nat "statement"), (← row.getObjValAs? Nat "amount"))
  let table ← Gas.Costs.parse k t.upstream
  let solved ← Gas.solveMeta p table sh
  discard <| Gas.checkAmounts solved supplied
  return {gas := solved, usages := table.usages.filter fun row => row.2.any (· != 0)}

private structure Bundle where
  p : V1.Sierra
  c : V1.Casm
  t : Cert
  m : Meta

private def bundle (program work : System.FilePath) : IO Bundle := do
  let (sj,sh) ← load (program / "program.sierra.json")
  let (cj,_) ← load (program / "program.casm.json")
  let (tj,_) ← load (work / "cert.json")
  let (mj,_) ← load (work / "meta.json")
  let (kj,_) ← load (work / "costs.json")
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let t ← IO.ofExcept (Cert.parse tj)
  require "incomplete certificate" t.complete
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  return ⟨p,c,t,← IO.ofExcept (metered p t mj kj sh)⟩

/-- The row at one statement of a possibly mutated program, with its own receipt. -/
private def row (b : Bundle) (p : V1.Sierra) (w : Layout.Withhold) (i : Nat) (receipted : Bool := true) :
    IO (Option String) := do
  let some (.invoke lf args bs) := p.stmts[i]? | throw (IO.userError "lost invocation")
  let some d := p.libfuncs.lookup lf | throw (IO.userError "lost specialization")
  let s : Site := ⟨b.c,b.t,i,args,bs⟩
  let ctx := implCtx b.m b.c b.t i
  let receipt ← if receipted then do
      match LocalStore.verify p b.c b.t b.m with
      | .ok r => pure (some (⟨s,rfl,b.m,r⟩ : LocalStore.Bound p (some s)))
      | .error _ => return none
    else pure none
  return (Coverage.classifyWith w p d ctx (Jump.edge p b.t i args bs) (some s) receipt).map Subtype.val

private def decl (p : V1.Sierra) (i : Nat) : Option V1.Decl := do
  let .invoke lf _ _ ← p.stmts[i]? | none
  p.libfuncs.lookup lf

private def operand (p : V1.Sierra) (i : Nat) : Option Nat := do
  (← decl p i).args.head?.bind typeArg

/-- Withhold the independent store rules and recover each result store. -/
private def results (b : Bundle) (name : String) : IO (Nat × Nat) := do
  let p := b.p
  let mut restored := 0
  let mut opened := 0
  for i in [:p.stmts.size] do
    let some d := decl p i | continue
    unless d.generic == "store_temp" && (StoreResult.resolve p d).isSome do continue
    let base ← row b p {} i
    require s!"{name}@{i}: result store lost its version" (base == some HairyCairoSpec.Math.Store.version)
    require s!"{name}@{i}: withheld result store covered without a receipt"
      (← row b p {rules := ["store"]} i false).isNone
    require s!"{name}@{i}: packet route did not restore the row under its receipt-bound version"
      ((← row b p {rules := ["store"]} i) == some (Composite.version (.store (0,0))))
    if (Composite.exact p d).isNone then
      require s!"{name}@{i}: layout domain did not resolve" (Composite.layoutRule p d).isSome
      opened := opened + 1
    restored := restored + 1
  return (restored,opened)

/-- Flip one declared flag of a type. -/
private def flag (p : V1.Sierra) (id k : Nat) : V1.Sierra :=
  {p with declared := p.declared.map fun (n,fs) => (n, if n == id then fs.modify k (!·) else fs)}

/-- Claim one more cell for a type. -/
private def widen (p : V1.Sierra) (id : Nat) : V1.Sierra :=
  {p with sizes := p.sizes.map fun (n,s) => (n, if n == id then {s with size := s.size + 1} else s)}

/-- Opaque operands of the named generic operation, covered only by the layout domain. -/
private def opaqueRows (b : Bundle) (name generic kind : String) (perm : Nat) : IO (Nat × Nat) := do
  let p := b.p
  let mut covered := 0
  let mut substituted := 0
  for i in [:p.stmts.size] do
    let some d := decl p i | continue
    let some id := operand p i | continue
    unless d.generic == generic && ((p.types.lookup id).map (·.generic)) == some kind do continue
    require s!"{name}@{i}: exact tree accepted an opaque operand" (Composite.exact p d).isNone
    require s!"{name}@{i}: layout domain refused" (Composite.layoutRule p d).isSome
    let base ← row b p {} i
    require s!"{name}@{i}: opaque packet not covered"
      (base == some (Composite.version (if generic == "store_temp" then .store (0,0) else .move .drop (0,0))))
    require s!"{name}@{i}: opaque packet covered without a receipt" (← row b p {} i false).isNone
    require s!"{name}@{i}: layout domain ignored the declared permission"
      (Composite.specialize (flag p id perm) d).isNone
    -- Granting a permission upstream's type rules withhold is refused as well:
    -- the declared vector must equal the recomputed one.
    for k in [0,1,2] do
      let granted := (p.declared.lookup id).bind (·[k]?) == some false
      if granted then
        require s!"{name}@{i}: layout domain accepted a falsely granted permission {k}"
          ((← row b (flag p id k) {} i).isNone && (Composite.permissions (flag p id k) id).isNone)
    for (why,q) in [("revoked permission",flag p id perm),("widened size",widen p id),
        ("empty permission table",{p with declared := []})] do
      require s!"{name}@{i}: layout domain accepted a {why}" (← row b q {} i).isNone
    -- The nominal source closure still applies: the same operation on
    -- another opaque type of the same width is refused at this statement.
    -- (Declaration-only independent rules, such as scalar stores, are not
    -- packet rows and are excluded as substitutes.)
    let some (.invoke _ args bs) := p.stmts[i]? | throw (IO.userError "lost invocation")
    for (lf',d') in p.libfuncs do
      let some id' := d'.args.head?.bind typeArg | continue
      unless d'.generic == generic && id' != id && p.typeSize id' == p.typeSize id &&
        (Composite.exact p d').isNone && (Composite.layoutRule p d').isSome &&
        (Coverage.classify p d' (implCtx b.m b.c b.t i)).isNone do continue
      let q := {p with stmts := p.stmts.set! i (.invoke lf' args bs)}
      require s!"{name}@{i}: {generic} on another same-width type accepted" (← row b q {} i).isNone
      substituted := substituted + 1
    covered := covered + 1
  return (covered,substituted)

def main (argv : List String) : IO Unit := do
  let [corpus,work] := argv | throw (IO.userError "expected corpus and scratch folders")
  let open_ := fun (name : String) =>
    bundle (System.FilePath.mk corpus / name) (System.FilePath.mk work / name)
  let mut restored := 0
  let mut opened := 0
  for name in ["felt_div","recursion_fib"] do
    let (n,k) ← results (← open_ name) name
    require s!"{name}: no result store" (n > 0)
    restored := restored + n
    opened := opened + k
  IO.println s!"held-out result stores restored by the packet route: {restored} ({opened} via the layout domain)"
  let (n,k) ← opaqueRows (← open_ "erc20_allowance") "erc20_allowance" "store_temp" "Felt252Dict" 0
  require "erc20_allowance: no opaque dictionary store" (n > 0)
  IO.println s!"opaque Felt252Dict stores covered only by the layout domain: {n} ({k} substitutions refused)"
  let (n,k) ← opaqueRows (← open_ "dict_felt") "dict_felt" "drop" "Uninitialized" 1
  require "dict_felt: no opaque local drop" (n > 0 && k > 0)
  IO.println s!"opaque Uninitialized drops covered only by the layout domain: {n} ({k} substitutions refused)"
