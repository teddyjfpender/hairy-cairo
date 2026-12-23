import HairyCairoChecker.Source.AddressCaller
import HairyCairoChecker.Source.CompiledAddresses
import HairyCairoChecker.Math.Coverage

/-! # Match the six address sites to their exact local mathematics

Both nominal cast checks and all four projections must have their
own specialized proof using the complete report of this translation.
The other local operations are covered under the same receipt.
-/

namespace HairyCairoChecker.Source.AddressChecks

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker.V1
open ProgramProof

/-- Original Sierra operation indices and corresponding nominal names. -/
def targets : List (Nat × String) :=
  [(0,"contract_address_try_from_felt252"),(2,"contract_address_to_felt252"),
   (11,"class_hash_try_from_felt252"),(13,"class_hash_to_felt252"),
   (23,"contract_address_to_felt252"),(25,"class_hash_to_felt252")]

/-- Six distinct direct calls, including the final nullary call. -/
def calls : List Nat := [33,37,41,45,49,50]

/-- All 63 original rows are covered locally or by a designated call. -/
def localProofs (rows : List Math.Coverage.Row) : Bool :=
  rows.length == 63 && (List.range rows.length).all fun i =>
    calls.contains i || rows[i]?.any Math.Coverage.Row.covered

variable {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

/-- Local evidence, signature, argument provenance and implementation
at one actual invocation under this complete kernel report. -/
def Site (receipt : Math.LocalStore.Checked p c t md) (e : Nat × String) : Prop :=
  ∃ lf args brs d, p.stmts[e.1]? = some (.invoke lf args brs) ∧
    p.libfuncs.lookup lf = some d ∧ d.generic = e.2 ∧
    let b : Math.LocalStore.Bound p (some ⟨c,t,e.1,args,brs⟩) :=
      ⟨⟨c,t,e.1,args,brs⟩,rfl,md,receipt⟩
    Math.Address.Evidence p d (implCtx md c t e.1) b

/-- The local version string is meaningful only when recovered from
the operation table at this same site. -/
def check (receipt : Math.LocalStore.Checked p c t md) (e : Nat × String) :
    Except String (PLift (Site receipt e)) := do
  match h : (Math.Coverage.rows p c t md (some receipt))[e.1]? with
  | some (.invoked lf name (some rules)) =>
    let ⟨pin⟩ ← verify (name = e.2 ∧
      name ∈ ["contract_address_try_from_felt252","class_hash_try_from_felt252",
        "contract_address_to_felt252","class_hash_to_felt252"] ∧
      rules = HairyCairoSpec.Math.Address.version) "nominal address rule"
    have site : Site receipt e := by
      obtain ⟨args,brs,d,inv,decl,op,_⟩ := Math.Coverage.supported h
      subst name
      obtain ⟨_,ck,same,ev⟩ | ⟨other,_⟩ := Math.Coverage.address_at inv decl pin.2.1 h
      case inr => exact absurd (pin.2.2.symm.trans other) (by decide)
      cases same
      exact ⟨lf,args,brs,d,inv,decl,pin.1,ev⟩
    return ⟨site⟩
  | _ => throw "missing address operation"

end HairyCairoChecker.Source.AddressChecks
