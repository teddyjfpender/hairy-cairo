import HairyCairoChecker.Source.Equality
import Lean.Data.Json

/-!
Executable controls and negative proof obligations for the source assurance contract.
Run from checker/ with lake env lean -DwarningAsError=true ../tools/check_source_contract.lean.
The examples below use typed calls. They do not establish a parse or resolution theorem.
-/

open HairyCairoSpec.Source HairyCairoSpec.Source.Equality
open HairyCairoChecker.Source HairyCairoChecker.Source.Equality

namespace SourceControls

-- A book is identified by its ID. Edition is intentionally ignored by the user method.
private def books : Shape := .pair .nat .nat

private def byId : Method books :=
  .user fun x y => Nat.beq x.1 y.1

private def sameId : Call :=
  ⟨books, .snapshot byId, ((7, 1) : Nat × Nat), ((7, 2) : Nat × Nat)⟩

private def structural : Call :=
  { sameId with method := .snapshot (.pair .nat .nat) }

-- Replacing the source-side method changes the answer. This is why the requested
-- method must be independently bound before running the comparison validator.
example : sameId.result = true := by rfl
example : structural.result = false := by rfl
example (v : Bool) : check sameId v = false :=
  validator.reject_illegal (a := sameId) (fun h => h) v ()

private def hidden : Call :=
  ⟨.optional books, .optional (.snapshot byId), none, none⟩

private def skipped : Call :=
  ⟨.pair .boolean books, .pair .boolean byId,
    (false, ((7, 1) : Nat × Nat)), (true, ((7, 2) : Nat × Nat))⟩

private def supported : Call :=
  ⟨.optional books, .optional (.snapshot (.pair .nat .nat)),
    some ((7, 1) : Nat × Nat), some ((7, 1) : Nat × Nat)⟩

-- A second checked pass. Reusing the same intermediate value is essential.
private def copyBit : Validator (literal Unit Bool) (literal Unit Bool) Unit where
  check a b _ := decide (a = b)
  sound := by
    intro a b _ h
    have eq : a = b := of_decide_eq_true h
    subst b
    exact fold_iff.mpr
      ⟨⟨⟨()⟩, trivial, fun _ => ⟨a, rfl⟩, fun _ => nofun⟩, fun _ _ run => run⟩

private def chain := validator.compose copyBit

example : chain.Covers (fun e => e.method.Eligible) := by
  have allBits : copyBit.Covers (fun _ => True) := by
    intro b _
    exact ⟨b, (), by simp [copyBit]⟩
  exact covers.compose allBits (fun _ _ _ _ _ => trivial)

-- A minimal external representation with a specified format. Only a single
-- bit is legal. The external semantics is stated independently of the reader.
private def packet : Semantics (List Bool) Unit Bool where
  admissible p := ∃ b, p = [b]
  possible p _ b := p = [b]
  honest p _ out := ∃ b, p = [b] ∧ out = some b
  honest_possible := by
    rintro _ _ _ ⟨_, rfl, h⟩
    rw [Option.some.inj h]

private def single : List Bool → Option Bool
  | [b] => some b
  | _ => none

private theorem single_spec {p : List Bool} {b : Bool} (h : single p = some b) :
    p = [b] := by
  match p with
  | [] | _ :: _ :: _ => contradiction
  | [_] => simp [single] at h; rw [h]

private def boundary : Boundary packet (literal Unit Bool) (literal Unit Bool) packet where
  readSource := single
  readArtifact := single
  elaborate := by
    intro p b read _
    obtain rfl := single_spec read
    refine fold_iff.mpr ⟨⟨⟨()⟩, ⟨b, rfl⟩, fun _ => ⟨b, b, rfl, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨_, _, impossible⟩
      contradiction
    · intro _ _ same
      exact (List.cons.inj same).1.symm
  execute := by
    intro p b read defined
    obtain rfl := single_spec read
    refine ⟨defined, ⟨b, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨_, _, impossible⟩
      contradiction
    · intro _ _ same
      exact (List.cons.inj same).1.symm
    · intro _ o same
      exact ⟨b, rfl, congrArg some same⟩

private def publish := (copyBit.bindEndpoints boundary).authorize

#guard publish [true] [true] () == some [true]
#guard publish [false] [false] () == some [false]
#guard publish [true] [false] () == none
#guard publish [] [true] () == none
#guard publish [false] [] () == none
#guard publish [true, false] [true] () == none
#guard publish [true] [true, false] () == none

-- Non-vacuity. A total source with different results on different inputs cannot
-- be replaced by any literal. An empty input type cannot make a program defined.
private def identityInput : Semantics Unit Bool Bool where
  admissible _ := True
  possible _ i o := o = i
  honest _ i out := out = some i
  honest_possible h := Option.some.inj h

example (v : Bool) : ¬ Preserves identityInput (literal Bool Bool) () v :=
  no_fold_of_difference (i := true) (j := false) (x := true) (y := false)
    rfl rfl (by decide) v

example (v : Bool) : ¬ Defined (literal Empty Bool) v := by
  intro h
  obtain ⟨impossible⟩ := h.inhabited
  exact impossible.elim

-- A stuck path cannot be concealed by a different path that returns correctly.
private def sometimesStuck : Semantics Bool Unit Bool where
  admissible _ := True
  possible b _ o := o = b
  honest b _ out := out = some b ∨ out = none
  honest_possible h := Option.some.inj (h.resolve_right (by nofun))

example (v : Bool) : ¬ Preserves (literal Unit Bool) sometimesStuck v v :=
  fun h => h.safe () (.inr rfl)

-- An implementation that never returns would satisfy backward inclusion alone.
private def silent : Semantics Bool Unit Bool where
  admissible _ := True
  possible _ _ _ := False
  honest _ _ _ := False
  honest_possible h := h

example (v : Bool) : ¬ Preserves (literal Unit Bool) silent v v :=
  fun h => h.realize () v rfl

-- A second possible witness returning the wrong bit must also prevent admission.
private def ambiguous : Semantics Bool Unit Bool where
  admissible _ := True
  possible _ _ _ := True
  honest b _ out := out = some b
  honest_possible _ := trivial

example : ¬ Preserves (literal Unit Bool) ambiguous true true :=
  fun h => Bool.false_ne_true (h.reflect () false trivial)

example {W : Type} (v : Validator (literal Unit Bool) ambiguous W) (w : W) :
    v.authorize true true w = none :=
  v.withhold (i := ()) (o := false) trivial Bool.false_ne_true w

#guard check supported true
#guard !(check supported false)
#guard check structural false
#guard !(check structural true)
#guard !(check sameId true)
#guard !(check sameId false)
#guard !(check hidden true)
#guard !(check hidden false)
#guard !(check skipped false)
#guard !(check skipped true)
#guard chain.check supported true (true, (), ())
#guard !(chain.check supported true (false, (), ()))
#guard !(chain.check supported false (true, (), ()))
#guard !(chain.check sameId true (true, (), ()))

-- This executable checks real compiler behavior on independently authored fixtures.
-- Its source-to-call mapping is a reviewed regression fixture, outside the proof.
private def invoke (cmd : String) (args : Array String) (hs : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd, args
    env := #[("HC_HS", some hs), ("HC_ORACLE", some "/nonexistent/hc-oracle"),
             ("HC_CORELIB", none), ("HC_SCARB_METADATA", none)] }

private def runValues (oracle hs : String) (output : System.FilePath) : IO (List String) := do
  let result ← invoke oracle #["run", output.toString] hs
  unless result.exitCode == 0 do
    throw (IO.userError s!"[OBL-SRC-RUN] {result.stderr}")
  let json ← IO.ofExcept (Lean.Json.parse result.stdout)
  let status ← IO.ofExcept (json.getObjValAs? String "status")
  unless status == "success" do
    throw (IO.userError s!"[OBL-SRC-RUN] expected normal return, got {status}")
  IO.ofExcept (json.getObjValAs? (List String) "values")

private def bit (b : Bool) : String := if b then "1" else "0"

private def staticRejection (upstream : Bool) (r : IO.Process.Output) : Bool :=
  let diagnostic := if upstream then r.stderr.contains "error[E2127]:"
    else r.stderr.contains "FE-SEM-1 (bytes " && r.stderr.contains ": E2127:"
  r.exitCode == 1 && diagnostic && r.stdout.isEmpty

private def probe (version oracle hs compiler label name : String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := s!"../conformance/probes/equality/{name}.cairo"
    let output := dir / "program.sierra.json"
    let upstream := label == "upstream"
    let args := if upstream then #["compile", file, "-o", output.toString]
      else #["compile-cairo", file, "-o", output.toString, "--frontend", "native",
             "--target-cairo", version]
    let r ← invoke compiler args hs
    let location := s!"{version} {label} {name}"
    if name == "constant" && version == "2.22.0" then
      -- A wrong reason, a successful compilation, and publication on error all fail.
      unless staticRejection upstream r && (← dir.readDir).isEmpty do
        throw (IO.userError s!"[OBL-SRC-STATIC] {location} expected E2127 and no output, got exit {r.exitCode} {r.stderr}")
      unless upstream do
        let original := "previously checked artifact"
        IO.FS.writeFile output original
        let retry ← invoke compiler args hs
        unless staticRejection false retry && (← IO.FS.readFile output) == original &&
            (← dir.readDir).size == 1 do
          throw (IO.userError s!"[OBL-SRC-STATIC] {location} failed to preserve prior output")
      return
    unless r.exitCode == 0 && (← output.pathExists) do
      throw (IO.userError s!"[OBL-SRC-RUN] {location} compile failed {r.stderr}")
    let values ← runValues oracle hs output
    -- The legacy observation is versioned separately. It cannot set the native answer.
    let expected ← match name with
      | "builtin" => pure ["1", "0", "1", "0"]
      | "runtime" | "declared" => pure [bit sameId.result, "0"]
      | "constant" =>
        let runtime := bit sameId.result
        if upstream then pure ["0", runtime] else pure [runtime, runtime]
      | _ => throw (IO.userError "[OBL-SRC-STATIC] unrecognized case")
    unless values == expected do
      throw (IO.userError s!"[OBL-SRC-VALUE] {location} expected {expected}, got {values}")

/-- Check every compiler independently. A failure in one must not conceal the other. -/
def runProbes (version oracle hs rust : String) : IO UInt32 := do
  let pin ← invoke oracle #["version"] hs
  unless ["2.19.6", "2.22.0"].contains version && pin.exitCode == 0 &&
      pin.stdout.trimAscii.toString == s!"cairo-lang {version}" do
    throw (IO.userError "[OBL-SRC-PROFILE] unsupported or mismatched reference")
  let mut failed := false
  let extra := if version == "2.22.0" then ["declared"] else []
  for name in ["builtin", "runtime", "constant"] ++ extra do
    for (label, binary) in [("upstream", oracle), ("Haskell", hs), ("Rust driver", rust)] do
      try
        probe version oracle hs binary label name
      catch err =>
        IO.eprintln err
        failed := true
  -- Keep the native static guard in the default test even on a checkout
  -- with only the legacy oracle. A rejection never invokes the VM.
  if version == "2.19.6" then
    for (label, binary) in [("Haskell", hs), ("Rust driver", rust)] do
      try
        probe "2.22.0" oracle hs binary label "constant"
      catch err =>
        IO.eprintln err
        failed := true
  if failed then return 1
  IO.println s!"{version} source equality controls passed across all three drivers"
  if version == "2.19.6" then
    IO.println "Historical upstream constant differs from runtime. Native outputs matched runtime."
    IO.println "Both native drivers also rejected the 2.22.0 case and preserved prior output."
  return 0

end SourceControls

def main (args : List String) : IO UInt32 := do
  let [version, oracle, hs, rust] := args
    | throw (IO.userError "expected TARGET_CAIRO ORACLE HC_HS HC")
  SourceControls.runProbes version oracle hs rust
