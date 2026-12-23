import HairyCairoSpec.Source.Policy

open HairyCairoSpec.Source.Closed

private def check (s : String) (correct wrong : List Bool) : IO Unit := do
  let .ok p := read s.toUTF8
    | throw (IO.userError "example outside the reader")
  unless p.result == correct && !Policy.strict.accept .cairo222 p correct correct &&
      !Policy.strict.accept .cairo222 p wrong wrong do
    throw (IO.userError "dispatch or policy scope changed")
  let .error e := admitSource .cairo222 s.toUTF8
    | throw (IO.userError "accepted non-constant user method")
  unless e.startsWith "OBL-SRC-STATIC: E2127" do throw (IO.userError e)

def main : IO Unit := do
  let raw ← IO.FS.readFile "../conformance/regressions/cairo-10394.cairo"
  let answer := [true,true,true,true,false,false]
  check raw answer [false,true,false,true,true,false]
  let [decl, _] := raw.splitOn "const SNAP_EQ" | throw (IO.userError "fixture changed")
  let mut count := 0
  for wrap in ["($,)", "Some($)", "Some((@$,))", "(Some(($,)),)", "@Some(@$)"] do
    let x := wrap.replace "$" "S { a: 1, b: 2 }"
    let y := wrap.replace "$" "S { a: 1, b: 3 }"
    for op in ["==", "!="] do
      let same := op == "=="
      let expr := x ++ " " ++ op ++ " " ++ y
      let body := "fn main() -> (bool,bool) { (C, " ++ expr ++ ") }"
      let program := decl ++ "const C: bool = " ++ expr ++ "; " ++ body
      check program [same,same] [!same,same]
      let runtime := decl ++ "fn main() -> bool { " ++ expr ++ " }"
      let .ok p := admitSource .cairo222 runtime.toUTF8
        | throw (IO.userError "runtime comparison rejected")
      unless p.result == [same] && Policy.strict.accept .cairo222 p [same] [same] &&
          !Policy.strict.accept .cairo222 p [!same] [!same] &&
          !Policy.strict.accept .cairo222 p [same] [!same] do
        throw (IO.userError "runtime comparison or policy scope changed")
      for bad in [program.replace y "S { a: 1, b: 3 }", program.replace x "None",
                  program.replace "lhs.a" "lhs.missing", program ++ " /"] do
        unless (read bad.toUTF8).toOption.isNone do throw (IO.userError "malformed input accepted")
      count := count + 1
  IO.println s!"Cairo #10394, {count} wrapper cases and {count*4} reader refusals checked"
