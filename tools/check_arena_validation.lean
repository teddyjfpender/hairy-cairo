import HairyCairoSpec.Refine.ArenaLog
import Lean.Data.Json

/-! Tie `arenaCheck` and `arenaInit` to the header upstream emits.

The input is the assembled executable that `hc-oracle executable` wrote with
upstream's own `RunnableBuilder`. The header must contain the words of
`arenaCheck k` exactly once, for the one `k` at which `[ap - k]` is the cell
where the entry function's signature puts the returned arena pointer (the
header pushes a cell before the check if the function can panic), and the words of `arenaInit` once,
before the call. Every other header instruction is an assertion or `ap +=`,
except the one call and the final `ret`, so a run that returns from the entry
function reaches the check at its first word and has to leave it at its end. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine.WriteOnce

private def require (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def word (j : Lean.Json) : Except String Int := do
  let s ← j.getStr?
  let some i := s.toInt? | throw s!"bad word {s}"
  return i

/-- Every position of `part` in `whole`. -/
private def positions (part whole : List Int) : List Nat :=
  (List.range (whole.length + 1 - part.length)).filter fun i => (whole.drop i).take part.length == part

/-- The checks `arenaCheck k` in the header, as `(k, position)`. -/
private def checks (header : List Int) : List (Nat × Nat) :=
  (List.range 256).flatMap fun k : Nat => (positions (wordsOf (arenaCheck k)) header).map fun at' => (k, at')

private inductive Kind where
  | straight | call | ret | other
  deriving BEq

private def kind (w : Int) : Kind :=
  match decode w.toNat with
  | none => .other
  | some i =>
    if i.opcodeExtension != .stone then .other
    else match i.opcode, i.pcUpdate with
      | .assertEq, .regular => .straight
      | .nop, .regular => .straight
      | .call, .jumpRel => .call
      | .ret, .jump => .ret
      | _, _ => .other

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an executable")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let words ← IO.ofExcept ((← IO.ofExcept (json.getObjValAs? (Array Lean.Json) "bytecode")).toList.mapM word)
  let rows ← IO.ofExcept (json.getObjValAs? (Array Lean.Json) "header")
  let rows ← IO.ofExcept (rows.toList.mapM fun r => do
    return (← r.getObjValAs? Nat "pc", ← r.getObjValAs? Nat "size"))
  let some (pc, size) := rows.getLast? | throw (IO.userError "empty header")
  let header := words.take (pc + size)
  let arena ← IO.ofExcept (json.getObjValAs? Nat "arena")
  let [(k, at')] := checks header | throw (IO.userError "the header has no single arena check")
  require ((arenaCheck k).all Instr.valid) "the check has an invalid offset"
  let [start] := positions (wordsOf arenaInit) header | throw (IO.userError "the header has no single first record")
  let stop := at' + codeSize (arenaCheck k)
  let outside := rows.filter fun (pc, _) => pc < at' || stop ≤ pc
  let kinds := outside.map fun (pc, _) => (pc, kind (header.getD pc 0))
  let [call] := (kinds.filter (·.2 == .call)).map Prod.fst | throw (IO.userError "the header has no single call")
  let pushed := (rows.filter fun (pc, _) => call < pc && pc < at').countP fun (pc, _) =>
    (decode (header.getD pc 0).toNat).any (·.apUpdate == .add1)
  let fixed := rows.all fun (pc, _) => pc ≤ call || at' ≤ pc ||
    (decode (header.getD pc 0).toNat).any fun i => i.apUpdate == .add1 || i.apUpdate == .regular
  require (fixed && k == arena + pushed) "the check reads another cell than the returned arena pointer"
  require (start + codeSize arenaInit ≤ call && call < at') "the call is not between the record and the check"
  require (kinds.getLast?.map Prod.snd == some .ret && stop ≤ pc) "the header does not end in ret"
  require (kinds.dropLast.all fun (pc, x) => x == .straight || pc == call) "the header has another jump"
  require (header.length ≤ call + (header.getD (call + 1) 0).toNat) "the call does not leave the header"
  -- Any other word at any place of the check must be noticed.
  for i in List.range (stop - at') do
    require (checks (header.set (at' + i) (header.getD (at' + i) 0 + 1))).isEmpty s!"accepted a changed word {i}"
  IO.println s!"arena check at word {at'} of the header, arena pointer in [ap - {k}]"
