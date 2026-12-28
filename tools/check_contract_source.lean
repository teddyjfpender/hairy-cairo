import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoSpec.Contract.Entry
import HairyCairoSpec.Contract.Rewrite
import Lean.Data.Json

/-! Run the entry points of a contract as its source says, next to finished runs of the compiled class on the testing
host of cairo-lang-runner 2.22.0. `tools/check_contract_source.py` writes the job. This is a comparison and no proof.

The storage is our own map. It lives from one call to the next, and a panic drops the changes. Only the answer to other
system calls, such as the caller, and a system call that failed are taken from the recorded run. -/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Contract
open Lean (Json)

/-! ## The Pedersen hash

The specification leaves the hash open. The comparison needs its values, so it is computed here on the Stark curve.
The addresses in the recorded runs check it. -/

/-- The inverse modulo the prime, by the extended Euclidean algorithm. -/
private partial def inverse (a : Nat) : Nat :=
  let rec go (r r' : Nat) (s s' : Int) : Int := if r' = 0 then s else go r' (r % r') s' (s - (r / r' : Nat) * s')
  (go a PRIME 1 0 % (PRIME : Int)).toNat

/-- The sum of two points of the curve `y² = x³ + x + β` that are not inverse to each other. -/
private def plus : Nat × Nat → Nat × Nat → Nat × Nat := fun (x, y) (u, v) =>
  let slope := if x = u then (3 * x * x + 1) * inverse (2 * y % PRIME) % PRIME
    else (v + PRIME - y) * inverse ((u + PRIME - x) % PRIME) % PRIME
  let z := (slope * slope + 2 * PRIME - x - u) % PRIME
  (z, (slope * (x + PRIME - z) + PRIME - y) % PRIME)

/-- Adds `n` times a point. -/
private def scaled (n : Nat) (point start : Nat × Nat) : Nat × Nat := Id.run do
  let mut (sum, power, n) := (start, point, n)
  while n != 0 do
    if n % 2 = 1 then sum := plus sum power
    power := plus power power
    n := n / 2
  return sum

/-- The points of the hash: the shift, and two for each word, for its low 248 bits and the rest. -/
private def points : List (Nat × Nat) := [
  (2089986280348253421170679821480865132823066470938446095505822317253594081284,
    1713931329540660377023406109199410414810705867260802078187082345529207694986),
  (996781205833008774514500082376783249102396023663454813447423147977397232763,
    1668503676786377725805489344771023921079126552019160156920634619255970485781),
  (2251563274489750535117886426533222435294046428347329203627021249169616184184,
    1798716007562728905295480679789526322175868328062420237419143593021674992973),
  (2138414695194151160943305727036575959195309218611738193261179310511854807447,
    113410276730064486255102093846540133784865286929052426931474106396135072156),
  (2379962749567351885752724891227938183011949129833673362440656643086021394946,
    776496453633298175483985398648758586525933812536653089401905292063708816422)]

/-- The Pedersen hash of two words. -/
private def pedersen : Hash := fun a b =>
  let parts := [a.val % 2 ^ 248, a.val / 2 ^ 248, b.val % 2 ^ 248, b.val / 2 ^ 248]
  Felt.ofNat' ((points.drop 1).zip parts |>.foldl (fun sum (p, n) => scaled n p sum) (points.headD (0, 0))).1

/-! ## Runs -/

private def felt (j : Json) : Except String Felt := do
  let some n := (← j.getStr?).toNat? | throw "expected a decimal string"
  unless n < PRIME do throw "word outside the field"
  return Felt.ofNat' n

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def key {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String α := do
  f (← j.getObjVal? k)

/-- One system call of a recorded run: its name, its arguments and its answer. -/
private def seen (j : Json) : Except String (String × List (List Felt) × Answer) := do
  let #[name, _, args, _, flag, data] ← j.getArr? | throw "a system call has six fields"
  let answer ← match ← flag.getStr? with
    | "done" => .done <$> list (list felt) data
    | "failed" => .failed <$> list felt data
    | other => throw s!"unknown answer {other}"
  return (← name.getStr?, ← list (list felt) args, answer)

/-- The storage, and the recorded calls that are left. -/
private abbrev State := List (List Felt × Felt) × List (String × List (List Felt) × Answer)

private def host : Host State := fun (cells, rest) op args =>
  let next := rest.drop 1
  match rest.head? with
  | none => (.garbled, (cells, []))
  | some (_, _, .failed why) => (.failed why, (cells, next))
  | some (_, _, answer) => match op.name, args with
    | "StorageRead", [[d], [a]] => (.done [[(cells.lookup [d, a]).getD 0]], (cells, next))
    | "StorageWrite", [[d], [a], [v]] => (.done [], (([d, a], v) :: cells, next))
    | _, _ => (answer, (cells, next))

/-- One call: the entry point, the calldata, the gas, the withdrawal of the wrapper and the recorded run. Gives the
new storage and whether the call was compared. -/
private def step (P : Cairo.Program) (entries : List Elab.Entry) (cells : List (List Felt × Felt)) (j : Json) :
    Except String (List (List Felt × Felt) × Bool) := do
  let name ← key (·.getStr?) j "name"
  let some e := entries.find? (·.name == name) | throw s!"{name}: no such entry point"
  let calls ← key (list seen) j "calls"
  let .ok a := e.act
    | -- The reader does not know this entry point. Its writes are taken from the run, unless it panicked, and nothing is compared.
      if (← key (·.getStr?) j "ending") != "returned" then return (cells, false)
      return ((calls.filterMap fun | ("StorageWrite", [d, a, [v]], .done _) => some (d ++ a, v) | _ => none).reverse ++ cells, false)
  let data ← key (list felt) j "data"
  let recorded ← match ← key (·.getStr?) j "ending" with
    | "returned" => pure (Final.returned data)
    | "panicked" => pure (Final.panicked data)
    | other => throw s!"unknown ending {other}"
  let gas ← key (·.getNat?) j "gas"
  if gas < Starknet.entryCost + (← key (·.getNat?) j "price") then
    unless calls.isEmpty && recorded == .panicked [Starknet.text "Out of gas"] do throw s!"{name}: expected to run out of gas"
    return (cells, true)
  let some (t, r, after, _) := a.run pedersen P 10000 host [] (← key (list felt) j "calldata") (cells, calls)
    | throw s!"{name}: the evaluator has no result"
  let ours := t.map fun x => (x.request.selector, x.request.args, x.response.answer)
  let theirs := calls.map fun (n, x, y) => (Starknet.text n, x, y)
  unless ours == theirs do throw s!"{name}: other system calls"
  unless r == recorded do throw s!"{name}: another ending: {repr r}"
  return (match r with | .returned _ => after | .panicked _ => cells, true)

/-- Modules with their files. -/
private def modules : List String → IO (List (List String × ByteArray))
  | m :: file :: rest => return (m.splitOn "::", ← IO.FS.readBinFile file) :: (← modules rest)
  | [] => return []
  | _ => throw (.userError "a module without a file")

/-- The arguments are a file with sequences of calls, the contract, and its files with their modules. Prints how many
calls agree. -/
def main (args : List String) : IO UInt32 := do
  let job :: contract :: files := args | throw (.userError "usage: JOB CONTRACT MODULE FILE..")
  let .ok k := readSource HairyCairoChecker.Keccak.starknet (some contract) (← modules files)
    | throw (.userError "the source is refused")
  let text ← IO.FS.readFile job
  let sequences ← IO.ofExcept do (← Json.parse text).getArr?
  let mut agreed := 0
  for sequence in sequences do
    let mut cells := []
    for call in ← IO.ofExcept sequence.getArr? do
      match step k.program k.entries cells call with
      | .ok (after, compared) => cells := after; if compared then agreed := agreed + 1
      | .error why => IO.eprintln s!"call {agreed}: {why}"; return 1
  IO.println agreed
  return 0
