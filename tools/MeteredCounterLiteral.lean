import MeteredCounterElaborated

/-! Combine checked reductions without re-running conversion at the full file. -/
namespace MeteredCounter.Source.Literal
open HairyCairoSpec HairyCairoSpec.Contract
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

-- Rewrite with symbolic inputs first. This prevents the elaborator from
-- recomputing the full reader while matching a rewrite against literal bytes.
private theorem from_tree (hash : String → Nat) (src : ByteArray)
    (ts : List Cairo.Token) (file : FileC)
    (lex : Cairo.tokenize (letters src) = .ok ts)
    (parse : Contract.Parser.parse (ts.map mark) = .ok file)
    (print : file.toks = some (ts.map mark)) :
    readContract hash (some "counter_contract") (sourceFiles src) =
      (let path := ["cairo_level_tests", "contracts", "new_syntax_test_contract"]
       Contract.Elab.contract hash [(path, file)] path (some "counter_contract") (4 * ts.length + 8)) := by
  have readFile_eq : readFile src = .ok (file, ts.length) := by
    unfold readFile
    rw [lex]
    simp [parse, print]
  unfold sourceFiles readContract
  split
  · rw [readFiles, readFiles, readFile_eq]
    rfl
  · next h => simp at h

/-- This reduction includes decoding, lexing, parsing, round-trip printing
and elaboration. The lexer and parser equations certify both intermediate values. -/
theorem read_named (fallback : String → Nat) :
    readContract (named fallback) (some "counter_contract") (sourceFiles bytes) = .ok counter :=
  (from_tree (named fallback) bytes tokens tree lexed parsed printed).trans
    (actions fallback)

theorem read_exact {hash : String → Nat} (ok : Names hash) :
    readContract hash (some "counter_contract") (sourceFiles bytes) = .ok counter :=
  (congrArg (fun h => readContract h (some "counter_contract") (sourceFiles bytes))
    (named_eq ok)).trans (read_named hash)

private theorem accepted_of_read {src : ByteArray} (h : read src = .ok counter) : accepts src := by
  unfold accepts
  rw [h]
  rfl

theorem accepted (ok : Names HairyCairoChecker.Keccak.starknet) : accepts bytes :=
  accepted_of_read (src := bytes) (read_exact ok)

theorem reader : accepts bytes := accepted names

#print axioms reader
#print axioms read_named
#print axioms read_exact
#print axioms accepted
end MeteredCounter.Source.Literal
