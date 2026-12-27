import HairyCairoSpec.Contract.Unit
import HairyCairoSpec.Contract.Parser

/-!
# Contracts from source bytes

`readContract` turns the bytes of a file, and of the files that it uses, into the entry points of one contract, or
refuses it with a reason. The tree of the parser is written back and compared with the tokens of the file, as in `Cairo/Reader.lean`,
so the parser is not trusted. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

/-- The characters of a file. The lexer knows only ASCII outside comments, and no byte of another character is a line
end. So each such byte can stand for itself: in a comment it has no meaning, and anywhere else the file is refused. -/
def letters (src : ByteArray) : List Char := src.data.toList.map fun b => Char.ofNat b.toNat

/-- The tree of a file and the number of its tokens. -/
def readFile (src : ByteArray) : Except Refusal (FileC × Nat) :=
  match tokenize (letters src) with
  | .error e => .error e
  | .ok ts =>
    match Parser.parse (ts.map mark) with
    | .error e => .error e
    | .ok f =>
      if f.toks = some (ts.map mark) then .ok (f, ts.length) else .error (.mismatch "the tree differs from the text")

/-- The trees of files. A refusal names the module. -/
def readFiles : List (List String × ByteArray) → Except Refusal (Elab.Project × Nat)
  | [] => .ok ([], 0)
  | (m, src) :: files =>
    match readFile src, readFiles files with
    | .ok (f, n), .ok (p, k) => .ok ((m, f) :: p, n + k)
    | .error (.unsupported why), _ => .error (.unsupported s!"module `{Elab.shown m}`: {why}")
    | .error e, _ | _, .error e => .error e

/-- **Reads a contract.** `hash` is the Starknet Keccak hash of a name, and `which` names the module. The first file has
the contract. Each file comes with the path of its module, and no two have the same one. -/
def readContract (hash : String → Nat) (which : Option String) (files : List (List String × ByteArray)) :
    Except Refusal Elab.Contract :=
  if (files.map (·.1)).Nodup then
    match readFiles files with
    | .error e => .error e
    | .ok (p, n) => Elab.contract hash p ((files.map (·.1)).headD []) which (4 * n + 8)
  else .error (.invalid "two files for one module")

/-- The text of a file is that of its tree. -/
theorem readFile_sound {src : ByteArray} {f : FileC} {n : Nat} (h : readFile src = .ok (f, n)) :
    ∃ ts, tokenize (letters src) = .ok ts ∧ f.toks = some (ts.map mark) := by
  unfold readFile at h
  split at h
  · cases h
  · next ts t =>
    split at h
    · cases h
    · split at h
      · next same => cases h; exact ⟨ts, t, same⟩
      · cases h

/-- `readFile_sound` for each file, in order. -/
theorem readFiles_sound : ∀ {files : List (List String × ByteArray)} {p : Elab.Project} {n : Nat},
    readFiles files = .ok (p, n) →
      files.length = p.length ∧ ∀ x ∈ files.zip p, x.1.1 = x.2.1 ∧ ∃ ts, tokenize (letters x.1.2) = .ok ts ∧
        x.2.2.toks = some (ts.map mark)
  | [], _, _, h => by cases h; exact ⟨rfl, nofun⟩
  | (m, src) :: files, _, _, h => by
    unfold readFiles at h
    split at h
    · next one rest =>
      cases h
      have ⟨same, all⟩ := readFiles_sound rest
      refine ⟨congrArg Nat.succ same, fun x h => ?_⟩
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨rfl, readFile_sound one⟩
      · exact all x h
    all_goals cases h

/-- **An accepted contract is that of trees whose texts are the files.** The parser does not occur here. -/
theorem readContract_sound {hash : String → Nat} {which : Option String} {files : List (List String × ByteArray)}
    {c : Elab.Contract} (h : readContract hash which files = .ok c) : ∃ (p : Elab.Project) (n : Nat),
      (files.map (·.1)).Nodup ∧
      files.length = p.length ∧ (∀ x ∈ files.zip p, x.1.1 = x.2.1 ∧ ∃ ts, tokenize (letters x.1.2) = .ok ts ∧
        x.2.2.toks = some (ts.map mark)) ∧
      Elab.contract hash p ((files.map (·.1)).headD []) which n = .ok c := by
  unfold readContract at h
  split at h
  · next distinct =>
    split at h
    · cases h
    · next p n read => exact ⟨p, _, distinct, (readFiles_sound read).1, (readFiles_sound read).2, h⟩
  · cases h

/-- No text has the spelling that stands for `self`. So marking keeps texts apart. -/
theorem mark_injective {a b : Token} (ha : a ≠ .word me) (hb : b ≠ .word me) (h : mark a = mark b) : a = b := by
  unfold mark at h
  split at h <;> split at h
  · rfl
  · exact absurd h.symm hb
  · exact absurd h ha
  · exact h

end HairyCairoSpec.Contract
