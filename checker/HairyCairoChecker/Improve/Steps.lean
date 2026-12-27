import HairyCairoChecker.Improve.Outline

/-! # The steps of a contract, as outlines

Each definition is one step of a contract that the Cairo compiler wrote, as an `Outline`: read a parameter, read or write a
`u256`, compare, subtract and add with 128-bit halves. The theorem next to it says that it matches the step of the same name in
`HairyCairoSpec.Calls.Behaviour`, on whole numbers. No step is about one contract. With these a summary of an entry point is
a short proof.
-/

namespace HairyCairoChecker.Improve.Paths

open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Calls (Behaviour Runs low high)

/-! ## The system calls -/

/-- Ask who calls, and in which block and transaction. -/
def infoCall : SystemCall := ⟨"GetExecutionInfo", [], [1]⟩
/-- Read a storage cell. -/
def loadCall : SystemCall := ⟨"StorageRead", [1, 1], [1]⟩
/-- Write a storage cell. -/
def storeCall : SystemCall := ⟨"StorageWrite", [1, 1, 1], []⟩
/-- Emit an event. -/
def emitCall : SystemCall := ⟨"EmitEvent", [2, 2], []⟩

private theorem codes : codeOf "StorageRead" ≠ codeOf "GetExecutionInfo" ∧ codeOf "StorageWrite" ≠ codeOf "GetExecutionInfo" ∧
    codeOf "EmitEvent" ≠ codeOf "GetExecutionInfo" ∧ codeOf "StorageWrite" ≠ codeOf "StorageRead" ∧
    codeOf "EmitEvent" ≠ codeOf "StorageRead" ∧ codeOf "EmitEvent" ≠ codeOf "StorageWrite" := by decide +kernel

private theorem request_info : requestOf (Felt.ofInt infoCall.selector) [] = .info := by
  rw [show Felt.ofInt infoCall.selector = codeOf "GetExecutionInfo" from rfl]
  exact ite_eq_left ⟨rfl, rfl⟩

private theorem request_read {a : Felt} : requestOf (Felt.ofInt loadCall.selector) [[0], [a]] = .read a.val := by
  rw [show Felt.ofInt loadCall.selector = codeOf "StorageRead" from rfl, requestOf]
  simp [codes]

private theorem request_write {a v : Felt} :
    requestOf (Felt.ofInt storeCall.selector) [[0], [a], [v]] = .write a.val v.val := by
  rw [show Felt.ofInt storeCall.selector = codeOf "StorageWrite" from rfl, requestOf]
  simp [codes]

private theorem request_emit {keys data : List Felt} :
    requestOf (Felt.ofInt emitCall.selector) [keys, data] = .emit (wordsOf keys) (wordsOf data) := by
  rw [show Felt.ofInt emitCall.selector = codeOf "EmitEvent" from rfl]
  unfold requestOf
  rw [ite_eq_right fun h => codes.2.2.1 h.1, ite_eq_right codes.2.2.2.2.1, ite_eq_right codes.2.2.2.2.2,
    ite_eq_left rfl]

/-! ## Numbers -/

variable {C : Scene}

/-- The number with a name is this word. -/
structure IsWord (C : Scene) (n : Num) (w : Nat) : Prop where
  /-- It has this value. -/
  is : n.eval C = w
  /-- It is a field element. -/
  small : w < PRIME

/-- Two numbers with names are the halves of this `u256`. -/
structure IsAmount (C : Scene) (lo hi : Num) (n : Nat) : Prop where
  /-- The low half. -/
  low : lo.eval C = low n
  /-- The high half. -/
  high : hi.eval C = high n
  /-- It is a `u256`. -/
  small : n < 2 ^ 256

private theorem prime_large : 2 ^ 251 < PRIME := by decide
private theorem prime_is : PRIME = 2 ^ 251 + 17 * 2 ^ 192 + 1 := by decide

private theorem back {n : Num} {w : Nat} (h : IsWord C n w) : (Felt.ofNat' (n.eval C)).val = w := by
  rw [Felt.val_ofNat', h.is, Nat.mod_eq_of_lt h.small]

theorem IsAmount.low_word {lo hi : Num} {n : Nat} (h : IsAmount C lo hi n) : IsWord C lo (Calls.low n) :=
  ⟨h.low, by have := prime_large; simp only [Calls.low]; omega⟩

theorem IsAmount.high_word {lo hi : Num} {n : Nat} (h : IsAmount C lo hi n) : IsWord C hi (Calls.high n) :=
  ⟨h.high, by have := prime_large; have := h.small; simp only [Calls.high]; omega⟩

theorem IsWord.lit {n : Nat} (small : n < PRIME) : IsWord C (.lit n) n := ⟨rfl, small⟩

theorem IsWord.word {k : Nat} : IsWord C (.word k) (C.word k).val := ⟨rfl, Fin.isLt _⟩

theorem IsWord.told {k j i : Nat} : IsWord C (.told k j i) (C.told k j i).val := ⟨rfl, Fin.isLt _⟩

theorem IsWord.hash {x y : Num} {a b : Nat} (h : IsWord C x a) (h' : IsWord C y b) :
    IsWord C (.hash x y) ((hashes C.air).pedersen a b) := ⟨by simp only [Num.eval, h.is, h'.is]; rfl, Fin.isLt _⟩

theorem IsWord.base {x : Num} {a : Nat} (h : IsWord C x a) : IsWord C (.base x) (Calls.address a) := by
  have lt : a % (2 ^ 251 - 256) < PRIME := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact ⟨by simp only [Num.eval, h.is, Felt.val_ofNat', storageBound, Calls.address, Nat.mod_eq_of_lt lt], lt⟩

/-- The cell after this one. -/
def cellAfter (cell : Num) : Num := .add cell (.lit 1)

private theorem IsWord.after {cell : Num} {a : Nat} (h : IsWord C cell a) (room : a < 2 ^ 251) :
    IsWord C (cellAfter cell) (a + 1) := by
  have lt : a + 1 < PRIME := by have := prime_large; omega
  refine ⟨?_, lt⟩
  simp only [cellAfter, Num.eval, Felt.val_add, Felt.val_ofNat', h.is]
  rw [Nat.mod_eq_of_lt h.small, Nat.mod_eq_of_lt (show 1 < PRIME by decide), Nat.mod_eq_of_lt lt]

theorem address_room {a : Nat} : Calls.address a < 2 ^ 251 :=
  Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

/-! ## Answers -/

private theorem told_word {data : List (List Felt)} {k j i : Nat} (h : C.answers[k]? = some (.done data)) :
    Calls.told (data.map wordsOf) j i = (C.told k j i).val := by
  simp only [Calls.told, Scene.told, h, List.getElem?_map]
  cases data[j]? with
  | none => rfl
  | some v => simp only [Option.map_some, Option.bind_some, wordsOf, List.getElem?_map]; cases v[i]? <;> rfl

private theorem told_later {data : List (List Felt)} {k j i : Nat} (h : C.answers[k]? = some (.done data)) :
    Calls.told (data.map fun v => wordsOf (v.drop 2)) j i = (C.told k j (2 + i)).val := by
  simp only [Calls.told, Scene.told, h, List.getElem?_map]
  cases data[j]? with
  | none => rfl
  | some v => simp only [Option.map_some, Option.bind_some, wordsOf, List.getElem?_map, List.getElem?_drop]; cases v[2 + i]? <;> rfl

/-! ## Steps with one system call -/

/-- The caller is word 2 of the execution info. -/
theorem matches_caller {k : Nat} {next : Outline} {goOn : Calls.Word → Behaviour}
    (h : Matches C (k + 1) next (goOn (C.told k 0 2).val)) :
    Matches C k (.ask infoCall [] next) (.caller goOn) := by
  refine ⟨_, by rw [List.map_nil, request_info]; rfl, fun data answer at_ eq => ?_⟩
  rw [List.map_nil, request_info] at eq
  simp only [answerOf, ite_true, Option.some.injEq, Calls.Answer.done.injEq] at eq
  subst eq
  show Matches C (k + 1) next (goOn (Calls.told _ 0 0))
  rw [told_later at_]
  exact h

theorem matches_read {k : Nat} {cell : Num} {a : Nat} (at_ : IsWord C cell a) {next : Outline}
    {goOn : Calls.Word → Behaviour} (h : Matches C (k + 1) next (goOn (C.told k 0 0).val)) :
    Matches C k (.ask loadCall [[.lit 0], [cell]] next) (.read a goOn) := by
  have request : requestOf (Felt.ofInt loadCall.selector) ([[.lit 0], [cell]].map fun ns =>
      ns.map fun n => Felt.ofNat' (n.eval C)) = .read a := by
    simp only [List.map_cons, List.map_nil]
    rw [show Felt.ofNat' ((Num.lit 0).eval C) = 0 from rfl, request_read, back at_]
  refine ⟨_, by rw [request]; rfl, fun data answer at_ eq => ?_⟩
  rw [request] at eq
  simp only [answerOf, reduceCtorEq, ite_false, Option.some.injEq, Calls.Answer.done.injEq] at eq
  subst eq
  show Matches C (k + 1) next (goOn (Calls.told _ 0 0))
  rw [told_word at_]
  exact h

theorem matches_write {k : Nat} {cell value : Num} {a v : Nat} (at_ : IsWord C cell a) (is : IsWord C value v)
    {next : Outline} {goOn : Behaviour} (h : Matches C (k + 1) next goOn) :
    Matches C k (.ask storeCall [[.lit 0], [cell], [value]] next) (.write a v goOn) := by
  refine ⟨_, ?_, fun _ _ _ _ => h⟩
  simp only [List.map_cons, List.map_nil]
  rw [show Felt.ofNat' ((Num.lit 0).eval C) = 0 from rfl, request_write, back at_, back is]
  rfl

theorem matches_emit {k : Nat} {keys data : List Num} {ks ds : List Calls.Word} (at_ : C.words keys = ks)
    (is : C.words data = ds) {next : Outline} {goOn : Behaviour} (h : Matches C (k + 1) next goOn) :
    Matches C k (.ask emitCall [keys, data] next) (.emit ks ds goOn) := by
  refine ⟨_, ?_, fun _ _ _ _ => h⟩
  simp only [List.map_cons, List.map_nil]
  rw [request_emit, ← at_, ← is]
  rfl

theorem words_nil : C.words [] = [] := rfl

theorem words_cons {n : Num} {ns : List Num} {w : Nat} {ws : List Calls.Word} (h : IsWord C n w)
    (more : C.words ns = ws) : C.words (n :: ns) = w :: ws := by
  subst more
  simp only [Scene.words, wordsOf, List.map_cons, back h]

/-! ## Tests -/

/-- Go on if the fact is true, or else panic with this word. -/
def Outline.need (fact : Found) (word : Nat) (next : Outline) : Outline := .test fact next (.panics word)

private theorem matches_panic {k : Nat} {word : Nat} (small : word < PRIME) : Matches C k (.panics word) (.panic word) := by
  show Behaviour.panic word = _
  rw [Nat.mod_eq_of_lt small]; rfl

theorem matches_need {k : Nat} {f : Found} {word : Nat} (small : word < PRIME) {ok : Prop} [Decidable ok]
    (same : f.Holds C ↔ ok) {next : Outline} {goOn : Behaviour} (h : ok → Matches C k next goOn) :
    Matches C k (.need f word next) (.require ok word goOn) := by
  refine ⟨fun holds => ?_, fun fails => ?_⟩
  · rw [Behaviour.require, ite_eq_left (same.mp holds)]; exact h (same.mp holds)
  · rw [Behaviour.require, ite_eq_right fun yes => fails (same.mpr yes)]; exact matches_panic small

/-- A word is not zero. -/
theorem matches_nonzero {k : Nat} {n : Num} {w word : Nat} (is : IsWord C n w) (small : word < PRIME) {next : Outline}
    {goOn : Behaviour} (h : Matches C k next goOn) :
    Matches C k (.need (.ne n (.lit 0)) word next) (.require (w ≠ 0) word goOn) :=
  matches_need small (by simp only [Found.Holds, is.is, Num.eval]) fun _ => h

/-! ## The calldata -/

/-- Parameter `index` is word `j` of the calldata, below `limit`. -/
def Outline.param (index limit j : Nat) (next : Outline) : Outline :=
  .need (.more j) (Behaviour.badParam index) (.need (.lt (.word j) (.lit limit)) (Behaviour.badParam index) next)

/-- The calldata has `j` words. -/
def Outline.last (j : Nat) (next : Outline) : Outline := .need (.done j) Behaviour.tooLong next

variable {words : List Calls.Word}

private theorem done_iff (cd : C.Calldata words) {j : Nat} (le : j ≤ words.length) :
    (Found.done j).Holds C ↔ j = words.length := by
  have size := cd.size
  have small : words.length < PRIME := size ▸ Fin.isLt _
  have a := C.first.isLt
  have b := C.last.isLt
  rw [Felt.val_sub] at size
  simp only [Found.Holds, ← Fin.val_inj, Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]
  rcases Nat.lt_or_ge (C.first.val + j) PRIME with lt | ge
  · rw [Nat.mod_eq_of_lt lt]
    rcases Nat.lt_or_ge (PRIME - C.first.val + C.last.val) PRIME with lt' | ge'
    · rw [Nat.mod_eq_of_lt lt'] at size; omega
    · rw [Nat.mod_eq_sub_mod ge', Nat.mod_eq_of_lt (by omega)] at size; omega
  · rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_ge (PRIME - C.first.val + C.last.val) PRIME with lt' | ge'
    · rw [Nat.mod_eq_of_lt lt'] at size; omega
    · rw [Nat.mod_eq_sub_mod ge', Nat.mod_eq_of_lt (by omega)] at size; omega

private theorem bad_small {index : Nat} (few : index < 10) : Behaviour.badParam index < PRIME :=
  Nat.lt_of_le_of_lt (m := Behaviour.badParam 10) (Nat.add_le_add_left (Nat.le_of_lt few) _) (by decide)

theorem matches_param (cd : C.Calldata words) {k j index limit : Nat} (few : index < 10) (le : j ≤ words.length)
    {next : Outline} {goOn : Calls.Word → List Calls.Word → Behaviour}
    (h : j + 1 ≤ words.length → (C.word j).val < limit → Matches C k next (goOn (C.word j).val (words.drop (j + 1)))) :
    Matches C k (.param index limit j next) (.param index limit (words.drop j) goOn) := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp (cd.word j lt)
    rw [List.drop_eq_getElem_cons lt, is]
    refine ⟨fun _ => matches_need (ok := (C.word j).val < limit) (bad_small few) .rfl (h lt),
      fun fails => (fails fun done => ?_).elim⟩
    have := (done_iff cd le).mp done
    omega
  · rw [List.drop_length]
    exact ⟨fun more => (more ((done_iff cd le).mpr rfl)).elim, fun _ => matches_panic (bad_small few)⟩

theorem matches_last (cd : C.Calldata words) {k j : Nat} (le : j ≤ words.length) {next : Outline} {goOn : Behaviour}
    (h : Matches C k next goOn) : Matches C k (.last j next) (.lastParam (words.drop j) goOn) :=
  matches_need (by decide) ((done_iff cd le).trans (by rw [List.drop_eq_nil_iff]; omega)) fun _ => h

/-- Parameter `index` is a `u256` in the words `j` and `j + 1`. -/
def Outline.amountParam (index j : Nat) (next : Outline) : Outline :=
  .param index (2 ^ 128) j (.param index (2 ^ 128) (j + 1) next)

private theorem halves {lo hi : Nat} (h : lo < 2 ^ 128) : low (lo + 2 ^ 128 * hi) = lo ∧ high (lo + 2 ^ 128 * hi) = hi := by
  simp only [low, high]; omega

private theorem IsAmount.of_halves {lo hi : Num} {a b : Nat} (h : lo.eval C = a) (h' : hi.eval C = b) (small : a < 2 ^ 128)
    (small' : b < 2 ^ 128) : IsAmount C lo hi (a + 2 ^ 128 * b) :=
  ⟨h.trans (halves small).1.symm, h'.trans (halves small).2.symm, by omega⟩

theorem matches_amountParam (cd : C.Calldata words) {k j index : Nat} (few : index < 10) (le : j ≤ words.length)
    {next : Outline} {goOn : Nat → List Calls.Word → Behaviour}
    (h : ∀ n, j + 2 ≤ words.length → IsAmount C (.word j) (.word (j + 1)) n →
      Matches C k next (goOn n (words.drop (j + 2)))) :
    Matches C k (.amountParam index j next) (.amountParam index (words.drop j) goOn) :=
  matches_param cd few le fun le' small => matches_param cd few le' fun le'' small' =>
    h _ le'' (.of_halves rfl rfl small small')

/-! ## Storage with `u256` values -/

/-- Read a `u128` as answer `k`. -/
def Outline.readHalf (k : Nat) (cell : Num) (next : Outline) : Outline :=
  .ask loadCall [[.lit 0], [cell]] (.need (.lt (.told k 0 0) (.lit wordBound)) Behaviour.notSmall next)

/-- Read a `u256` as the answers `k` and `k + 1`. -/
def Outline.readAmount (k : Nat) (cell : Num) (next : Outline) : Outline :=
  .readHalf k cell (.readHalf (k + 1) (cellAfter cell) next)

/-- Write these halves. -/
def Outline.writeAmount (cell lo hi : Num) (next : Outline) : Outline :=
  .ask storeCall [[.lit 0], [cell], [lo]] (.ask storeCall [[.lit 0], [cellAfter cell], [hi]] next)

theorem matches_readHalf {k : Nat} {cell : Num} {a : Nat} (at_ : IsWord C cell a) {next : Outline} {goOn : Nat → Behaviour}
    (h : (C.told k 0 0).val < 2 ^ 128 → Matches C (k + 1) next (goOn (C.told k 0 0).val)) :
    Matches C k (.readHalf k cell next) (.readHalf a goOn) :=
  matches_read (goOn := fun w => .require (w < 2 ^ 128) Behaviour.notSmall (goOn w)) at_
    (matches_need (ok := (C.told k 0 0).val < 2 ^ 128) (by decide) .rfl h)

theorem matches_readAmount {k : Nat} {cell : Num} {a : Nat} (at_ : IsWord C cell a) (room : a < 2 ^ 251) {next : Outline}
    {goOn : Nat → Behaviour}
    (h : ∀ n, IsAmount C (.told k 0 0) (.told (k + 1) 0 0) n → Matches C (k + 2) next (goOn n)) :
    Matches C k (.readAmount k cell next) (.readAmount a goOn) :=
  matches_readHalf (goOn := fun lo => .readHalf (a + 1) fun hi => goOn (lo + 2 ^ 128 * hi)) at_ fun small =>
    matches_readHalf (goOn := fun _ => goOn _) (at_.after room) fun small' => h _ (.of_halves rfl rfl small small')

theorem matches_writeAmount {k : Nat} {cell lo hi : Num} {a : Nat} {n : Nat} (at_ : IsWord C cell a)
    (room : a < 2 ^ 251) (is : IsAmount C lo hi n) {next : Outline} {goOn : Behaviour} (h : Matches C (k + 2) next goOn) :
    Matches C k (.writeAmount cell lo hi next) (.writeAmount a n goOn) :=
  matches_write at_ is.low_word (matches_write (at_.after room) is.high_word h)

/-! ## Arithmetic with halves -/

/-- `'u256_sub Overflow'`, which nobody sees after `Outline.subtract` has compared. -/
def subOverflow : Nat := 0x753235365f737562204f766572666c6f77

/-- Compare `(b0, b1) ≤ (a0, a1)`, or else panic with `word`. Then subtract. `next` gets the halves of the difference. -/
def Outline.subtract (a0 a1 b0 b1 : Num) (word : Nat) (next : Num → Num → Outline) : Outline :=
  let same := next (.subWord a0 b0) (.subWord a1 b1)
  .need (.le b1 a1) word <|
  .test (.eq a1 b1) (.need (.le b0 a0) word same) <|
  .test (.le b0 a0) same <|
  .test (.eq (.subWord a1 b1) (.lit 0)) (.panics subOverflow) (next (.subWord a0 b0) (.sub (.subWord a1 b1) (.lit 1)))

theorem matches_subtract {k : Nat} {a0 a1 b0 b1 : Num} {a b : Nat} (is : IsAmount C a0 a1 a) (is' : IsAmount C b0 b1 b)
    {word : Nat} (small : word < PRIME) {next : Num → Num → Outline} {goOn : Behaviour}
    (h : b ≤ a → ∀ lo hi, IsAmount C lo hi (a - b) → Matches C k (next lo hi) goOn) :
    Matches C k (.subtract a0 a1 b0 b1 word next) (.require (b ≤ a) word goOn) := by
  have p := prime_is
  obtain ⟨l, r, m⟩ := is
  obtain ⟨l', r', m'⟩ := is'
  have poor (no : ¬ b ≤ a) : Matches C k (.panics word) (.require (b ≤ a) word goOn) := by
    rw [Behaviour.require, ite_eq_right no]; exact matches_panic small
  have rich (yes : b ≤ a) {lo hi : Num} (is : IsAmount C lo hi (a - b)) :
      Matches C k (next lo hi) (.require (b ≤ a) word goOn) := by
    rw [Behaviour.require, ite_eq_left yes]; exact h yes lo hi is
  simp only [low, high] at l r l' r'
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h2 => ⟨fun h3 => ?_, fun h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩,
    fun h1 => ?_⟩ <;> simp only [Found.Holds, r, r'] at h1 <;> try simp only [Found.Holds, r, r'] at h2
  all_goals try simp only [Found.Holds, l, l'] at h3
  all_goals try simp only [Found.Holds, Num.eval, wordBound, r, r'] at h4
  · have yes : b ≤ a := by omega
    exact rich yes ⟨by simp only [Num.eval, wordBound, l, l', low]; omega,
      by simp only [Num.eval, wordBound, r, r', high]; omega, by omega⟩
  · exact poor (by omega)
  · have yes : b ≤ a := by omega
    exact rich yes ⟨by simp only [Num.eval, wordBound, l, l', low]; omega,
      by simp only [Num.eval, wordBound, r, r', high]; omega, by omega⟩
  · omega
  · have yes : b ≤ a := by omega
    refine rich yes ⟨by simp only [Num.eval, wordBound, l, l', low]; omega, ?_, by omega⟩
    simp only [Num.eval, wordBound, r, r', high, Felt.val_sub, Felt.val_ofNat', p]; omega
  · exact poor (by omega)

/-- Add, or panic with `word` if the sum is no `u256`. `next` gets the halves of the sum. -/
def Outline.add (a0 a1 b0 b1 : Num) (word : Nat) (next : Num → Num → Outline) : Outline :=
  .need (.fits a1 b1) word <|
  .test (.fits a0 b0) (next (.addWord a0 b0) (.addWord a1 b1)) <|
  .test (.eq (.addWord a1 b1) (.lit (wordBound - 1))) (.panics word)
    (next (.addWord a0 b0) (.add (.addWord a1 b1) (.lit 1)))

theorem matches_add {k : Nat} {a0 a1 b0 b1 : Num} {a b : Nat} (is : IsAmount C a0 a1 a) (is' : IsAmount C b0 b1 b)
    {word : Nat} (small : word < PRIME) {next : Num → Num → Outline} {goOn : Behaviour}
    (h : a + b < 2 ^ 256 → ∀ lo hi, IsAmount C lo hi (a + b) → Matches C k (next lo hi) goOn) :
    Matches C k (.add a0 a1 b0 b1 word next) (.require (a + b < 2 ^ 256) word goOn) := by
  have p := prime_is
  obtain ⟨l, r, m⟩ := is
  obtain ⟨l', r', m'⟩ := is'
  have full (no : ¬ a + b < 2 ^ 256) : Matches C k (.panics word) (.require (a + b < 2 ^ 256) word goOn) := by
    rw [Behaviour.require, ite_eq_right no]; exact matches_panic small
  have room (yes : a + b < 2 ^ 256) {lo hi : Num} (is : IsAmount C lo hi (a + b)) :
      Matches C k (next lo hi) (.require (a + b < 2 ^ 256) word goOn) := by
    rw [Behaviour.require, ite_eq_left yes]; exact h yes lo hi is
  have lo_ : (Num.addWord a0 b0).eval C = low (a + b) := by
    simp only [Num.eval, wordBound, l, l', low]; omega
  simp only [low, high] at l r l' r'
  refine ⟨fun h1 => ⟨fun h2 => ?_, fun h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩, fun h1 => ?_⟩ <;>
    simp only [Found.Holds, wordBound, r, r'] at h1
  · simp only [Found.Holds, wordBound, l, l'] at h2
    exact room (by omega) ⟨lo_, by simp only [Num.eval, wordBound, r, r', high]; omega, by omega⟩
  · simp only [Found.Holds, Num.eval, wordBound, l, l', r, r'] at h2 h3
    exact full (by omega)
  · simp only [Found.Holds, Num.eval, wordBound, l, l', r, r'] at h2 h3
    refine room (by omega) ⟨lo_, ?_, by omega⟩
    simp only [Num.eval, wordBound, r, r', high, Felt.val_add, Felt.val_ofNat', p]; omega
  · exact full (by omega)

/-- Is it the largest `u256`? -/
def Outline.isMax (a0 a1 : Num) (yes no : Outline) : Outline :=
  .test (.eq a0 (.lit (wordBound - 1))) (.test (.eq a1 (.lit (wordBound - 1))) yes no) no

theorem matches_isMax {k : Nat} {a0 a1 : Num} {a : Nat} (is : IsAmount C a0 a1 a) {yes no : Outline} {b b' : Behaviour}
    (h : Matches C k yes b) (h' : Matches C k no b') :
    Matches C k (.isMax a0 a1 yes no) (if a = 2 ^ 256 - 1 then b else b') := by
  obtain ⟨l, r, m⟩ := is
  simp only [low, high] at l r
  refine ⟨fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun h1 => ?_⟩ <;>
    simp only [Found.Holds, Num.eval, wordBound, l] at h1 <;> try simp only [Found.Holds, Num.eval, wordBound, r] at h2
  · rw [ite_eq_left (by omega)]; exact h
  · rw [ite_eq_right (by omega)]; exact h'
  · rw [ite_eq_right (by omega)]; exact h'

end HairyCairoChecker.Improve.Paths
