import HairyCairoSpec.Verify.FalconFixed
import HairyCairoSpec.Verify.FalconLane

/-! # Public SHAKE challenge framing and rejection sampling

This file compares the wrapper in `hashing/hash_to_point.cairo` with a
byte-oriented definition. The Keccak implementation is an explicit
boundary. We assume the two views expose the same SHAKE-256 bytes for
the same framed input. No property of those bytes is needed.

The number of available rate blocks denotes a finite observation. For
valid salts, insufficient bytes mean the release would continue squeezing.
There is no fixed retry limit in the release. We prove that once 512
words have been accepted the answer is independent of the remaining stream.
-/

namespace HairyCairoSpec.Verify.Falcon.Sampling

/-! ## Little-endian byte strings -/

/-- The low n bytes of a nonnegative integer, least significant first. -/
def little : Nat → Nat → List Lane.Byte
  | 0, _ => []
  | n+1, x => ⟨x % 256, Nat.mod_lt _ (by decide)⟩ :: little n (x / 256)

/-- Each fixed-width encoding has exactly the requested number of bytes. -/
theorem little_length (n x : Nat) : (little n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [little, List.length_cons, ih]

private theorem little_add (m n x : Nat) :
    little (m+n) x = little m x ++ little n (x / 256^m) := by
  induction m generalizing x with
  | zero => simp [little]
  | succ m ih =>
    rw [Nat.succ_add, little, little, List.cons_append, ih,
        Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem little_shift (n x k : Nat) :
    little n (x + 256^n * k) = little n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, little, little,
        Nat.add_mul_div_left _ _ (by decide : 0 < 256), ih]
    exact congrArg (fun b => b :: little n (x/256)) (Fin.ext (Nat.add_mul_mod_self_left _ _ _))

/-- Cutting a little-endian value at a byte boundary separates the low
and high integer limbs. -/
theorem little_cut (m n x : Nat) :
    little (m+n) x = little m (x % 256^m) ++ little n (x / 256^m) := by
  have low : little m (x % 256^m) = little m x := by
    rw [← little_shift m (x % 256^m) (x / 256^m), Nat.mod_add_div]
  rw [low, little_add]

private theorem little_join (m n x y : Nat) (bound : x < 256^m) :
    little (m+n) (x + y * 256^m) = little m x ++ little n y := by
  have pos : 0 < 256^m := Nat.pow_pos (by decide)
  rw [little_cut, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound,
      Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt bound, Nat.zero_add]

/-- Decoding an in-range little-endian integer recovers the full value. -/
theorem le_little (n x : Nat) (h : x < 256^n) : Lane.le (little n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at h
    change 0 = x
    omega
  | succ n ih =>
    rw [little, Lane.le, ih (x / 256) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr
      (by rw [← Nat.pow_succ]; exact h))]
    exact Nat.mod_add_div _ _

/-! ## The 17 rate lanes of the packed state -/

/-- An unsigned 64-bit Keccak lane. -/
abbrev U64 := Fin Lane.base

/-- The Cairo implementation groups two lanes in a u128. -/
abbrev Pair128 := Fin (2^128)

/-- Rate-bearing pairs in the source's state order. In `col14` only the
low lane belongs to the rate. Other capacity lanes are not read here. -/
structure Rate where
  /-- Lanes 0 and 1. -/
  u0 : Pair128
  /-- Lanes 5 and 6. -/
  u1 : Pair128
  /-- Lanes 10 and 11. -/
  u2 : Pair128
  /-- Lanes 15 and 16. -/
  u3 : Pair128
  /-- Lanes 2 and 3. -/
  v0 : Pair128
  /-- Lanes 7 and 8. -/
  v1 : Pair128
  /-- Lanes 12 and 13. -/
  v2 : Pair128
  /-- Lanes 4 and 9. -/
  col4 : Pair128
  /-- Lanes 14 and 19. -/
  col14 : Pair128

private def pair (a b : U64) : Pair128 :=
  ⟨(Lane.feltPair a.val b.val).val, by
    rw [(Lane.pack_lanes a.isLt b.isLt).1]
    exact (Lane.pack_lanes a.isLt b.isLt).2⟩

private theorem pair_bytes (a b : U64) :
    little 16 (pair a b).val = little 8 a.val ++ little 8 b.val := by
  change little 16 (Lane.feltPair a.val b.val).val = _
  rw [(Lane.pack_lanes a.isLt b.isLt).1]
  exact little_join 8 8 _ _ a.isLt

private theorem pair_low (a b : U64) : (pair a b).val % Lane.base = a.val := by
  change (Lane.feltPair a.val b.val).val % Lane.base = a.val
  rw [(Lane.pack_lanes a.isLt b.isLt).1]
  exact (Lane.split_lanes a.isLt b.val).1

private theorem pair_high (a b : U64) : (pair a b).val / Lane.base = b.val := by
  change (Lane.feltPair a.val b.val).val / Lane.base = b.val
  rw [(Lane.pack_lanes a.isLt b.isLt).1]
  exact (Lane.split_lanes a.isLt b.val).2

private def halfPair (x : Nat) (h : x < 2^128) : Pair128 :=
  pair ⟨x % Lane.base, Nat.mod_lt _ (by decide)⟩
    ⟨x / Lane.base, (Nat.div_lt_iff_lt_mul (by decide : 0 < Lane.base)).mpr h⟩

private theorem half_bytes (x : Nat) (h : x < 2^128) :
    little 16 (halfPair x h).val = little 16 x := by
  rw [halfPair, pair_bytes]
  exact (little_cut 8 8 x).symm

/-- The first 136 bytes of the state in ordinary lane order. -/
def Rate.bytes (s : Rate) : List Lane.Byte :=
  little 16 s.u0.val ++ little 16 s.v0.val ++ little 8 (s.col4.val % Lane.base) ++
  little 16 s.u1.val ++ little 16 s.v1.val ++ little 8 (s.col4.val / Lane.base) ++
  little 16 s.u2.val ++ little 16 s.v2.val ++ little 8 (s.col14.val % Lane.base) ++
  little 16 s.u3.val

/-- The SHAKE-256 rate is 17 64-bit lanes. -/
theorem rate_length (s : Rate) : s.bytes.length = 136 := by
  simp only [Rate.bytes, List.length_append, little_length]

/-! ## Absorption of two 20-byte salts and the message hash -/

/-- The canonical 72-byte input to SHAKE-256, before padding. -/
def payload (hash a b : Felt) : List Lane.Byte :=
  little 20 a.val ++ little 20 b.val ++ little 32 hash.val

/-- Domain separator at byte 72 and the high bit of byte 135. -/
def padding : List Lane.Byte := [31] ++ List.replicate 62 0 ++ [128]

/-- Both salt limbs must fit exactly twenty bytes. -/
def validSalts (a b : Felt) : Prop := a.val < 2^160 ∧ b.val < 2^160

/-- The release checks the two inequalities before absorption. -/
instance (a b : Felt) : Decidable (validSalts a b) := by unfold validSalts; infer_instance

private def lane2 (a b : Felt) (ha : a.val < 2^160) : U64 :=
  ⟨a.val / 2^128 + (b.val % 2^128 % 2^32) * 2^32, by unfold Lane.base; omega⟩

private def lane3 (b : Felt) : U64 :=
  ⟨b.val % 2^128 / 2^32 % Lane.base, Nat.mod_lt _ (by decide)⟩

private def lane4 (b : Felt) (hb : b.val < 2^160) : U64 :=
  ⟨b.val % 2^128 / 2^32 / Lane.base + (b.val / 2^128) * 2^32,
    by unfold Lane.base; omega⟩

/-- The initial packed rate in `hash_to_point_shake_512`. The other
capacity lanes are zero at absorption. -/
def absorb (hash a b : Felt) (ok : validSalts a b) : Rate where
  u0 := halfPair (a.val % 2^128) (Nat.mod_lt _ (by decide))
  u1 := halfPair (hash.val % 2^128) (Nat.mod_lt _ (by decide))
  u2 := 0
  u3 := pair ⟨0, by decide⟩ ⟨2^63, by decide⟩
  v0 := pair (lane2 a b ok.1) (lane3 b)
  v1 := halfPair (hash.val / 2^128)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^128)).mpr
      (Nat.lt_trans hash.isLt (by decide)))
  v2 := 0
  col4 := pair (lane4 b ok.2) ⟨31, by decide⟩
  col14 := 0

private theorem salt_bytes (a b : Felt) (ok : validSalts a b) :
    little 16 (a.val % 2^128) ++ little 8 (lane2 a b ok.1).val ++
      little 8 (lane3 b).val ++ little 8 (lane4 b ok.2).val =
    little 20 a.val ++ little 20 b.val := by
  let low := b.val % 2^128
  have first : a.val / 2^128 < 256^4 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^128)).mpr ok.1
  have last : low / 2^32 / Lane.base < 256^4 := by unfold low Lane.base; omega
  have cross : little 8 (lane2 a b ok.1).val =
      little 4 (a.val / 2^128) ++ little 4 (low % 2^32) :=
    little_join 4 4 _ _ first
  have tail : little 8 (lane4 b ok.2).val =
      little 4 (low / 2^32 / Lane.base) ++ little 4 (b.val / 2^128) :=
    little_join 4 4 _ _ last
  have middle : little 16 low =
      little 4 (low % 2^32) ++ little 8 (lane3 b).val ++ little 4 (low / 2^32 / Lane.base) := by
    rw [little_cut 4 12 low, little_cut 8 4 (low / 256^4)]
    rfl
  rw [cross, tail, little_cut 16 4 a.val, little_cut 16 4 b.val]
  change _ = (little 16 (a.val % 2^128) ++ little 4 (a.val / 2^128)) ++
    (little 16 low ++ little 4 (b.val / 2^128))
  rw [middle]
  simp only [List.append_assoc]

/-- The salt split across lanes 2–4, message lanes 5–8, domain byte
and final padding bit give exactly the standard one-block encoding. -/
theorem absorb_bytes (hash a b : Felt) (ok : validSalts a b) :
    (absorb hash a b ok).bytes = payload hash a b ++ padding := by
  have pad : little 8 31 ++ little 16 0 ++ little 16 0 ++ little 8 0 ++
      little 8 0 ++ little 8 (2^63) = padding := by decide
  have message : little 16 (hash.val % 2^128) ++ little 16 (hash.val / 2^128) =
      little 32 hash.val := (little_cut 16 16 hash.val).symm
  simp only [Rate.bytes, absorb, half_bytes, pair_bytes, pair_low, pair_high, payload]
  rw [← salt_bytes a b ok, ← message, ← pad]
  simp only [List.append_assoc, Fin.val_zero, Nat.zero_mod]

/-! ## Reading one rate block

The release routine reads six complete adjacent pairs from the first
three rows, two halves of `col4`, half of `col14` and the last complete
pair `u3`. Splitting after an even number of bytes preserves word order.
-/

private def eight (x : Pair128) : List Lane.Word :=
  Lane.words 8 (Lane.swapWords x.val)

private def four (x : Pair128) : List Lane.Word :=
  Lane.words 4 (Lane.swapWords x.val)

private theorem eight_words (x : Pair128) : eight x = Lane.bigWords (little 16 x.val) := by
  have h := Lane.words8 (little_length 16 x.val)
  rw [le_little 16 x.val x.isLt] at h
  exact h

private theorem four_words (x : Pair128) : four x = (eight x).take 4 := by
  have h := Lane.words4 (little_length 16 x.val)
  rw [le_little 16 x.val x.isLt] at h
  rw [eight_words]
  exact h

private theorem append8 (x : Nat) (xs : List Lane.Byte) :
    Lane.bigWords (little 8 x ++ xs) = Lane.bigWords (little 8 x) ++ Lane.bigWords xs :=
  Lane.bigWords_append (by rw [little_length])

private theorem append16 (x : Nat) (xs : List Lane.Byte) :
    Lane.bigWords (little 16 x ++ xs) = Lane.bigWords (little 16 x) ++ Lane.bigWords xs :=
  Lane.bigWords_append (by rw [little_length])

private theorem halves (x : Pair128) :
    (eight x).take 4 = Lane.bigWords (little 8 (x.val % Lane.base)) ∧
    (eight x).drop 4 = Lane.bigWords (little 8 (x.val / Lane.base)) := by
  have len : (Lane.bigWords (little 8 (x.val % 256^8))).length = 4 := by
    rw [Lane.bigWords_length, little_length]
  rw [eight_words, little_cut 8 8 x.val, append8]
  exact ⟨List.take_left' len, List.drop_left' len⟩

/-- Source order of candidate words supplied to `push_word_checked`. -/
def readBlock (s : Rate) : List Lane.Word :=
  eight s.u0 ++ eight s.v0 ++ (eight s.col4).take 4 ++
  eight s.u1 ++ eight s.v1 ++ (eight s.col4).drop 4 ++
  eight s.u2 ++ eight s.v2 ++ four s.col14 ++ eight s.u3

/-- Bytes from the low half of `col14` complete the third row. No
capacity byte, in particular none from lane 19, enters the samples. -/
theorem readBlock_eq (s : Rate) : readBlock s = Lane.bigWords s.bytes := by
  rw [readBlock, four_words, (halves s.col4).1, (halves s.col4).2, (halves s.col14).1]
  simp only [eight_words, Rate.bytes, List.append_assoc, append8, append16]

/-- Exactly 68 big-endian u16 candidates per block, before rejection. -/
theorem readBlock_length (s : Rate) : (readBlock s).length = 68 := by
  rw [readBlock_eq, Lane.bigWords_length, rate_length]

/-! ## Ordered rejection sampling -/

/-- A word below 5q is accepted intact. -/
def accept (w : Lane.Word) : Option MsgWord :=
  if h : w.val < 61445 then some ⟨w.val, h⟩ else none

/-- The comparison is strict, and the accepted value has not yet been reduced. -/
theorem accept_iff (w : Lane.Word) (x : MsgWord) :
    accept w = some x ↔ w.val < 5*q ∧ x.val = w.val := by
  unfold accept
  split
  · rename_i low
    constructor
    · intro h
      cases h
      exact ⟨low, rfl⟩
    · rintro ⟨_, h⟩
      exact congrArg some (Fin.ext h.symm)
  · rename_i high
    exact ⟨fun h => (by cases h), fun h => False.elim (high h.1)⟩

private def push (out : List MsgWord) (w : Lane.Word) : List MsgWord :=
  if out.length = 512 then out else
    match accept w with
    | some v => out ++ [v]
    | none => out

private theorem complete (ws : List Lane.Word) {out : List MsgWord} (full : out.length = 512) :
    ws.foldl push out = out := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, push, ite_eq_left full, ih]

private theorem feed (ws : List Lane.Word) (out : List MsgWord) (bound : out.length ≤ 512) :
    ws.foldl push out = (out ++ ws.filterMap accept).take 512 := by
  induction ws generalizing out with
  | nil => rw [List.foldl_nil, List.filterMap_nil, List.append_nil, List.take_of_length_le bound]
  | cons w ws ih =>
    by_cases full : out.length = 512
    · rw [complete _ full, List.take_left' full]
    rw [List.foldl_cons, push, ite_eq_right full]
    cases h : accept w with
    | none =>
      rw [List.filterMap_cons_none h]
      exact ih out bound
    | some x =>
      have size : (out ++ [x]).length ≤ 512 := by
        rw [List.length_append, List.length_singleton]
        omega
      rw [List.filterMap_cons_some h]
      simpa only [List.append_assoc, List.singleton_append] using ih (out ++ [x]) size

/-- Observe at most n rate blocks. A completed block stops the loop. -/
def scan (state : Nat → Rate) : Nat → List MsgWord
  | 0 => []
  | n+1 =>
    let out := scan state n
    if out.length = 512 then out else (readBlock (state n)).foldl push out

private theorem scan_step (state : Nat → Rate) (n : Nat) :
    scan state (n+1) = (readBlock (state n)).foldl push (scan state n) := by
  rw [scan]
  dsimp only
  split
  · rename_i full
    exact (complete _ full).symm
  · rfl

/-- Completion is stable for any number of further blocks. -/
theorem scan_stable (state : Nat → Rate) (n k : Nat) (full : (scan state n).length = 512) :
    scan state (n+k) = scan state n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, scan_step, ih, complete _ full]

/-- A byte stream in increasing squeeze order. -/
abbrev Stream := Nat → Lane.Byte

/-- The 136 bytes from block n, starting at zero. -/
def block (s : Stream) (n : Nat) : List Lane.Byte :=
  (List.range' (n * 136) 136).map s

/-- Big-endian pairs read directly from a prefix of the byte stream. -/
def candidates (s : Stream) (n : Nat) : List Lane.Word :=
  Lane.bigWords ((List.range' 0 (n * 136)).map s)

private theorem candidates_step (s : Stream) (n : Nat) :
    candidates s (n+1) = candidates s n ++ Lane.bigWords (block s n) := by
  have even : ((List.range' 0 (n*136)).map s).length % 2 = 0 := by
    rw [List.length_map, List.length_range']
    omega
  unfold candidates block
  rw [Nat.succ_mul, ← List.range'_append_1, Nat.zero_add, List.map_append,
      Lane.bigWords_append even]

private theorem scan_fold {state : Nat → Rate} {s : Stream}
    (same : ∀ n, (state n).bytes = block s n) (n : Nat) :
    scan state n = (candidates s n).foldl push [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan_step, ih, readBlock_eq, same, candidates_step, List.foldl_append]

/-- For any shared SHAKE bytes, including arbitrary runs of rejected
words, the release loop selects the first 512 qualifying words in order. -/
theorem ordered {state : Nat → Rate} {s : Stream}
    (same : ∀ n, (state n).bytes = block s n) (n : Nat) :
    scan state n = ((candidates s n).filterMap accept).take 512 := by
  rw [scan_fold same, feed _ _ (by decide : ([] : List MsgWord).length ≤ 512), List.nil_append]

/-! ## The SHAKE boundary and complete observations -/

/-- Standard SHAKE-256, presented as an arbitrary byte stream for each
unpadded input. The proof treats it as a parameter. -/
abbrev Shake := List Lane.Byte → Stream

/-- Successive post-permutation states on a packed initial rate. Capacity
positions omitted from `Rate` start at zero. -/
abbrev Squeeze := Rate → Nat → Rate

/-- The cryptographic implementation obligation. The packed core must
produce the standard SHAKE bytes when given the correctly padded input.
This says nothing about word order, sampling, reduction or acceptance. -/
def SameStream (core : Squeeze) (shake : Shake) : Prop :=
  ∀ (initial : Rate) (msg : List Lane.Byte), msg.length = 72 →
    initial.bytes = msg ++ padding → initial.col14.val / Lane.base = 0 →
    ∀ n, (core initial n).bytes = block (shake msg) n

/-- Under byte agreement the exact packed initial state from the release
yields the ordered samples for the canonical 20 + 20 + 32 byte input. -/
theorem sampled {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (hash a b : Felt) (ok : validSalts a b) (n : Nat) :
    scan (core (absorb hash a b ok)) n =
      ((candidates (shake (payload hash a b)) n).filterMap accept).take 512 := by
  have len : (payload hash a b).length = 72 := by
    simp only [payload, List.length_append, little_length]
  exact ordered (same _ _ len (absorb_bytes hash a b ok)
    (by simp only [absorb, Fin.val_zero, Nat.zero_div])) n

/-- Distinguish rejection of oversized salts from an incomplete observation. -/
inductive Outcome where
  /-- The release returns None without absorbing the salts. -/
  | invalid
  /-- The release requires another rate block. -/
  | more
  /-- Exactly 512 unreduced words have been accepted. -/
  | ready (m : Message)

private def finish (xs : List MsgWord) : Outcome :=
  if h : xs.length = 512 then .ready (fun i => xs[i.val]'(by rw [h]; exact i.isLt))
  else .more

private theorem finish_ready (xs : List MsgWord) (m : Message) :
    finish xs = .ready m ↔ xs.length = 512 ∧ ∀ i, xs[i.val]? = some (m i) := by
  unfold finish
  split
  · rename_i size
    constructor
    · intro h
      cases h
      exact ⟨size, fun i => List.getElem?_eq_getElem (by rw [size]; exact i.isLt)⟩
    · rintro ⟨_, terms⟩
      apply congrArg Outcome.ready
      funext i
      have eq := terms i
      rw [List.getElem?_eq_getElem (by rw [size]; exact i.isLt)] at eq
      exact Option.some.inj eq
  · rename_i short
    exact ⟨fun h => (by cases h), fun h => False.elim (short h.1)⟩

/-- Bounded observation of the actual packed-state loop. -/
def observe (core : Squeeze) (n : Nat) (hash a b : Felt) : Outcome :=
  if h : validSalts a b then finish (scan (core (absorb hash a b h)) n) else .invalid

/-- The byte-level reference, retaining all acceptable words from n blocks. -/
def accepted (shake : Shake) (n : Nat) (hash a b : Felt) : List MsgWord :=
  (candidates (shake (payload hash a b)) n).filterMap accept

/-- Oversized salts are a terminal failure even before the first block. -/
theorem invalid_iff (core : Squeeze) (n : Nat) (hash a b : Felt) :
    observe core n hash a b = .invalid ↔ 2^160 ≤ a.val ∨ 2^160 ≤ b.val := by
  unfold observe validSalts
  split
  · unfold finish
    split <;> constructor <;> intro h
    · cases h
    · omega
    · cases h
    · omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- For valid salts, not having 512 surviving candidates justifies
continuation, never a truncated successfully returned message. -/
theorem more_iff {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash a b : Felt) :
    observe core n hash a b = .more ↔
      validSalts a b ∧ (accepted shake n hash a b).length < 512 := by
  unfold observe
  split
  · rename_i ok
    rw [sampled same, finish]
    unfold accepted
    simp only [List.length_take]
    split
    · constructor
      · intro h; cases h
      · intro h; omega
    · exact ⟨fun _ => ⟨ok, by omega⟩, fun _ => rfl⟩
  · rename_i invalid
    exact ⟨fun h => (by cases h), fun h => False.elim (invalid h.1)⟩

/-- Every output index denotes that occurrence in the filtered byte
stream. A completed result requires at least 512 accepted candidates. -/
theorem ready_iff {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash a b : Felt) (m : Message) :
    observe core n hash a b = .ready m ↔ validSalts a b ∧
      512 ≤ (accepted shake n hash a b).length ∧
      ∀ i, (accepted shake n hash a b)[i.val]? = some (m i) := by
  unfold observe
  split
  · rename_i ok
    rw [sampled same, finish_ready, List.length_take]
    unfold accepted
    constructor
    · rintro ⟨len, values⟩
      refine ⟨ok, by omega, ?_⟩
      intro i
      have eq := values i
      rw [List.getElem?_take_of_lt i.isLt] at eq
      exact eq
    · rintro ⟨_, len, values⟩
      refine ⟨by omega, ?_⟩
      intro i
      rw [List.getElem?_take_of_lt i.isLt]
      exact values i
  · rename_i invalid
    exact ⟨fun h => (by cases h), fun h => False.elim (invalid h.1)⟩

/-- The returned message is final, regardless of any additional bytes. -/
theorem ready_stable {core : Squeeze} {n : Nat} {hash a b : Felt} {m : Message}
    (done : observe core n hash a b = .ready m) (k : Nat) :
    observe core (n+k) hash a b = .ready m := by
  unfold observe at *
  split at done
  · rename_i ok
    have len := ((finish_ready _ _).mp done).1
    rw [dite_eq_left ok, scan_stable _ _ k len]
    exact done
  · cases done

/-! ## Projection into the public verifier

Only a completed message supplies a result to the bounded verifier.
`more_iff` distinguishes an incomplete prefix from a malformed salt.
-/

/-- A completed observation, if present. -/
def Outcome.message : Outcome → Option Message
  | .ready m => some m
  | _ => none

/-- The release challenge with n complete rate blocks available. -/
def release (core : Squeeze) (n : Nat) : Packing.Challenge :=
  fun hash a b => (observe core n hash a b).message

/-- Eager reduction into [0,q), still represented in the larger message type. -/
def canonical (m : Message) : Message :=
  fun i => ⟨(m i).val % q, Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < q)) (by decide)⟩

/-- Standard byte-level sampling followed by immediate reduction. -/
def standard (shake : Shake) (n : Nat) : Packing.Challenge :=
  fun hash a b =>
    if validSalts a b then (finish ((accepted shake n hash a b).take 512)).message.map canonical
    else none

/-- Both challenges have the same availability, including failure.
Every successful canonical coordinate is the release word modulo q. -/
theorem standard_eq {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash a b : Felt) :
    standard shake n hash a b = (release core n hash a b).map canonical := by
  unfold standard release observe
  by_cases ok : validSalts a b
  · rw [ite_eq_left ok, dite_eq_left ok, sampled same]
    rfl
  · rw [ite_eq_right ok, dite_eq_right ok]
    rfl

/-- Once the coefficient is centered, reducing the candidate earlier
makes no difference, even for the highest accepted word. -/
theorem difference_eq (m : Message) (i : Fin 512) (p : Coeff) :
    difference (canonical m i) p = difference (m i) p := by
  have hp := p.isLt
  apply Fin.ext
  change ((m i).val % q + q - p.val) % q = ((m i).val + q - p.val) % q
  rw [show (m i).val % q + q - p.val = (m i).val % q + (q - p.val) by omega,
      Nat.mod_add_mod, show (m i).val + q - p.val = (m i).val + (q - p.val) by omega]

/-- The exact integer squared norm is unchanged by deferred reduction. -/
theorem norm_eq (s p : Poly) (m : Message) : norm s p (canonical m) = norm s p m := by
  have terms : term s p (canonical m) = term s p m := by
    funext i
    simp only [term, difference_eq]
  unfold norm
  rw [terms]

/-- Replace only the message with its eagerly reduced coordinates. -/
def canonicalInput (d : Input) : Input := ⟨d.s, d.key, canonical d.msg⟩

/-- Decoding the common signature body commutes with canonicalization.
The equality includes every failure of the length, key and body decoders. -/
theorem decode_eq {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash : Felt) (key body : List Felt) :
    decode (Packing.codec (standard shake n)) Packing.unpackDirect hash key body =
      (decode (Packing.codec (release core n)) Packing.unpackDirect hash key body).map
        canonicalInput := by
  simp only [decode, Packing.codec, Option.bind_eq_bind, standard_eq same,
    Option.bind_map, Option.map_bind, Function.comp_def, Option.pure_def,
    Option.map_some, canonicalInput]

private theorem transfer (src : Option Input) (extra : Poly → Prop) :
    (∃ d, src = some d ∧ extra (Fixed.canonicalProduct d.s d.key) ∧
      norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit) ↔
    (∃ d, src.map canonicalInput = some d ∧ extra (Fixed.canonicalProduct d.s d.key) ∧
      norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit) := by
  constructor
  · rintro ⟨d, decoded, suffix, ok⟩
    refine ⟨canonicalInput d, by rw [decoded, Option.map_some], suffix, ?_⟩
    change norm d.s (Fixed.canonicalProduct d.s d.key) (canonical d.msg) ≤ limit
    rw [norm_eq]
    exact ok
  · rintro ⟨out, decoded, suffix, ok⟩
    obtain ⟨d, data, rfl⟩ := Option.map_eq_some_iff.mp decoded
    change norm d.s (Fixed.canonicalProduct d.s d.key) (canonical d.msg) ≤ limit at ok
    rw [norm_eq] at ok
    exact ⟨d, data, suffix, ok⟩

/-- A direct signature accepts exactly the canonical byte-derived
challenge and transformed public product with squared norm at most 34034726. -/
theorem direct_acceptance {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash : Felt) (key sig : List Felt) :
    PublicDirect Fixed.transform (Packing.codec (release core n)) hash key sig ↔
      ∃ d, decode (Packing.codec (standard shake n)) Packing.unpackDirect hash key sig = some d ∧
        norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit := by
  simp only [PublicDirect, Fixed.direct_norm, decode_eq same]
  simpa only [true_and, Packing.codec] using transfer
    (decode (Packing.codec (release core n)) Packing.unpackDirect hash key sig) (fun _ => True)

/-- The product-hint verifier has the same sampling criterion and requires
the unique packed encoding of the product in the last 29 felts. -/
theorem hinted_acceptance {core : Squeeze} {shake : Shake} (same : SameStream core shake)
    (n : Nat) (hash : Felt) (key sig : List Felt) :
    PublicHinted Fixed.transform (Packing.codec (release core n)) hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode (Packing.codec (standard shake n)) Packing.unpackDirect hash key
          (sig.take 31) = some d ∧
        sig.drop 31 = Packing.encode (Fixed.canonicalProduct d.s d.key) ∧
        norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit := by
  simp only [Fixed.acceptance, decode_eq same]
  exact and_congr_right fun _ => transfer _ (fun p => sig.drop 31 = Packing.encode p)

end HairyCairoSpec.Verify.Falcon.Sampling
