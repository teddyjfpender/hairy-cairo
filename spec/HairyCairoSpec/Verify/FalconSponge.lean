import HairyCairoSpec.Verify.FalconChallenge
import HairyCairoSpec.Verify.FalconRounds

/-! # One-block SHAKE-256 sponge for the public Falcon challenge

The only input here has 72 bytes, so the delimiters and the final
padding bit fit in one 136-byte rate. The initial capacity is zero.
Every squeeze step permutes the full 1600-bit state before reading
the next 17 lanes. Even the capacity lane paired with rate lane 14
is retained between permutations.

The first part of this file keeps the permutation abstract. It proves
that pointwise equal permutations yield the same stream through two
interfaces, a packed rate and a conventional byte-oriented sponge.
The final part instantiates them with the 24-round release schedule
and standard Keccak-f[1600] equations. This is a statement about the
two mathematical models. Relating the hand-transcribed operations to
compiled instructions is a separate obligation.
-/

namespace HairyCairoSpec.Verify.Falcon.Sponge

open Sampling

/-- Column x and row y address lane x + 5y. -/
abbrev State := Fin 5 → Fin 5 → Lane.W64

private def lo (p : Pair128) : Lane.W64 :=
  BitVec.ofNatLT (p.val % Lane.base) (Nat.mod_lt _ (by decide))

private def hi (p : Pair128) : Lane.W64 :=
  BitVec.ofNatLT (p.val / Lane.base)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < Lane.base)).mpr p.isLt)

private def pair (a b : Lane.W64) : Pair128 :=
  ⟨Lane.pair a b, Lane.pair_bound a b⟩

private theorem lo_nat (p : Pair128) : (lo p).toNat = p.val % Lane.base := rfl

private theorem hi_nat (p : Pair128) : (hi p).toNat = p.val / Lane.base := by
  rw [hi, BitVec.toNat_ofNatLT]

private theorem lo_pair (a b : Lane.W64) : lo (pair a b) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [lo_nat]
  exact (Lane.unpair a b).1

private theorem hi_pair (a b : Lane.W64) : hi (pair a b) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [hi_nat]
  exact (Lane.unpair a b).2

/-! ## Reading and writing little-endian lanes -/

private def encode (w : Lane.W64) : List Lane.Byte := little 8 w.toNat

private theorem encode_length (w : Lane.W64) : (encode w).length = 8 :=
  little_length _ _

private theorem lo_encoding (p : Pair128) :
    little 8 (p.val % Lane.base) = encode (lo p) := by rw [encode, lo_nat]

private theorem hi_encoding (p : Pair128) :
    little 8 (p.val / Lane.base) = encode (hi p) := by rw [encode, hi_nat]

private theorem split_encoding (p : Pair128) :
    little 16 p.val = encode (lo p) ++ encode (hi p) := by
  rw [← lo_encoding, ← hi_encoding]
  exact little_cut 8 8 p.val

private def read (bytes : List Lane.Byte) (i : Nat) : Lane.W64 :=
  BitVec.ofNat 64 (Lane.le ((bytes.drop (i*8)).take 8))

private theorem read_encode (ws : List Lane.W64) (i : Nat) :
    read (ws.flatMap encode) i = ws[i]?.getD 0 := by
  induction ws generalizing i with
  | nil =>
    rw [read, List.flatMap_nil, List.drop_nil, List.take_nil, Lane.le,
        List.getElem?_nil, Option.getD_none]
    decide
  | cons w ws ih =>
    cases i with
    | zero =>
      rw [read, List.flatMap_cons, Nat.zero_mul, List.drop_zero,
          List.take_left' (encode_length w), encode, le_little 8 w.toNat w.isLt,
          List.getElem?_cons_zero, Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]
    | succ i =>
      rw [read, List.flatMap_cons, Nat.succ_mul, Nat.add_comm _ 8, ← List.drop_drop,
          List.drop_left' (encode_length w)]
      rw [List.getElem?_cons_succ]
      exact ih i

private def rateWords (r : Rate) : List Lane.W64 :=
  [lo r.u0, hi r.u0, lo r.v0, hi r.v0, lo r.col4,
   lo r.u1, hi r.u1, lo r.v1, hi r.v1, hi r.col4,
   lo r.u2, hi r.u2, lo r.v2, hi r.v2, lo r.col14,
   lo r.u3, hi r.u3]

private theorem rate_bytes (r : Rate) : r.bytes = (rateWords r).flatMap encode := by
  simp only [Rate.bytes, split_encoding, lo_encoding, hi_encoding,
    rateWords, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Load the packed absorption state. Seven omitted capacity lanes are
implicitly zero. Lane 19 is the upper half of the supplied pair. -/
def loadRate (r : Rate) : State := fun x y =>
  let i := x.val + 5*y.val
  if i = 19 then hi r.col14 else (rateWords r)[i]?.getD 0

/-- Absorb the padded input into the zero state by lane index.
Beyond the 136-byte block, each eight-byte read yields zero. -/
def loadBlock (bytes : List Lane.Byte) : State := fun x y =>
  read bytes (x.val + 5*y.val)

/-- An initially zero high capacity lane is necessary for this equality. -/
theorem load_eq (r : Rate) (zero : r.col14.val / Lane.base = 0) :
    loadRate r = loadBlock r.bytes := by
  funext x y
  rw [loadBlock, rate_bytes, read_encode]
  unfold loadRate
  dsimp only
  split
  · rename_i index
    have len : (rateWords r).length = 17 := rfl
    rw [List.getElem?_eq_none (by rw [len, index]; decide), Option.getD_none]
    apply BitVec.eq_of_toNat_eq
    rw [hi_nat, zero]
    decide
  · rfl

/-! ## The rate projection after each permutation -/

/-- Retain the nine packed pairs addressed by the public extraction routine.
The high half of the last pair still contains a capacity lane. -/
def project (s : State) : Rate where
  u0 := pair (s 0 0) (s 1 0)
  u1 := pair (s 0 1) (s 1 1)
  u2 := pair (s 0 2) (s 1 2)
  u3 := pair (s 0 3) (s 1 3)
  v0 := pair (s 2 0) (s 3 0)
  v1 := pair (s 2 1) (s 3 1)
  v2 := pair (s 2 2) (s 3 2)
  col4 := pair (s 4 0) (s 4 1)
  col14 := pair (s 4 2) (s 4 3)

/-- First 17 lanes in row-major order, serialized least-significant byte first. -/
def extract (s : State) : List Lane.Byte :=
  [s 0 0, s 1 0, s 2 0, s 3 0, s 4 0,
   s 0 1, s 1 1, s 2 1, s 3 1, s 4 1,
   s 0 2, s 1 2, s 2 2, s 3 2, s 4 2,
   s 0 3, s 1 3].flatMap encode

/-- Extraction ignores every capacity lane, including lane 19. -/
theorem project_bytes (s : State) : (project s).bytes = extract s := by
  rw [rate_bytes]
  simp only [rateWords, project, lo_pair, hi_pair, extract]

/-- Each squeeze operation supplies exactly 136 bytes. -/
theorem extract_length (s : State) : (extract s).length = 136 := by
  rw [← project_bytes, rate_length]

/-! ## Arbitrarily many squeeze blocks -/

/-- State used to read zero-based block n. Every step applies the full
permutation, even when the first 512 accepted words have yet to appear. -/
def after (permute : State → State) (initial : State) : Nat → State
  | 0 => permute initial
  | n+1 => permute (after permute initial n)

/-- Packed input and output interface, preserving all 25 internal lanes. -/
def packed (permute : State → State) : Squeeze := fun r n =>
  project (after permute (loadRate r) n)

/-- Conventional byte stream for a 72-byte input. Block n begins at
byte 136n. Its first byte follows n+1 complete permutations. -/
def shake72 (permute : State → State) : Shake := fun msg i =>
  let s := after permute (loadBlock (msg ++ padding)) (i / 136)
  (extract s)[i % 136]?.getD 0

/-- Taking a whole block of the conventional stream recovers the first
136 bytes of the corresponding post-permutation state. -/
theorem block_eq (permute : State → State) (msg : List Lane.Byte) (n : Nat) :
    block (shake72 permute msg) n =
      extract (after permute (loadBlock (msg ++ padding)) n) := by
  unfold block
  apply List.ext_getElem
  · rw [List.length_map, List.length_range', extract_length]
  intro i _ bound
  have small : i < 136 := by rw [extract_length] at bound; exact bound
  have div : (n*136+i) / 136 = n := by omega
  have rem : (n*136+i) % 136 = i := by omega
  rw [List.getElem_map, List.getElem_range', Nat.one_mul]
  simp only [shake72, div, rem, List.getElem?_eq_getElem bound, Option.getD_some]

/-- Agreement of a pair of permutation models suffices to discharge the
byte-stream premise of the public verification theorems. -/
theorem same_stream {lhs rhs : State → State} (agree : ∀ s, lhs s = rhs s) :
    SameStream (packed lhs) (shake72 rhs) := by
  intro r msg _ framed zero n
  rw [packed, project_bytes, funext agree, load_eq r zero, framed, block_eq]

/-! ## The full 13-word interface between successive squeezes

The last word is stored in a u128 slot but converted to a u64 before
each permutation. We keep it explicitly bounded by using a single lane.
-/

/-- Twelve pairs followed by one lane in the source boundary layout. -/
structure PackedState where
  /-- Columns 0 and 1, one pair per row. -/
  u : Fin 5 → Pair128
  /-- Columns 2 and 3, one pair per row. -/
  v : Fin 5 → Pair128
  /-- Column 4 at rows 0 and 1. -/
  col4 : Pair128
  /-- Column 4 at rows 2 and 3. -/
  col14 : Pair128
  /-- Column 4 at row 4. -/
  last : Lane.W64

/-- Order of the u128 slots in `keccak_f1600_packed`. -/
def PackedState.words (p : PackedState) : List Pair128 :=
  [p.u 0, p.u 1, p.u 2, p.u 3, p.u 4,
   p.v 0, p.v 1, p.v 2, p.v 3, p.v 4, p.col4, p.col14, pair p.last 0]

/-- The thirteenth word always passes the source's checked u64 conversion. -/
theorem last_fits (p : PackedState) :
    (p.words[12]'(by change 12 < 13; decide)).val < Lane.base := by
  change Lane.pair p.last 0 < Lane.base
  simp only [Lane.pair, Lane.pack]
  exact p.last.isLt

/-- Initialize exactly the nine rate-bearing slots, zeroing the others. -/
def initial (r : Rate) : PackedState where
  u y := match y.val with
    | 0 => r.u0
    | 1 => r.u1
    | 2 => r.u2
    | 3 => r.u3
    | _ => pair 0 0
  v y := match y.val with
    | 0 => r.v0
    | 1 => r.v1
    | 2 => r.v2
    | _ => pair 0 0
  col4 := r.col4
  col14 := r.col14
  last := 0

/-- Pack a full post-permutation state. -/
def save (s : State) : PackedState where
  u y := pair (s 0 y) (s 1 y)
  v y := pair (s 2 y) (s 3 y)
  col4 := pair (s 4 0) (s 4 1)
  col14 := pair (s 4 2) (s 4 3)
  last := s 4 4

/-- Reconstruct all lanes, including the eight capacity lanes. -/
def restore (p : PackedState) : State := fun x y =>
  match x.val with
  | 0 => lo (p.u y)
  | 1 => hi (p.u y)
  | 2 => lo (p.v y)
  | 3 => hi (p.v y)
  | _ => match y.val with
    | 0 => lo p.col4
    | 1 => hi p.col4
    | 2 => lo p.col14
    | 3 => hi p.col14
    | _ => p.last

private theorem five {α : Type} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The initial packed slots yield exactly the absorption state. -/
theorem restore_initial (r : Rate) : restore (initial r) = loadRate r := by
  apply five
  · apply five
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lo_pair 0 0
  · apply five
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hi_pair 0 0
  · apply five
    · rfl
    · rfl
    · rfl
    · exact lo_pair 0 0
    · exact lo_pair 0 0
  · apply five
    · rfl
    · rfl
    · rfl
    · exact hi_pair 0 0
    · exact hi_pair 0 0
  · apply five <;> rfl

/-- Packing consecutive squeeze states never loses a capacity bit. -/
theorem restore_save (s : State) : restore (save s) = s := by
  apply five
  · exact funext fun y => lo_pair (s 0 y) (s 1 y)
  · exact funext fun y => hi_pair (s 0 y) (s 1 y)
  · exact funext fun y => lo_pair (s 2 y) (s 3 y)
  · exact funext fun y => hi_pair (s 2 y) (s 3 y)
  · exact five (lo_pair (s 4 0) (s 4 1)) (hi_pair (s 4 0) (s 4 1))
      (lo_pair (s 4 2) (s 4 3)) (hi_pair (s 4 2) (s 4 3)) rfl

/-- Extract precisely the slots matched by `read_block`. -/
def view (p : PackedState) : Rate :=
  ⟨p.u 0, p.u 1, p.u 2, p.u 3, p.v 0, p.v 1, p.v 2, p.col4, p.col14⟩

/-- Consecutive calls exchange a packed state, with one initial
permutation before any candidate is read. -/
def rounds (permute : State → State) (r : Rate) : Nat → PackedState
  | 0 => save (permute (restore (initial r)))
  | n+1 => save (permute (restore (rounds permute r n)))

/-- Every packed state corresponds to the complete 1600-bit state. -/
theorem rounds_eq (permute : State → State) (r : Rate) (n : Nat) :
    rounds permute r n = save (after permute (loadRate r) n) := by
  induction n with
  | zero => rw [rounds, after, restore_initial]
  | succ n ih => rw [rounds, after, ih, restore_save]

/-- The public verifier's packed squeeze interface. -/
def squeeze (permute : State → State) : Squeeze := fun r n =>
  view (rounds permute r n)

/-- Repeated packed-state exchange satisfies the required stream equality. -/
theorem squeeze_eq {lhs rhs : State → State} (agree : ∀ s, lhs s = rhs s) :
    SameStream (squeeze lhs) (shake72 rhs) := by
  have eq : squeeze lhs = packed lhs := by
    funext r n
    rw [squeeze, rounds_eq]
    rfl
  rw [eq]
  exact same_stream agree

/-- A completed result is independent of when the stream is observed.
No lower bound on the number of accepted words is assumed. -/
theorem unique {core : Squeeze} {hash a b : Felt} {m m' : Message} {n k : Nat}
    (first : observe core n hash a b = .ready m)
    (second : observe core k hash a b = .ready m') : m = m' := by
  have left := ready_stable first k
  have right := ready_stable second n
  rw [Nat.add_comm k n] at right
  exact Outcome.ready.inj (left.symm.trans right)

/-! ## The two public verification paths with the 24-round permutation

An accepting execution needs a finite prefix containing enough words.
The observation number is existential, so the equivalences impose no
retry limit and assume no probabilistic termination property.
-/

/-- The packed SHAKE-256 release schedule has the standard byte stream
on every properly framed 72-byte input. -/
theorem common : SameStream (squeeze Rounds.release) (shake72 Rounds.standard) :=
  squeeze_eq Rounds.permutation_eq

/-- Exact success criterion for the hash-to-point wrapper. Output i is
the i-th accepted big-endian word, in order, still in the range [0,5q). -/
theorem challenge (hash a b : Felt) (m : Message) :
    (∃ n, observe (squeeze Rounds.release) n hash a b = .ready m) ↔
      validSalts a b ∧ ∃ n,
        512 ≤ (accepted (shake72 Rounds.standard) n hash a b).length ∧
        ∀ i, (accepted (shake72 Rounds.standard) n hash a b)[i.val]? = some (m i) := by
  constructor
  · rintro ⟨n, done⟩
    obtain ⟨ok, rest⟩ := (ready_iff common n hash a b m).mp done
    exact ⟨ok, n, rest⟩
  · rintro ⟨ok, n, rest⟩
    exact ⟨n, (ready_iff common n hash a b m).mpr ⟨ok, rest⟩⟩

/-- The direct public verifier, with standard SHAKE-256 and eager
reduction on the right and the packed release on the left. -/
theorem direct (hash : Felt) (key sig : List Felt) :
    (∃ n, PublicDirect Fixed.transform
      (Packing.codec (release (squeeze Rounds.release) n)) hash key sig) ↔
      ∃ n d, decode (Packing.codec (standard (shake72 Rounds.standard) n))
        Packing.unpackDirect hash key sig = some d ∧
        norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit :=
  exists_congr fun n => direct_acceptance common n hash key sig

/-- The product-hint verifier additionally requires exactly the canonical
29-felt suffix. The digest, key, signature and suffix are unrestricted. -/
theorem hinted (hash : Felt) (key sig : List Felt) :
    (∃ n, PublicHinted Fixed.transform
      (Packing.codec (release (squeeze Rounds.release) n)) hash key sig) ↔
      ∃ n, sig.length = 60 ∧ ∃ d,
        decode (Packing.codec (standard (shake72 Rounds.standard) n))
          Packing.unpackDirect hash key (sig.take 31) = some d ∧
        sig.drop 31 = Packing.encode (Fixed.canonicalProduct d.s d.key) ∧
        norm d.s (Fixed.canonicalProduct d.s d.key) d.msg ≤ limit :=
  exists_congr fun n => hinted_acceptance common n hash key sig

end HairyCairoSpec.Verify.Falcon.Sponge
