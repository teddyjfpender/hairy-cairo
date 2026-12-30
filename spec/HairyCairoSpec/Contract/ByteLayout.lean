import HairyCairoSpec.Contract.ByteCodec
import HairyCairoSpec.Sierra.Libfuncs.Storage
import HairyCairoSpec.Starknet.Host
import HairyCairoSpec.Trust.Contracts

/-!
# Storage addresses of a ByteArray

Corelib 2.22.0's `starknet/storage_access.cairo` stores a length in bytes and moves a
pair of counters through pages of 256 words. A carry into the next page computes a
new address using the Hades permutation. We keep the permutation as a parameter, as
in the builtin contract. No two distinct inputs are assumed to hash differently.
-/

namespace HairyCairoSpec.Contract.Bytes

/-- The current page number and the unsigned 8-bit index in the page. -/
structure Cursor where
  /-- Number of complete pages. -/
  page : Nat
  /-- Offset in the next page. -/
  index : Fin 256
  deriving DecidableEq, Repr

/-- The cursor of data word number `n`, counting from zero. -/
def cursor (n : Nat) : Cursor := ⟨n / 256, ⟨n % 256, Nat.mod_lt n (by decide)⟩⟩

/-- The absolute offset in full words. -/
def Cursor.linear (c : Cursor) : Nat := 256 * c.page + c.index.val

/-- The overflowing-u8 addition in the reader and writer. -/
def Cursor.step (c : Cursor) : Cursor :=
  if ok : c.index.val + 1 < 256 then ⟨c.page, ⟨c.index.val + 1, ok⟩⟩
  else ⟨c.page + 1, 0⟩

/-- The two counters recover the position exactly. -/
theorem cursor_linear (n : Nat) : (cursor n).linear = n := Nat.div_add_mod n 256

/-- Every step advances by one word, including the carry out of offset 255. -/
theorem step_linear (c : Cursor) : c.step.linear = c.linear + 1 := by
  have := c.index.isLt
  unfold Cursor.step
  split <;> simp only [Cursor.linear, Fin.val_zero] <;> omega

/-- The quotient and remainder are the unique representation of an offset. -/
theorem linear_cursor (c : Cursor) : cursor c.linear = c := by
  rcases c with ⟨p, i⟩
  have := i.isLt
  simp only [cursor, Cursor.linear]
  congr 1
  · omega
  · apply Fin.ext
    simp only
    omega

/-- The cursor invariant of both loops. -/
theorem step_cursor (n : Nat) : (cursor n).step = cursor (n + 1) := by
  exact (linear_cursor (cursor n).step).symm.trans (by rw [step_linear, cursor_linear])

/-- The first lane of the permutation, with the capacity argument explicit. -/
abbrev Lane := Felt → Felt → Felt → Felt

/-- The lane supplied by the builtin contract in an accepted run. -/
def lane (F : Trust.AirFns) : Lane := fun a i tag => (F.poseidon [a, i, tag]).headD 0

/-- The storage base of a data page. The header address, page and domain tag are
separate permutation inputs. -/
def pageBase (f : Lane) (base : Felt) (page : Nat) : Nat :=
  (f base (Felt.ofNat' page) (Starknet.text "ByteArray")).val % Sierra.storageBound

/-- The slot of the current word, with the offset added **after** the reduction. -/
def slot (f : Lane) (base : Felt) (c : Cursor) : Felt :=
  Felt.ofNat' (pageBase f base c.page + c.index.val)

/-- The offset cannot cause reduction modulo the Cairo prime or a storage-address overflow. -/
theorem slot_bound (f : Lane) (base : Felt) (c : Cursor) :
    (slot f base c).val = pageBase f base c.page + c.index.val ∧
    (slot f base c).val < 2 ^ 251 := by
  have lower : pageBase f base c.page < Sierra.storageBound := Nat.mod_lt _ (by decide)
  have index := c.index.isLt
  have bound : pageBase f base c.page + c.index.val < 2 ^ 251 := by
    unfold Sierra.storageBound at lower
    omega
  rw [slot, Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans bound two_pow_251_lt_PRIME)]
  exact ⟨rfl, bound⟩

/-- The data cells of a byte array in storage. There is no pending cell when the last
full word ends on a boundary. There is a pending cell for a nonempty string of zero bytes. -/
def Words.payload (v : Words) : List Felt :=
  v.full ++ if v.width = 0 then [] else [v.pending]

/-- A storage address with the word written or read there. -/
abbrev Cell := Felt × Felt

/-- The write loop, including the optional final write, starting at any cursor. -/
def place (key : Cursor → Felt) : Cursor → List Felt → List Cell
  | _, [] => []
  | c, x :: xs => (key c, x) :: place key c.step xs

/-- No data word is dropped or changed by the loop. -/
theorem place_values (key : Cursor → Felt) (c : Cursor) (xs : List Felt) :
    (place key c xs).map Prod.snd = xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [place, ih]

/-- The address of each data word uses its own quotient and remainder. -/
theorem place_at (key : Cursor → Felt) (n : Nat) (xs : List Felt) (i : Nat) :
    (place key (cursor n) xs)[i]? = xs[i]?.map (fun x => (key (cursor (n + i)), x)) := by
  induction xs generalizing i n with
  | nil => simp [place]
  | cons x xs ih =>
    cases i with
    | zero => simp [place]
    | succ i =>
      simp only [place, List.getElem?_cons_succ, step_cursor, ih, Nat.add_succ, Nat.succ_add]

/-- A loop may stop at any cut and resume at the corresponding cursor, preserving order. -/
theorem place_append (key : Cursor → Felt) (n : Nat) (xs ys : List Felt) :
    place key (cursor n) (xs ++ ys) =
    place key (cursor n) xs ++ place key (cursor (n + xs.length)) ys := by
  induction xs generalizing n with
  | nil => simp [place]
  | cons x xs ih => simp [place, step_cursor, ih, Nat.succ_add, Nat.add_assoc]

/-- The complete storage journal when `v.size` fits in a `usize`. Only the byte length
is stored in the original cell. -/
def writes (key : Cursor → Felt) (base : Felt) (v : Words) : List Cell :=
  (base, Felt.ofNat' v.size) :: place key (cursor 0) v.payload

/-- Header, full words in order, then at most one pending word at its own cursor. -/
theorem writes_parts (key : Cursor → Felt) (base : Felt) (v : Words) :
    writes key base v = (base, Felt.ofNat' v.size) ::
      (place key (cursor 0) v.full ++
        if v.width = 0 then [] else [(key (cursor v.full.length), v.pending)]) := by
  unfold writes Words.payload
  rw [place_append, Nat.zero_add]
  split <;> rfl

/-- The page counter cannot wrap in the field during a storage operation, even at the
cursor immediately after the last full word. -/
theorem page_small {v : Words} (fits : v.size < 2 ^ 32) {n : Nat} (h : n ≤ v.full.length) :
    (Felt.ofNat' (cursor n).page).val = n / 256 := by
  unfold Words.size at fits
  rw [Felt.val_ofNat']
  apply Nat.mod_eq_of_lt
  simp only [cursor, PRIME_eq]
  omega

/-- A carry recomputes the page even when the final word is pending. -/
example : (cursor 255).step = ⟨1, 0⟩ ∧ (cursor 511).step = ⟨2, 0⟩ ∧
    (cursor 254).step = ⟨0, 255⟩ := by decide +kernel

end HairyCairoSpec.Contract.Bytes
