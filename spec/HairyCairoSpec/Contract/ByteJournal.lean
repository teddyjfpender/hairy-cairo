import HairyCairoSpec.Contract.ByteStore
import HairyCairoSpec.Starknet.Laws

/-!
# ByteArray readback in a Starknet world

The writer uses `World.write` in program order. The getter uses `World.read` on
the same contract. A finite check compares each required cell with the last
write to its address. It allows harmless aliases and rejects clobbered cells.
This includes collisions between a header and its payload, between the two
metadata fields, and with later writes to unrelated fields.
-/

namespace HairyCairoSpec.Contract.Bytes

open HairyCairoSpec.Starknet (World Hash)

/-- Apply an ordered list of successful domain-zero writes to one contract. -/
def store (w : World) (a : Hash) (t : List Cell) : World :=
  t.foldl (fun v x => v.write a x.1 x.2) w

/-- Separate groups of writes compose in program order. -/
theorem store_append (w : World) (a : Hash) (s t : List Cell) :
    store w a (s ++ t) = store (store w a s) a t := List.foldl_append

/-- The last successful write wins, or the pre-existing value if the key was untouched. -/
theorem last_write (w : World) (a : Hash) (t : List Cell) (k : Felt) :
    (store w a t).read a k = (t.reverse.lookup k).getD (w.read a k) := by
  induction t generalizing w with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨b, y⟩
    change (store (w.write a b y) a t).read a k = _
    rw [ih, List.reverse_cons, List.lookup_append]
    by_cases eq : k = b
    · subst k
      rw [World.read_write]
      cases t.reverse.lookup b <;> simp
    · rw [World.read_other w y (by simpa using eq)]
      cases t.reverse.lookup k <;> simp [eq]

/-- Writes do not change storage of a different contract, even at identical keys. -/
theorem other_contract (w : World) {a b : Hash} (ne : a ≠ b) (t : List Cell) (k : Felt) :
    (store w a t).read b k = w.read b k := by
  induction t generalizing w with
  | nil => rfl
  | cons x t ih =>
    change (store (w.write a x.1 x.2) a t).read b k = _
    rw [ih, World.read_other _ _ (by simp [Ne.symm ne])]

/-- Every required cell has its desired value at the last write to its key. -/
def survives (required journal : List Cell) : Bool :=
  let latest := journal.reverse
  required.all fun x => latest.lookup x.1 == some x.2

/-- Under the membership condition, the finite test is both necessary and sufficient.
There is no condition on the initial state or the hash function. -/
theorem survives_iff (w : World) (a : Hash) {required journal : List Cell}
    (included : ∀ x ∈ required, x ∈ journal) :
    survives required journal = true ↔ Holds ((store w a journal).read a) required := by
  simp only [survives, List.all_eq_true, beq_iff_eq, Holds, last_write]
  constructor
  · intro valid x hx
    rw [valid x hx, Option.getD_some]
  · intro stored x hx
    have hit := stored x hx
    cases latest : journal.reverse.lookup x.1 with
    | none =>
      have ne := List.lookup_eq_none_iff.mp latest x (List.mem_reverse.mpr (included x hx))
      simp at ne
    | some y =>
      rw [latest, Option.getD_some] at hit
      rw [hit]

/-- Footprint at a concrete field of the contract. -/
def field (f : Lane) (base : Felt) (v : Words) : List Cell := writes (slot f base) base v

/-- A getter reads the required cells, reconstructs the value and returns its wire
encoding. A malformed read has no such result. -/
def Returns (w : World) (a : Hash) (f : Lane) (base : Felt) (data : List Felt) : Prop :=
  ∃ v, read (slot f base) base (w.read a) = (field f base v, .ok v) ∧ data = v.encode

/-- For a canonical storable value, the contents of its footprint completely characterize
the getter's return data. -/
theorem returns_iff (w : World) (a : Hash) (f : Lane) (base : Felt) {v : Words}
    (valid : v.Valid) (small : v.size < 2 ^ 32) :
    Returns w a f base v.encode ↔ Holds (w.read a) (field f base v) := by
  constructor
  · rintro ⟨u, result, same⟩
    obtain ⟨good, _, _, held⟩ := read_sound result
    have eq := (unique (s := []) (t := []) valid good (by simp [same])).1
    rw [eq]
    exact held
  · exact fun held => ⟨v, read_complete valid small held, rfl⟩

/-- Two writes, as in the initializer of an ERC20 component. -/
def metadata (f : Lane) (name symbol : Felt) (x y : Words) : List Cell :=
  field f name x ++ field f symbol y

/-- **Both getters after initialization.** Arbitrary writes can precede and follow the
initializer. No prestate, address separation or collision resistance is assumed. The
finite check tells exactly when *both* wire results match. -/
theorem metadata_iff (w : World) (a : Hash) (f : Lane) (name symbol : Felt)
    {x y : Words} (vx : x.Valid) (vy : y.Valid) (sx : x.size < 2 ^ 32) (sy : y.size < 2 ^ 32)
    (before after : List Cell) :
    let t := metadata f name symbol x y
    let journal := before ++ t ++ after
    let post := store w a journal
    survives t journal = true ↔
      Returns post a f name x.encode ∧ Returns post a f symbol y.encode := by
  dsimp only
  rw [survives_iff w a (fun p hp => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hp)))),
    returns_iff _ _ _ _ vx sx, returns_iff _ _ _ _ vy sy]
  simp [Holds, metadata, or_imp, forall_and]

/-- Two fields can share a cell if they require exactly the same final value. A later
conflicting write invalidates readback. A repair can restore it. -/
example : survives [(5, 6), (5, 6)] [(5, 6)] = true ∧
    survives [(5, 6)] [(5, 6), (5, 7)] = false ∧
    survives [(5, 6)] [(5, 6), (5, 7), (5, 6)] = true ∧
    survives [(5, 6), (5, 7)] [(5, 6), (5, 7)] = false := by decide +kernel

end HairyCairoSpec.Contract.Bytes
