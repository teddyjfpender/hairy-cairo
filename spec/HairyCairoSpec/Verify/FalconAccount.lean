import HairyCairoSpec.Verify.FalconKey

/-! # Public account validation and ownership histories

Model the two SHAKE presets at their common account boundary. The host
supplies the transaction hash and signature, the caller and address, and
the two domain-separated hashes used in ownership changes. Storage is a
logical vector. Successful writes replace exactly the advertised cells.
Owner events are observations. Reverted writes, cryptographic security,
charging, upgrades and actual syscall delivery are outside this model.
-/

namespace HairyCairoSpec.Verify.Falcon.Account

/-- The selected signature interface. -/
inductive Mode where
  /-- Check the direct signature encoding. -/
  | direct
  /-- Check the signature with its auxiliary witness. -/
  | hinted

/-- The length and addressable word slots of the public-key vector. -/
structure Storage where
  /-- Number of live words in the vector. -/
  size : Nat
  /-- Storage contents by index, including slots past the live prefix. -/
  cell : Nat → Felt

/-- Reads from zero through the last live index. -/
def read (s : Storage) : List Felt := (List.range s.size).map s.cell

/-- Initialization pushes words. A successful replacement overwrites them
in increasing index order. Cells past the end do not affect a read. -/
def write (s : Storage) (words : List Felt) : Storage :=
  ⟨words.length, fun i => words[i]?.getD (s.cell i)⟩

theorem read_write (s : Storage) (words : List Felt) :
    read (write s words) = words := by
  apply List.ext_getElem
  · simp [read, write]
  · intro i _ hi
    simp [read, write, List.getElem?_eq_getElem hi]

/-- The verifier's key check runs separately from signature verification. -/
def guard : Mode → List Felt → Bool
  | .direct => Key.direct
  | .hinted => Key.hinted

theorem allowed (v : Mode) (words : List Felt) : guard v words = true ↔ Key.Allowed words := by
  cases v
  · exact Key.direct_iff words
  · exact Key.hinted_iff words

theorem width {v : Mode} {words : List Felt} (ok : guard v words = true) : words.length = 29 := by
  obtain ⟨p, rfl, _⟩ := (allowed v words).mp ok
  exact Packing.encode_length p

/-- Acceptance includes finite message sampling and the full product and norm tests. -/
def accepts : Mode → Felt → List Felt → List Felt → Prop
  | .direct => Public.DirectSHAKE Pairs.implementation
  | .hinted => Public.HintedSHAKE Pairs.implementation

/-- The array-returning query and the three transaction entry points have
different failure conventions. Both successful cases return the short string VALID. -/
inductive Result where
  /-- Successful return from an entry point, including a negative query result. -/
  | returned (value : Felt)
  /-- A transaction entry point rejects the signature. -/
  | invalidSignature

/-- The public felt encoding of VALID. -/
def valid : Felt := 0x56414c4944

/-- The query returns zero on a false decision. Transactions assert it. -/
def response (query : Bool) (accepted : Bool) : Result :=
  if accepted then .returned valid else if query then .returned 0 else .invalidSignature

/-- A completed verifier decision. Existence is conditional on termination.
The hash and signature come from transaction info or from the query arguments. -/
def Handles (v : Mode) (s : Storage) (query : Bool) (hash : Felt)
    (sig : List Felt) (result : Result) : Prop :=
  ∃ decision : Bool, (decision = true ↔ accepts v hash (read s) sig) ∧
    result = response query decision

theorem success (v : Mode) (s : Storage) (query : Bool) (hash : Felt) (sig : List Felt) :
    Handles v s query hash sig (.returned valid) ↔ accepts v hash (read s) sig := by
  constructor
  · rintro ⟨b, hb, eq⟩
    apply hb.mp
    cases b
    · have nz : valid ≠ 0 := by decide
      cases query <;> simp [response, nz] at eq
    · rfl
  · exact fun ok => ⟨true, iff_of_true rfl ok, rfl⟩

theorem failure (v : Mode) (s : Storage) (query : Bool) (hash : Felt) (sig : List Felt) :
    Handles v s query hash sig (if query then .returned 0 else .invalidSignature) ↔
      ¬ accepts v hash (read s) sig := by
  constructor
  · rintro ⟨b, hb, eq⟩ ok
    rw [hb.mpr ok] at eq
    have nz : (0 : Felt) ≠ valid := by decide
    cases query <;> simp [response, nz] at eq
  · exact fun bad => ⟨false, iff_of_false Bool.false_ne_true bad, rfl⟩

/-- The caller-supplied hash functions are shared between the two account
variants. Their cryptographic properties are immaterial to the simulation. -/
structure Domain where
  /-- Contract address used for self calls and acceptance messages. -/
  address : Felt
  /-- Compute the identifier recorded for a stored public key. -/
  guid : List Felt → Felt
  /-- Bind the address and current key identifier to the acceptance message. -/
  acceptanceHash : Felt → Felt → Felt

/-- Message the incoming key must authorize for the current account state. -/
def message (d : Domain) (s : Storage) : Felt := d.acceptanceHash d.address (d.guid (read s))

/-- Owner changes observed by a caller. -/
inductive Event where
  /-- A key with this identifier became the owner. -/
  | added (guid : Felt)
  /-- A key with this identifier ceased to be the owner. -/
  | removed (guid : Felt)

/-- Successful initialization and public-key changes. The trace lists the
oldest event first. Every new owner signs the hash bound to the current key. -/
inductive History (d : Domain) (v : Mode) : Storage → List Event → Prop
  /-- Initialize empty storage and announce the first key. -/
  | install {s key} : s.size = 0 → guard v key = true →
      History d v (write s key) [.added (d.guid key)]
  /-- Replace the key after a self call with a valid acceptance signature. -/
  | rotate {s log caller key sig} :
      History d v s log → caller = d.address → guard v key = true →
      accepts v (message d s) key sig → s.size = key.length →
      History d v (write s key) (log ++ [.removed (d.guid (read s)), .added (d.guid key)])

variable {d : Domain} {v : Mode} {s : Storage} {log : List Event}

/-- The length check at replacement succeeds for any new key that passes the guard. -/
theorem invariant (past : History d v s log) : s.size = 29 ∧ Key.Allowed (read s) := by
  cases past with
  | install _ ok | rotate _ _ ok _ _ =>
    rw [read_write]
    exact ⟨width ok, (allowed _ _).mp ok⟩

theorem can_replace (past : History d v s log) {key : List Felt} (ok : guard v key = true) :
    s.size = key.length :=
  (invariant past).1.trans (width ok).symm

/-- Every successful direct history has a hinted history with exactly
the same storage, including unused slots, and ordered ownership events. -/
theorem extend (past : History d .direct s log) : History d .hinted s log := by
  induction past with
  | install empty ok =>
    exact .install empty ((allowed _ _).mpr ((allowed _ _).mp ok))
  | @rotate s _ caller key sig _ auth ok checked len ih =>
    obtain ⟨extra, _, yes, _⟩ :=
      (Public.unique_extension_iff Pairs.stream_eq (message d s) key sig).mp checked
    exact .rotate ih auth ((allowed _ _).mpr ((allowed _ _).mp ok)) yes len

/-- A successful hinted history projects to the same visible direct history.
The witnesses consumed at each ownership change are the 31-word prefixes. -/
theorem project (past : History d .hinted s log) : History d .direct s log := by
  induction past with
  | install empty ok =>
    exact .install empty ((allowed _ _).mpr ((allowed _ _).mp ok))
  | @rotate s _ caller key sig _ auth ok checked len ih =>
    obtain ⟨_, data, parsed, _, small⟩ :=
      (Public.hinted_iff Pairs.stream_eq (message d s) key sig).mp checked
    have yes := (Public.direct_iff Pairs.stream_eq (message d s) key (sig.take 31)).mpr
      ⟨data, parsed, small⟩
    exact .rotate ih auth ((allowed _ _).mpr ((allowed _ _).mp ok)) yes len

theorem histories : History d .direct s log ↔ History d .hinted s log := ⟨extend, project⟩

/-- For any registered history and either API surface, accepting a direct
body is equivalent to accepting exactly one 29-felt extension. -/
theorem validation (past : History d v s log) (query : Bool) (hash : Felt) (body : List Felt) :
    Handles .direct s query hash body (.returned valid) ↔
      Key.Allowed (read s) ∧ ∃ suffix, List.length suffix = 29 ∧
        Handles .hinted s query hash (body ++ suffix) (.returned valid) ∧
        ∀ other, Handles .hinted s query hash (body ++ other) (.returned valid) → other = suffix := by
  simp only [success, (invariant past).2, true_and]
  exact Public.unique_extension_iff Pairs.stream_eq hash (read s) body

end HairyCairoSpec.Verify.Falcon.Account
