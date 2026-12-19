import HairyCairoSpec.Verify.FalconIntervals
import HairyCairoSpec.Verify.FalconInverse

/-! # Public verification with the fixed Falcon-512 arithmetic

The 512-entry forward graph, shifted two-channel packing, delayed inverse
field arithmetic and 29-felt coefficient codec are instantiated here.
The arithmetic and packing statements require no network, interval or
codec agreement assumptions.

The two SHAKE paths use a common challenge function. Its result can be
failure. Connecting the equations to Cairo execution, including the SHAKE
implementation, is a separate obligation. The theorems concern verifier
acceptance and make no cryptographic security claim.
-/

namespace HairyCairoSpec.Verify.Falcon.Fixed

open Packing RadixTwo LinearGraph

/-- Concrete field-valued calculations for the two paths. -/
def transform : Transform :=
  fromGraph graph checked_graph Cairo.onCoefficients Cairo.onProducts

/-- All five transform requirements for the fixed instance. -/
theorem transform_laws : Laws transform :=
  Cairo.field_graph_laws graph checked_graph (nodes checked_graph)

/-- The graph implements the raw equations before channel splitting. -/
theorem equations : Equations transform graph :=
  fromGraph_equations graph checked_graph Cairo.onCoefficients Cairo.onProducts

private theorem inverses : InverseLaws transform :=
  ⟨transform_laws.inverse_forward, transform_laws.forward_inverse, transform_laws.inverse_raw⟩

/-- The direct forward path agrees coefficient by coefficient with the
radix-two network that reduces after every butterfly. -/
theorem forward_eq (a : Poly) : transform.forward a = RadixTwo.forward a := by
  funext i
  exact Fin.ext ((equations.direct a i).trans (nodes checked_graph a i))

/-- Mathematical product using a separate reduction before inversion.
The public key is already in the transform domain. -/
def canonicalProduct (s key : Poly) : Poly :=
  RadixTwo.inverse (residues (rawProducts (RadixTwo.forward s) key))

/-- The direct path's 28-bit product input and deferred reductions
give the same polynomial as the canonical calculation. -/
theorem product_eq (s key : Poly) : product transform s key = canonicalProduct s key := by
  unfold product canonicalProduct
  rw [forward_eq]
  exact (Cairo.products_eq _).trans (RadixTwo.inverse_raw _)

/-- The full set of 32 field zero tests accepts precisely that product. -/
theorem check_iff (s key hint : Poly) :
    ProductCheck transform s key hint ↔ hint = canonicalProduct s key := by
  rw [productCheck_iff transform_laws, product_eq]

/-- The direct and hinted paths share the same inclusive norm test. -/
theorem direct_norm (s key : Poly) (m : Message) :
    Direct transform s key m ↔ norm s (canonicalProduct s key) m ≤ limit := by
  rw [direct_iff, product_eq]

/-- The hinted path also requires exact equality to the product. -/
theorem hinted_norm (s key hint : Poly) (m : Message) :
    Hinted transform s key hint m ↔
      hint = canonicalProduct s key ∧ norm s (canonicalProduct s key) m ≤ limit := by
  rw [verify_iff transform_laws, direct_norm, product_eq]

/-- A 60-felt signature passes exactly when its common body decodes,
the last 29 felts are the unique encoding of the canonical product,
and the centered squared norm is at most 34034726. -/
theorem acceptance (challenge : Challenge) (hash : Felt) (key sig : List Felt) :
    PublicHinted transform (codec challenge) hash key sig ↔
      sig.length = 60 ∧ ∃ d,
        decode (codec challenge) unpackDirect hash key (sig.take 31) = some d ∧
        sig.drop 31 = encode (canonicalProduct d.s d.key) ∧
        norm d.s (canonicalProduct d.s d.key) d.msg ≤ limit := by
  rw [release_iff equations (fits_of_check checked_graph) inverses]
  simp only [product_eq, direct_norm]

/-- A malformed or incorrect suffix cannot turn even a valid body into
an accepted hinted signature. No length precondition on the suffix. -/
theorem reject_wrong_suffix {challenge : Challenge} {hash : Felt}
    {key body suffix : List Felt} {d : Input} (len : body.length = 31)
    (decoded : decode (codec challenge) unpackDirect hash key body = some d)
    (wrong : suffix ≠ encode (canonicalProduct d.s d.key)) :
    ¬ PublicHinted transform (codec challenge) hash key (body ++ suffix) := by
  intro ok
  rw [acceptance, List.take_left' len, List.drop_left' len] at ok
  obtain ⟨_, other, same, correct, _⟩ := ok
  rw [decoded] at same
  have eq := Option.some.inj same
  subst other
  exact wrong correct

/-- The public direct predicate is equivalent to existence of exactly
one accepted extension. Uniqueness ranges over all lists of felts. -/
theorem unique_extension_iff (challenge : Challenge) (hash : Felt)
    (key body : List Felt) (len : body.length = 31) :
    PublicDirect transform (codec challenge) hash key body ↔
      ∃ suffix, List.length suffix = 29 ∧
        PublicHinted transform (codec challenge) hash key (body ++ suffix) ∧
        ∀ other, PublicHinted transform (codec challenge) hash key (body ++ other) →
          other = suffix := by
  have existsHint := release_exists_hint equations (fits_of_check checked_graph) inverses
    challenge hash key body len
  constructor
  · intro direct
    obtain ⟨suffix, count, good⟩ := existsHint.mpr direct
    refine ⟨suffix, count, good, ?_⟩
    intro other accept
    exact release_unique_hint equations (fits_of_check checked_graph) inverses
      challenge hash key body other suffix len accept good
  · rintro ⟨suffix, count, good, _⟩
    exact existsHint.mp ⟨suffix, count, good⟩

/-! ## Transfer at the code boundary

The hinted verifier consumes only the paired forward outputs. Agreement
on the raw field words alone suffices. For the direct verifier we instead
need agreement on the single-channel words and the inverse on products.
Neither transfer asks for agreement on verification outcomes.
-/

/-- Transfer to any bounded paired outputs with the same field equation,
without hypotheses on the implementation's direct or inverse transforms. -/
theorem paired_transfer {t : Transform}
    (words : ∀ a b i, Felt.ofNat' (t.pair a b i).val = pairWord (graph i) a b)
    (challenge : Challenge) (hash : Felt) (key sig : List Felt) :
    PublicHinted t (codec challenge) hash key sig ↔
      PublicHinted transform (codec challenge) hash key sig := by
  have same : t.pair = transform.pair := by
    funext a b i
    apply Fin.ext
    have eq := congrArg Fin.val ((words a b i).trans (equations.paired a b i).symm)
    rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (packed_layout (t.pair a b i)).1,
        Nat.mod_eq_of_lt (packed_layout (transform.pair a b i)).1] at eq
    exact eq
  simp only [PublicHinted, Hinted, productCheck_lanes, same]

/-- Transfer to any direct implementation with the same scalar reduction
and the same inverse on pointwise products. -/
theorem direct_transfer {t : Transform}
    (scalar : ∀ a i, (t.forward a i).val = (singleWord (graph i) a).val % q)
    (products : ∀ p, t.inverseRaw p = Cairo.onProducts p)
    (challenge : Challenge) (hash : Felt) (key sig : List Felt) :
    PublicDirect t (codec challenge) hash key sig ↔
      PublicDirect transform (codec challenge) hash key sig := by
  have same : t.forward = transform.forward := by
    funext a i
    exact Fin.ext ((scalar a i).trans (equations.direct a i).symm)
  have sameRaw : t.inverseRaw = transform.inverseRaw := funext products
  simp only [PublicDirect, Direct, product, same, sameRaw]

end HairyCairoSpec.Verify.Falcon.Fixed
