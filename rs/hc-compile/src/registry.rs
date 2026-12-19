//! Type and libfunc specialisation for the supported subset: what each concrete type is, how many
//! cells it occupies, and each concrete libfunc's signature (parameter types, branch outputs with
//! their reference kinds, and Sierra ap change).
//!
//! Signatures follow upstream `cairo-lang-sierra-2.19.6/src/extensions/modules/*.rs` and sizes
//! `cairo-lang-sierra-type-size-2.19.6/src/lib.rs` (cited, not copied). The subset is the one the
//! Haskell reference compiler supports (`hs/hc-sierra` `Registry`); a program that uses a libfunc
//! outside it is declined naming that libfunc.

mod circuit;
pub use circuit::CircuitOp;
mod starknet;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use hc_sierra::{FunctionId, GenericArg, LibfuncId, LongId, SierraProgram, TypeId, TypeInfo};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};

/// A half-open integer range `[lower, upper)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Range {
    /// Inclusive lower bound.
    pub lower: BigInt,
    /// Exclusive upper bound.
    pub upper: BigInt,
}

impl Range {
    /// `[lower, upper)`.
    pub fn new(lower: impl Into<BigInt>, upper: impl Into<BigInt>) -> Self {
        Self { lower: lower.into(), upper: upper.into() }
    }

    /// Number of values.
    pub fn size(&self) -> BigInt {
        &self.upper - &self.lower
    }

    /// Every well-typed operand has the same positive value.
    pub(crate) fn positive_singleton(&self) -> bool {
        self.lower > BigInt::zero() && self.upper == &self.lower + 1
    }

    /// Fits the range check builtin.
    pub fn is_small(&self) -> bool {
        self.size() <= u128_bound()
    }
}

/// `2^128`.
pub fn u128_bound() -> BigInt {
    BigInt::one() << 128
}

/// The STARK prime `2^251 + 17 * 2^192 + 1`.
pub fn prime() -> BigInt {
    (BigInt::one() << 251) + BigInt::from(17) * (BigInt::one() << 192) + 1
}

/// Upstream `EcPointType::BETA`.
pub(crate) fn ec_beta() -> BigInt {
    BigInt::parse_bytes(b"6f21413efbe40de150e596d72f7a8c5609ad26c15c915c1f4cdfcb99cee9e89", 16)
        .unwrap_or_default()
}

/// Unsigned widths.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum UintWidth {
    /// `u8`.
    U8,
    /// `u16`.
    U16,
    /// `u32`.
    U32,
    /// `u64`.
    U64,
    /// `u128`.
    U128,
}

const WIDTHS: [UintWidth; 5] =
    [UintWidth::U8, UintWidth::U16, UintWidth::U32, UintWidth::U64, UintWidth::U128];

impl UintWidth {
    /// `2^bits`.
    pub fn limit(self) -> BigInt {
        BigInt::one() << self.bits()
    }

    fn bits(self) -> u32 {
        match self {
            Self::U8 => 8,
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
            Self::U128 => 128,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
        }
    }

    fn wider(self) -> Option<Self> {
        match self {
            Self::U8 => Some(Self::U16),
            Self::U16 => Some(Self::U32),
            Self::U32 => Some(Self::U64),
            Self::U64 => Some(Self::U128),
            Self::U128 => None,
        }
    }
}

/// What a concrete type is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreType {
    /// Circuit metadata has no size. Runtime circuit objects have a fixed cell count.
    Circuit(Option<usize>),
    /// A zero-cell, non-duplicatable prepayment for a function.
    Coupon(FunctionId),
    /// `felt252`.
    Felt252,
    /// `u8` … `u128`.
    Uint(UintWidth),
    /// `i8` … `i128`.
    Sint(u32),
    /// A one-cell builtin pointer (`RangeCheck`, `GasBuiltin`, …).
    Builtin,
    /// `NonZero<T>`.
    NonZero(TypeId),
    /// `Snapshot<T>`.
    Snapshot(TypeId),
    /// `Uninitialized<T>`.
    Uninitialized(TypeId),
    /// `Box<T>`.
    Box(TypeId),
    /// `Array<T>`.
    Array,
    /// A checked pair of integers.
    IntRange,
    /// `Struct<ut, members…>`.
    Struct(Vec<TypeId>),
    /// `Enum<ut, variants…>`.
    Enum(Vec<TypeId>),
    /// `Const<T, data…>`.
    Const(TypeId, Vec<GenericArg>),
    /// `BoundedInt<lo, hi>`.
    BoundedInt(BigInt, BigInt),
    /// `U128MulGuarantee`.
    U128MulGuarantee,
    /// Unchecked 32-bit limb.
    U32Guarantee,
    /// `bytes31`.
    Bytes31,
    /// `Nullable<T>`.
    Nullable(TypeId),
    /// `EcPoint`.
    EcPoint,
    /// `EcState`.
    EcState,
    /// `Sha256StateHandle`.
    Sha256StateHandle,
    /// `Felt252Dict<T>`, `Felt252DictEntry<T>`: one pointer.
    Felt252Dict,
    /// `SquashedFelt252Dict<T>`: start and end.
    SquashedFelt252Dict,
}

/// A declared type.
#[derive(Debug, Clone)]
pub struct TypeEntry {
    /// What it is.
    pub core: CoreType,
    /// Declared properties.
    pub info: TypeInfo,
    /// Cells; `None` for types that are not storable.
    pub size: Option<usize>,
}

/// felt252 binary operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FeltOp {
    /// `+`.
    Add,
    /// `-`.
    Sub,
    /// `*`.
    Mul,
    /// `/`.
    Div,
}

/// The concrete libfuncs of the subset, with what compiling them needs.
#[derive(Debug, Clone)]
pub enum Kind {
    /// Circuit operation specialised against the gate graph.
    Circuit(CircuitOp),
    /// `felt252_{add,sub,mul,div}`.
    FeltBinOp(FeltOp),
    /// `felt252_{op}_const<c>`.
    FeltBinOpConst(FeltOp, BigInt),
    /// `felt252_const<c>`.
    FeltConst(BigInt),
    /// `felt252_is_zero`.
    FeltIsZero,
    /// `store_temp<T>`.
    StoreTemp(TypeId),
    /// `rename<T>`.
    Rename,
    /// `drop<T>`.
    Drop,
    /// `dup<T>`.
    Dup,
    /// `jump`.
    Jump,
    /// `branch_align`.
    BranchAlign,
    /// `enable_ap_tracking`.
    EnableApTracking,
    /// `disable_ap_tracking`.
    DisableApTracking,
    /// `revoke_ap_tracking`.
    RevokeApTracking,
    /// `function_call<f>`.
    FunctionCall(FunctionId),
    /// `const_as_immediate<C>`.
    ConstAsImmediate(TypeId),
    /// `struct_construct<S>`.
    StructConstruct,
    /// `struct_deconstruct<S>` and its snapshot form.
    StructDeconstruct(TypeId),
    /// `enum_init<E, i>`: variant index, variant count.
    EnumInit(usize, usize),
    /// `enum_match<E>` and its snapshot form.
    EnumMatch(TypeId),
    /// Sierra 1.10 dispatch, including the optional boxed selector load.
    /// Branch-specific AP deltas are shared by lowering and both solvers.
    EnumMatchV2 {
        /// Whether the argument is a pointer.
        boxed: bool,
        /// Unboxed branch types (with snapshots applied).
        fields: Vec<TypeId>,
        /// One AP delta per branch in variant order.
        deltas: Vec<usize>,
    },
    /// `uN_const<c>`.
    UintConst(BigInt),
    /// `uN_overflowing_add`.
    UintOverflowingAdd(UintWidth),
    /// `uN_overflowing_sub`.
    UintOverflowingSub(UintWidth),
    /// `uN_eq`.
    UintEq,
    /// `uN_is_zero`.
    UintIsZero,
    /// `uN_wide_mul` (N < 128).
    UintWideMul,
    /// `uN_safe_divmod`.
    UintDivmod(UintWidth),
    /// `uN_to_felt252`.
    UintToFelt,
    /// `u128_guarantee_mul`.
    U128GuaranteeMul,
    /// `u128_mul_guarantee_verify`.
    U128MulGuaranteeVerify,
    /// `upcast<A, B>`.
    Upcast,
    /// `downcast<A, B>`: to range (intersected), overflow above, overflow below.
    Downcast(Range, bool, bool),
    /// Full-field downcast. The success interval is intersected with the source range.
    FeltDowncast(Range),
    /// `snapshot_take<T>`.
    SnapshotTake,
    /// `unwrap_non_zero<T>`.
    UnwrapNonZero,
    /// `array_new<T>`.
    ArrayNew,
    /// `array_append<T>`: element type.
    ArrayAppend(TypeId),
    /// `withdraw_gas`.
    WithdrawGas,
    /// `withdraw_gas_all`.
    WithdrawGasAll,
    /// `redeposit_gas`.
    RedepositGas,
    /// `get_builtin_costs`.
    GetBuiltinCosts,
    /// `alloc_local<T>`.
    AllocLocal(TypeId),
    /// `store_local<T>`.
    StoreLocal(TypeId),
    /// `finalize_locals`.
    FinalizeLocals,
    /// `bounded_int_{add,sub,mul}`.
    BoundedIntOp(FeltOp),
    /// `bounded_int_trim_{min,max}`: the trimmed value.
    BoundedIntTrim(BigInt),
    /// `bounded_int_div_rem`: lhs and rhs ranges.
    BoundedIntDivRem(Range, Range),
    /// `bounded_int_constrain`: the boundary.
    BoundedIntConstrain(BigInt),
    /// `enum_from_bounded_int`: variant count.
    EnumFromBoundedInt(usize),
    /// `iN_overflowing_{add,sub}_impl`: operator, the type's minimum and maximum.
    SintOverflowing(FeltOp, BigInt, BigInt),
    /// `iN_diff`: the type's range size.
    SintDiff(BigInt),
    /// `bitwise` and `uN_bitwise`.
    Bitwise,
    /// `pedersen`.
    Pedersen,
    /// `hades_permutation`.
    HadesPermutation,
    /// `u256_safe_divmod`.
    U256Divmod,
    /// `u512_safe_divmod_by_u256`.
    U512DivmodU256,
    /// `u128s_from_felt252`.
    U128sFromFelt,
    /// `bool_not_impl`.
    BoolNot,
    /// `array_pop_front` and `array_snapshot_pop_front`: element type.
    ArrayPopFront(TypeId),
    /// `array_snapshot_pop_back`: element type.
    ArrayPopBack(TypeId),
    /// `array_get`: element type.
    ArrayGet(TypeId),
    /// `array_len`: element type.
    ArrayLen(TypeId),
    /// `array_slice`: element type.
    ArraySlice(TypeId),
    /// `unbox<T>`.
    Unbox,
    /// `const_as_box<C, segment>`: segment and const type.
    ConstAsBox(usize, TypeId),
    /// `null<T>`.
    Null,
    /// `nullable_from_box<T>`.
    NullableFromBox,
    /// `match_nullable<T>`.
    MatchNullable,
    /// Starknet storage base reduction modulo 2^251 - 256.
    StorageBase,
    /// Signed conversion with a half-open target interval.
    SintTryFromFelt(Range),
    /// Split u128 into four as yet unverified limbs.
    SplitU32,
    /// Consume a u32 limb guarantee.
    VerifyU32,
    /// Allocate a boxed value on the heap.
    IntoBox(TypeId),
    /// Recover a pointer to consecutive FP-relative cells.
    LocalIntoBox,
    /// Borrow a homogeneous boxed tuple as a span.
    SpanFromTuple(TypeId),
    /// Match a span by its exact cell length.
    TupleFromSpan(TypeId),
    /// Starknet test environment operation.
    Cheatcode(BigInt),
    /// Modular inversion with eight or two multiplication guarantees.
    U256Inv,
    /// Products, differences and sums over boolean discriminants.
    BoolAnd,
    BoolXor,
    BoolOr,
    /// Component pointers, parameterized by unboxed field types.
    StructBoxed(Vec<TypeId>),
    /// A linear pop discards an empty array.
    ArrayPopConsume(TypeId),
    /// Read the counter plus the remaining local wallet.
    UnspentGas,
    /// Move gas into and out of a linear reserve.
    ReserveGas,
    UtilizeGas,
    /// Observable debugging operations.
    DebugPrint,
    Trace(BigInt),
    /// A terminal branch with a deliberately unsatisfiable constraint.
    UnsafePanic,
    /// Boxed match, with variants in tag order.
    EnumBoxed(Vec<TypeId>),
    /// Construct and step a checked integer range.
    RangeNew,
    RangePop,
    /// Curve points use two felt cells, including the pair (0,0) at infinity.
    EcZero,
    EcIsZero,
    EcNeg,
    EcFromX,
    EcAdd,
    /// M31 and QM31 share one extension opcode.
    QmBinary(FeltOp),
    QmPack,
    QmUnpack,
    /// True for the final BLAKE2s block.
    Blake(bool),
    /// Pay for a future call.
    CouponBuy(FunctionId),
    /// Recover payment without calling.
    CouponRefund(FunctionId),
    /// Invoke a previously paid function.
    CouponCall(FunctionId),
    /// Size estimation using an explicit signature and whether the AP change is unknown.
    DummyCall(FunctionId, bool),
    /// Wide unsigned targets: bytes31, Starknet addresses and class hashes.
    WideTryFromFelt(u32),
    /// `u{8,16,32,64,128}_sqrt`.
    UintSqrt,
    /// `u256_sqrt`.
    U256Sqrt,
    /// `u256_is_zero`.
    U256IsZero,
    /// `u{8,16,32,64}_try_from_felt252`: upstream `build_felt252_range_reduction` onto
    /// `[0, limit)`.
    UintTryFromFelt(BigInt),
    /// `ec_point_try_new_nz`.
    EcTryNew,
    /// `ec_point_unwrap`.
    EcUnwrap,
    /// `ec_state_init`.
    EcStateInit,
    /// `ec_state_add_mul`.
    EcStateAddMul,
    /// `ec_state_try_finalize_nz`.
    EcStateFinalize,
    /// Upstream `build_syscalls`: the selector, the input sizes, the success output sizes and the
    /// `arg_size` of its `syscall_cost`.
    Syscall(&'static str, Vec<usize>, Vec<usize>, i64),
    /// `array_snapshot_multi_pop_front`: the popped size.
    ArrayMultiPop(usize, bool),
    /// `u128_byte_reverse`.
    U128ByteReverse,
    /// `felt252_dict_new<T>`.
    DictNew,
    /// `felt252_dict_squash<T>`.
    DictSquash,
    /// `felt252_dict_entry_get<T>`.
    DictEntryGet,
    /// `felt252_dict_entry_finalize<T>`.
    DictEntryFinalize,
}

/// Upstream `OutputVarReferenceInfo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefInfo {
    /// The same cells as parameter `i`.
    SameAsParam(usize),
    /// Part of parameter `i`.
    PartialParam(usize),
    /// A new temporary at stack index `k` of the branch.
    NewTempVar(usize),
    /// A new local variable.
    NewLocalVar,
    /// A deferred expression.
    Deferred,
    /// Plain derefs.
    SimpleDerefs,
    /// No cells.
    ZeroSized,
}

/// Upstream `SierraApChange`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SierraApChange {
    /// Unknown.
    Unknown,
    /// Known; `true` if only new variables are allocated (`new_vars_only`).
    Known(bool),
    /// `branch_align`.
    BranchAlign,
    /// A function call.
    FunctionCall,
}

/// One output of a branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutVar {
    /// Its type.
    pub ty: TypeId,
    /// How its cells relate to the inputs.
    pub reference: RefInfo,
}

/// One branch of a signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchSig {
    /// Outputs.
    pub vars: Vec<OutVar>,
    /// Sierra ap change.
    pub ap_change: SierraApChange,
}

/// A concrete libfunc signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    /// Parameter types.
    pub params: Vec<TypeId>,
    /// Branches.
    pub branches: Vec<BranchSig>,
    /// The branch that must fall through, if any.
    pub fallthrough: Option<usize>,
}

/// A specialised libfunc.
#[derive(Debug, Clone)]
pub struct Libfunc {
    /// Generic id.
    pub generic: String,
    /// What it is.
    pub kind: Kind,
    /// Its signature.
    pub sig: Signature,
}

/// Why a program cannot be compiled by the registry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RegistryError {
    /// A generic libfunc outside the subset, and the concrete libfunc's debug name.
    Unsupported(String, String),
    /// A type outside the subset.
    UnsupportedType(String),
    /// A concrete libfunc or type that cannot be specialised, and why.
    Specialization(String, String),
    /// A type the signature needs is not declared.
    MissingDeclaration(String),
}

impl fmt::Display for RegistryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported(g, name) => {
                write!(f, "unsupported libfunc {g} (first declared as {name})")
            }
            Self::UnsupportedType(name) => write!(f, "unsupported type {name}"),
            Self::Specialization(name, why) => write!(f, "cannot specialise {name}: {why}"),
            Self::MissingDeclaration(what) => write!(f, "missing type declaration for {what}"),
        }
    }
}

impl RegistryError {
    /// The program lies outside the subset (as opposed to being malformed).
    pub fn is_unsupported(&self) -> bool {
        matches!(self, Self::Unsupported(..) | Self::UnsupportedType(_))
    }
}

/// Every declared type and libfunc of a program, specialised.
#[derive(Debug, Clone)]
pub struct Registry {
    /// Types.
    pub types: BTreeMap<TypeId, TypeEntry>,
    by_long: BTreeMap<LongId, TypeId>,
    circuits: BTreeMap<TypeId, circuit::Layout>,
    /// Libfuncs.
    pub libfuncs: BTreeMap<LibfuncId, Libfunc>,
    entries: BTreeMap<FunctionId, usize>,
    /// Select the off-chain, six-range-check product verifier.
    pub(crate) compact_products: bool,
    /// Enable the singleton-divisor lowering after stock gas accounting.
    pub(crate) compact_divisions: bool,
}

const FIXED: &[&str] = &[
    "sha512_state_handle_init",
    "sha512_state_handle_digest",
    "class_hash_to_felt252",
    "storage_address_to_felt252",
    "contract_address_to_felt252",
    "class_hash_const",
    "storage_base_address_const",
    "contract_address_const",
    "contract_address_try_from_felt252",
    "class_hash_try_from_felt252",
    "storage_address_try_from_felt252",
    "storage_address_from_base",
    "storage_address_from_base_and_offset",
    "storage_base_address_from_felt252",
    "bytes31_const",
    "bounded_int_is_zero",
    "bounded_int_wrap_non_zero",
    "u128_to_u32_guarantees",
    "bounded_int_guarantee_verify",
    "into_box",
    "local_into_box",
    "box_forward_snapshot",
    "nullable_forward_snapshot",
    "span_from_tuple",
    "tuple_from_span",
    "cheatcode",
    "u256_guarantee_inv_mod_n",
    "bool_and_impl",
    "bool_or_impl",
    "bool_xor_impl",
    "bool_to_felt252",
    "squashed_felt252_dict_entries",
    "struct_boxed_deconstruct",
    "array_pop_front_consume",
    "array_snapshot_multi_pop_back",
    "get_available_gas",
    "get_unspent_gas",
    "gas_reserve_create",
    "gas_reserve_utilize",
    "print",
    "trace",
    "unsafe_panic",
    "enum_boxed_match",
    "int_range_try_new",
    "int_range_pop_front",
    "ec_point_zero",
    "ec_point_is_zero",
    "ec_neg",
    "ec_neg_nz",
    "ec_point_from_x_nz",
    "ec_state_add",
    "m31_add",
    "m31_sub",
    "m31_mul",
    "m31_div",
    "qm31_add",
    "qm31_sub",
    "qm31_mul",
    "qm31_div",
    "qm31_pack",
    "qm31_unpack",
    "qm31_const",
    "qm31_is_zero",
    "qm31_from_m31",
    "blake2s_compress",
    "blake2s_finalize",
    "blake2s_compress_guarantees",
    "blake2s_finalize_guarantees",
    "coupon_buy",
    "coupon_refund",
    "coupon_call",
    "dummy_function_call",
    "felt252_add",
    "felt252_sub",
    "felt252_mul",
    "felt252_div",
    "felt252_add_const",
    "felt252_sub_const",
    "felt252_mul_const",
    "felt252_div_const",
    "felt252_const",
    "felt252_is_zero",
    "store_temp",
    "rename",
    "drop",
    "dup",
    "jump",
    "branch_align",
    "enable_ap_tracking",
    "disable_ap_tracking",
    "revoke_ap_tracking",
    "function_call",
    "const_as_immediate",
    "struct_construct",
    "struct_deconstruct",
    "struct_snapshot_deconstruct",
    "enum_init",
    "enum_match",
    "enum_snapshot_match",
    "u128_guarantee_mul",
    "u128_mul_guarantee_verify",
    "upcast",
    "downcast",
    "snapshot_take",
    "unwrap_non_zero",
    "array_new",
    "array_append",
    "withdraw_gas",
    "withdraw_gas_all",
    "redeposit_gas",
    "get_builtin_costs",
    "alloc_local",
    "store_local",
    "finalize_locals",
    "bounded_int_add",
    "bounded_int_sub",
    "bounded_int_mul",
    "bounded_int_trim_min",
    "bounded_int_trim_max",
    "bounded_int_div_rem",
    "u512_safe_divmod_by_u256",
    "bounded_int_constrain",
    "enum_from_bounded_int",
    "bitwise",
    "pedersen",
    "hades_permutation",
    "u256_safe_divmod",
    "u128s_from_felt252",
    "bool_not_impl",
    "array_pop_front",
    "array_snapshot_pop_front",
    "array_snapshot_pop_back",
    "array_get",
    "array_len",
    "array_slice",
    "unbox",
    "const_as_box",
    "null",
    "nullable_from_box",
    "match_nullable",
    "bytes31_to_felt252",
    "bytes31_try_from_felt252",
    "u256_sqrt",
    "ec_point_try_new_nz",
    "ec_point_unwrap",
    "ec_state_init",
    "ec_state_add_mul",
    "ec_state_try_finalize_nz",
    "keccak_syscall",
    "u128_byte_reverse",
    "sha256_process_block_syscall",
    "sha256_state_handle_init",
    "sha256_state_handle_digest",
    "array_snapshot_multi_pop_front",
    "felt252_dict_new",
    "felt252_dict_squash",
    "felt252_dict_entry_get",
    "felt252_dict_entry_finalize",
    "u256_is_zero",
];
/// The generic libfunc ids this compiler implements.
pub fn supported_generic(g: &str) -> bool {
    // Keep the Sierra 1.10 extension separate from the 2.19.6 catalogue.
    g == "enum_match_v2"
        || FIXED.contains(&g)
        || circuit::IDS.contains(&g)
        || starknet::supports(g)
        || uint_op(g).is_some_and(|(w, op)| {
            !(w == UintWidth::U128
                && (op == "_wide_mul" || op == "_bitwise" || op == "_try_from_felt252"))
        })
        || sint_op(g).is_some_and(|(bits, op)| op != "_wide_mul" || bits != 128)
}

const UINT_SUFFIXES: [&str; 11] = [
    "_try_from_felt252",
    "_sqrt",
    "_const",
    "_overflowing_add",
    "_overflowing_sub",
    "_eq",
    "_is_zero",
    "_safe_divmod",
    "_to_felt252",
    "_wide_mul",
    "_bitwise",
];

/// `uN<suffix>` as its width and suffix.
fn uint_op(g: &str) -> Option<(UintWidth, &str)> {
    WIDTHS.iter().find_map(|&w| {
        let rest = g.strip_prefix(w.name())?;
        UINT_SUFFIXES.contains(&rest).then_some((w, rest))
    })
}

const SINT_WIDTHS: [u32; 5] = [8, 16, 32, 64, 128];

const SINT_SUFFIXES: [&str; 8] = [
    "_try_from_felt252",
    "_const",
    "_to_felt252",
    "_eq",
    "_diff",
    "_overflowing_add_impl",
    "_overflowing_sub_impl",
    "_wide_mul",
];

/// `iN<suffix>` as its width in bits and suffix.
fn sint_op(g: &str) -> Option<(u32, &str)> {
    SINT_WIDTHS.iter().find_map(|&b| {
        let rest = g.strip_prefix(&format!("i{b}"))?;
        SINT_SUFFIXES.contains(&rest).then_some((b, rest))
    })
}

/// `(min, max)` of `iN`.
fn sint_range(bits: u32) -> (BigInt, BigInt) {
    let h = BigInt::one() << (bits - 1);
    (-h.clone(), h - 1)
}

fn uint_of_bits(bits: u32) -> UintWidth {
    match bits {
        8 => UintWidth::U8,
        16 => UintWidth::U16,
        32 => UintWidth::U32,
        64 => UintWidth::U64,
        _ => UintWidth::U128,
    }
}

/// Upstream `UserTypeId::from_string` of the core types some signatures name, as the Sierra JSON
/// carries them (the 256-bit id, little-endian `u32` digits).
fn user_type(digits: [u32; 8]) -> GenericArg {
    let v = digits.iter().rev().fold(BigUint::zero(), |acc, d| (acc << 32_u32) + BigUint::from(*d));
    GenericArg::UserType(v)
}

fn u512_user_type() -> GenericArg {
    user_type([
        1_158_391_078,
        2_692_734_378,
        2_558_072_099,
        912_487_349,
        3_934_671_025,
        2_351_117_406,
        1_740_169_398,
        43_022_999,
    ])
}

fn bool_user_type() -> GenericArg {
    user_type([
        813_480_306,
        3_301_943_960,
        3_129_481_326,
        2_959_812_592,
        2_420_049_613,
        1_538_456_759,
        1_268_401_617,
        52_989_273,
    ])
}

fn tuple_user_type() -> GenericArg {
    user_type([
        1_380_714_691,
        777_545_161,
        640_624_565,
        3_564_344_830,
        2_506_258_596,
        2_515_665_124,
        462_026_948,
        49_159_723,
    ])
}

/// `core::array::Span::<core::integer::u64>`.
fn span_u64_user_type() -> GenericArg {
    user_type([
        3_082_017_974,
        2_927_166_734,
        1_067_241_451,
        3_378_371_656,
        3_561_475_128,
        1_645_978_648,
        3_158_719_889,
        66_595_236,
    ])
}

fn u256_user_type() -> GenericArg {
    user_type([
        1_436_093_362,
        3_199_161_217,
        137_809_529,
        1_090_733_744,
        1_992_983_881,
        3_635_953_396,
        3_091_818_690,
        39_726_244,
    ])
}

/// Upstream `BoundedIntDivRemAlgorithm`.
#[allow(clippy::enum_variant_names)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DivRemAlgorithm {
    /// The divisor is small.
    KnownSmallRhs,
    /// The quotient is small: its exclusive bound.
    KnownSmallQuotient(BigInt),
    /// The dividend is small: the ceiling of its bound's square root.
    KnownSmallLhs(BigInt),
}

/// Upstream `BoundedIntDivRemAlgorithm::try_new`.
pub fn div_rem_algorithm(lhs: &Range, rhs: &Range) -> Option<DivRemAlgorithm> {
    let q_max = (&lhs.upper - 1) / rhs.lower.clone().max(BigInt::one());
    if q_max >= u128_bound() || rhs.upper > u128_bound() + 1 {
        return None;
    }
    if &rhs.upper * u128_bound() < prime() {
        return Some(DivRemAlgorithm::KnownSmallRhs);
    }
    let q_upper = q_max + 1;
    if &q_upper * u128_bound() < prime() {
        return Some(DivRemAlgorithm::KnownSmallQuotient(q_upper));
    }
    let s = lhs.upper.sqrt();
    let root = if &s * &s == lhs.upper { s } else { s + 1 };
    (&root * u128_bound() < prime() && root < u128_bound())
        .then_some(DivRemAlgorithm::KnownSmallLhs(root))
}

const BUILTIN_TYPES: [&str; 21] = [
    "RangeCheck",
    "RangeCheck96",
    "Bitwise",
    "Pedersen",
    "Poseidon",
    "EcOp",
    "GasBuiltin",
    "GasReserve",
    "qm31",
    "BuiltinCosts",
    "SegmentArena",
    "System",
    "AddMod",
    "MulMod",
    "ContractAddress",
    "ClassHash",
    "StorageBaseAddress",
    "StorageAddress",
    "Secp256k1Point",
    "Secp256r1Point",
    "Sha512StateHandle",
];

/// `felt252_<op><suffix>` with an operator without `_`.
fn strip_felt<'a>(g: &'a str, suffix: &str) -> Option<&'a str> {
    let core = g.strip_prefix("felt252_")?.strip_suffix(suffix)?;
    (!core.contains('_')).then_some(core)
}

fn qm_op(id: &str) -> Option<FeltOp> {
    felt_op(id.strip_prefix("qm31_").or_else(|| id.strip_prefix("m31_"))?)
}

fn felt_op(op: &str) -> Option<FeltOp> {
    Some(match op {
        "add" => FeltOp::Add,
        "sub" => FeltOp::Sub,
        "mul" => FeltOp::Mul,
        "div" => FeltOp::Div,
        _ => return None,
    })
}

/// Additional AP cells on each arm of a Sierra 1.10 enum match.
fn match_ap_deltas(boxed: bool, count: usize) -> Vec<usize> {
    let initial = usize::from(boxed && count >= 2);
    if count < 3 {
        return vec![initial; count];
    }
    let mut deltas = Vec::with_capacity(count);
    let mut pending = vec![(count, initial)];
    while let Some((size, depth)) = pending.pop() {
        if size == 1 {
            deltas.push(depth);
        } else {
            pending.push((size - size / 2, depth + 1));
            pending.push((size / 2, depth + 1));
        }
    }
    deltas
}

/// Upstream `get_variant_selector`.
pub fn variant_selector(n: usize, i: usize) -> usize {
    if n <= 2 { i } else { (n - i) * 2 - 1 }
}

fn core_type(name: &str, long: &LongId) -> Result<CoreType, RegistryError> {
    use GenericArg::{Type, UserType, Value};
    let member = |a: &GenericArg| match a {
        Type(t) => Ok(*t),
        _ => Err(RegistryError::Specialization(
            name.to_owned(),
            "struct and enum members must be types".into(),
        )),
    };
    let args = long.args.as_slice();
    Ok(match (long.generic.as_str(), args) {
        ("Coupon", [GenericArg::UserFunc(f)]) => CoreType::Coupon(*f),
        ("felt252", []) => CoreType::Felt252,
        ("u8", []) => CoreType::Uint(UintWidth::U8),
        ("u16", []) => CoreType::Uint(UintWidth::U16),
        ("u32", []) => CoreType::Uint(UintWidth::U32),
        ("u64", []) => CoreType::Uint(UintWidth::U64),
        ("u128", []) => CoreType::Uint(UintWidth::U128),
        ("i8", []) => CoreType::Sint(8),
        ("i16", []) => CoreType::Sint(16),
        ("i32", []) => CoreType::Sint(32),
        ("i64", []) => CoreType::Sint(64),
        ("i128", []) => CoreType::Sint(128),
        (b, []) if BUILTIN_TYPES.contains(&b) => CoreType::Builtin,
        ("NonZero", [Type(t)]) => CoreType::NonZero(*t),
        ("Snapshot", [Type(t)]) => CoreType::Snapshot(*t),
        ("Uninitialized", [Type(t)]) => CoreType::Uninitialized(*t),
        ("Box", [Type(t)]) => CoreType::Box(*t),
        ("Array", [Type(_)]) => CoreType::Array,
        ("IntRange", [Type(_)]) => CoreType::IntRange,
        ("Struct", [UserType(_), ms @ ..]) => {
            CoreType::Struct(ms.iter().map(member).collect::<Result<_, _>>()?)
        }
        ("Enum", [UserType(_), vs @ ..]) => {
            CoreType::Enum(vs.iter().map(member).collect::<Result<_, _>>()?)
        }
        ("Const", [Type(t), rest @ ..]) => CoreType::Const(*t, rest.to_vec()),
        ("BoundedInt", [Value(lo), Value(hi)]) => CoreType::BoundedInt(lo.clone(), hi.clone()),
        ("BoundedIntGuarantee", [Value(lo), Value(hi)])
            if lo.is_zero() && *hi == BigInt::from(u32::MAX) =>
        {
            CoreType::U32Guarantee
        }
        ("U128MulGuarantee", []) => CoreType::U128MulGuarantee,
        ("bytes31", []) => CoreType::Bytes31,
        ("Nullable", [Type(t)]) => CoreType::Nullable(*t),
        ("EcPoint", []) => CoreType::EcPoint,
        ("EcState", []) => CoreType::EcState,
        ("Sha256StateHandle", []) => CoreType::Sha256StateHandle,
        ("Felt252Dict" | "Felt252DictEntry", [Type(_)]) => CoreType::Felt252Dict,
        ("SquashedFelt252Dict", [Type(_)]) => CoreType::SquashedFelt252Dict,
        _ => circuit::circuit_type(long)
            .ok_or_else(|| RegistryError::UnsupportedType(name.to_owned()))?,
    })
}

fn size_of(known: &BTreeMap<TypeId, TypeEntry>, core: &CoreType, info: TypeInfo) -> Option<usize> {
    let dep = |t: &TypeId| known.get(t).and_then(|e| e.size);
    match core {
        CoreType::Coupon(_) => Some(0),
        CoreType::Circuit(cells) => *cells,
        CoreType::Felt252
        | CoreType::Uint(_)
        | CoreType::Sint(_)
        | CoreType::Builtin
        | CoreType::Box(_)
        | CoreType::BoundedInt(..)
        | CoreType::U32Guarantee
        | CoreType::Bytes31
        | CoreType::Nullable(_)
        | CoreType::Sha256StateHandle
        | CoreType::Felt252Dict => Some(1),
        CoreType::Array
        | CoreType::IntRange
        | CoreType::EcPoint
        | CoreType::SquashedFelt252Dict => Some(2),
        CoreType::EcState => Some(3),
        CoreType::NonZero(t) | CoreType::Snapshot(t) | CoreType::Uninitialized(t) => dep(t),
        CoreType::U128MulGuarantee => Some(4),
        CoreType::Enum(vs) => {
            let sizes: Option<Vec<usize>> = vs.iter().map(dep).collect();
            Some(sizes?.into_iter().max().unwrap_or(0) + 1)
        }
        CoreType::Struct(ms) => {
            if info.storable {
                ms.iter().map(dep).sum()
            } else {
                None
            }
        }
        CoreType::Const(..) => None,
    }
}

fn range_of(core: &CoreType) -> Option<Range> {
    Some(match core {
        CoreType::Felt252 => Range::new(BigInt::one() - prime(), prime()),
        CoreType::Uint(w) => Range::new(0, w.limit()),
        CoreType::Sint(bits) => {
            let h = BigInt::one() << (bits - 1);
            Range::new(-h.clone(), h)
        }
        CoreType::BoundedInt(lo, hi) => Range::new(lo.clone(), hi + 1),
        CoreType::Bytes31 => Range::new(0, BigInt::one() << 248),
        _ => return None,
    })
}

const INTEGER_RANGE_ERROR: &str = "integer constant outside type range";

fn integer_constant<'a>(core: &CoreType, args: &'a [GenericArg]) -> Option<&'a BigInt> {
    let [GenericArg::Value(c)] = args else { return None };
    let range = range_of(core)?;
    (&range.lower <= c && c < &range.upper).then_some(c)
}

impl Registry {
    /// Builds the registry: rejects the first unsupported libfunc (in declaration order), then the
    /// first unsupported type.
    pub fn new(p: &SierraProgram) -> Result<Self, RegistryError> {
        if let Some(d) = p.libfuncs.iter().find(|d| !supported_generic(&d.long.generic)) {
            return Err(RegistryError::Unsupported(d.long.generic.clone(), p.libfunc_name(d.id)));
        }
        let mut types = BTreeMap::new();
        // CoreType::Builtin erases nominal distinctions, so retain the declaration ids.
        let mut addresses = BTreeSet::new();
        for d in &p.types {
            let name = p.type_name(d.id);
            let core = core_type(&name, &d.long)?;
            if matches!(d.long.generic.as_str(), "ClassHash" | "ContractAddress") {
                addresses.insert(d.id);
            }
            let info = d.info.ok_or_else(|| {
                RegistryError::Specialization(name.clone(), "missing declared_type_info".into())
            })?;
            let size = size_of(&types, &core, info);
            types.insert(d.id, TypeEntry { core, info, size });
        }
        let by_long = p.types.iter().map(|d| (d.long.clone(), d.id)).collect();
        let entries = p.functions.iter().map(|f| (f.id, f.entry)).collect();
        let mut registry = Self {
            types,
            by_long,
            circuits: circuit::layouts(p)?,
            libfuncs: BTreeMap::new(),
            entries,
            compact_products: false,
            compact_divisions: false,
        };
        // Validate raw literals before any Const is lowered to field cells.
        for (id, entry) in &registry.types {
            if let CoreType::Const(inner, args) = &entry.core {
                registry.check_constant(*inner, args, addresses.contains(inner)).map_err(
                    |why| RegistryError::Specialization(p.type_name(*id), why.to_owned()),
                )?;
            }
        }
        let mut libfuncs = BTreeMap::new();
        for d in &p.libfuncs {
            let lf = Specializer { r: &registry, p, name: p.libfunc_name(d.id), long: &d.long }
                .specialise()?;
            libfuncs.insert(d.id, lf);
        }
        registry.libfuncs = libfuncs;
        Ok(registry)
    }

    fn check_constant(
        &self,
        inner: TypeId,
        args: &[GenericArg],
        address: bool,
    ) -> Result<(), &'static str> {
        let core = |id| self.ty(id).map(|t| &t.core);
        match core(inner) {
            Some(t @ (CoreType::Uint(_) | CoreType::Sint(_) | CoreType::Bytes31)) => {
                integer_constant(t, args).map(|_| ()).ok_or(INTEGER_RANGE_ERROR)
            }
            Some(CoreType::Builtin) if address => match args {
                [GenericArg::Value(v)] if !v.is_negative() && *v < BigInt::one() << 251 => Ok(()),
                _ => Err("constant outside type range"),
            },
            Some(CoreType::NonZero(expected)) if core(*expected) == Some(&CoreType::Felt252) => {
                if let [GenericArg::Type(c)] = args
                    && let Some(CoreType::Const(actual, payload)) = core(*c)
                    && actual == expected
                    && let [GenericArg::Value(v)] = payload.as_slice()
                    && !(v % prime()).is_zero()
                {
                    return Ok(());
                }
                Err("invalid NonZero felt252 constant")
            }
            _ => Ok(()),
        }
    }

    /// A declared type.
    pub fn ty(&self, t: TypeId) -> Option<&TypeEntry> {
        self.types.get(&t)
    }

    /// Cells a type occupies.
    pub fn type_size(&self, t: TypeId) -> Option<usize> {
        self.ty(t).and_then(|e| e.size)
    }

    /// The values a numeric type can take (upstream `Range::from_type_info`).
    pub fn type_range(&self, t: TypeId) -> Option<Range> {
        self.ty(t).and_then(|e| range_of(&e.core))
    }

    /// A function's entry statement.
    pub fn function_entry(&self, f: FunctionId) -> Option<usize> {
        self.entries.get(&f).copied()
    }

    /// A specialised libfunc.
    pub fn libfunc(&self, l: LibfuncId) -> Option<&Libfunc> {
        self.libfuncs.get(&l)
    }

    /// The cells of a `Const<…>` type, laid out as upstream `extract_const_value`.
    pub fn const_values(&self, ty: TypeId) -> Result<Vec<BigInt>, String> {
        let entry = self.ty(ty).ok_or("unknown const type")?;
        let CoreType::Const(inner, args) = &entry.core else {
            return Err("unsupported const type".into());
        };
        let inner_entry = self.ty(*inner).ok_or("unknown const inner type")?;
        let mismatch = || "const data does not match the declared const type".to_owned();
        match (&inner_entry.core, args.as_slice()) {
            (CoreType::Struct(_), _) => {
                let mut out = Vec::new();
                for a in args {
                    let GenericArg::Type(t) = a else { return Err(mismatch()) };
                    out.extend(self.const_values(*t)?);
                }
                Ok(out)
            }
            (CoreType::Enum(variants), [GenericArg::Value(idx), GenericArg::Type(v)]) => {
                let i = usize::try_from(idx)
                    .ok()
                    .filter(|&i| i < variants.len())
                    .ok_or("const enum variant out of range")?;
                let full = inner_entry.size.ok_or("unsized enum")?;
                let vsize = self.type_size(variants[i]).ok_or("unsized variant")?;
                let mut out = vec![BigInt::from(variant_selector(variants.len(), i))];
                out.extend(std::iter::repeat_n(BigInt::zero(), full - vsize - 1));
                out.extend(self.const_values(*v)?);
                Ok(out)
            }
            (CoreType::NonZero(expected), [GenericArg::Type(t)]) => {
                if !matches!(self.ty(*t).map(|e| &e.core), Some(CoreType::Const(actual, _)) if actual == expected)
                {
                    return Err(mismatch());
                }
                let cells = self.const_values(*t)?;
                if cells.iter().all(|c| (c % prime()).is_zero()) {
                    return Err(mismatch());
                }
                Ok(cells)
            }
            (CoreType::EcPoint, [GenericArg::Value(x), GenericArg::Value(y)]) => {
                let p = prime();
                let range = &BigInt::ZERO..&p;
                if (x.is_zero() && y.is_zero())
                    || (range.contains(&x)
                        && range.contains(&y)
                        && ((y * y - x * x * x - x - ec_beta()) % p).is_zero())
                {
                    Ok(vec![x.clone(), y.clone()])
                } else {
                    Err(mismatch())
                }
            }
            (CoreType::EcPoint | CoreType::NonZero(_), _) => Err(mismatch()),
            (_, [GenericArg::Value(v)]) => Ok(vec![v.clone()]),
            _ => Err(mismatch()),
        }
    }
}

struct Specializer<'a> {
    r: &'a Registry,
    p: &'a SierraProgram,
    name: String,
    long: &'a LongId,
}

type Spec<T> = Result<T, RegistryError>;

fn non_branch(params: Vec<TypeId>, outs: Vec<OutVar>, ch: SierraApChange) -> Signature {
    Signature {
        params,
        branches: vec![BranchSig { vars: outs, ap_change: ch }],
        fallthrough: Some(0),
    }
}

fn out(ty: TypeId, reference: RefInfo) -> OutVar {
    OutVar { ty, reference }
}

fn cast_sig(from: TypeId, to: TypeId) -> Signature {
    non_branch(vec![from], vec![out(to, RefInfo::SameAsParam(0))], SierraApChange::Known(true))
}

fn withdraw_sig(params: Vec<TypeId>, rc: TypeId, gb: TypeId) -> Signature {
    Signature {
        params,
        branches: vec![
            BranchSig {
                vars: vec![out(rc, RefInfo::Deferred), out(gb, RefInfo::NewTempVar(0))],
                ap_change: SierraApChange::Known(false),
            },
            BranchSig {
                vars: vec![out(rc, RefInfo::Deferred), out(gb, RefInfo::SameAsParam(1))],
                ap_change: SierraApChange::Known(false),
            },
        ],
        fallthrough: Some(0),
    }
}

fn pop_sig(arr: TypeId, bx: TypeId, elem: RefInfo) -> Signature {
    Signature {
        params: vec![arr],
        branches: vec![
            BranchSig {
                vars: vec![out(arr, RefInfo::Deferred), out(bx, elem)],
                ap_change: SierraApChange::Known(false),
            },
            BranchSig {
                vars: vec![out(arr, RefInfo::SameAsParam(0))],
                ap_change: SierraApChange::Known(false),
            },
        ],
        fallthrough: Some(0),
    }
}

impl Specializer<'_> {
    fn bad<T>(&self, why: &str) -> Spec<T> {
        Err(RegistryError::Specialization(self.name.clone(), why.to_owned()))
    }

    fn generic(&self) -> &str {
        &self.long.generic
    }

    fn args(&self) -> &[GenericArg] {
        &self.long.args
    }

    fn unsupported<T>(&self) -> Spec<T> {
        Err(RegistryError::Unsupported(self.generic().to_owned(), self.name.clone()))
    }

    fn concrete(&self, g: &str, args: Vec<GenericArg>) -> Spec<TypeId> {
        let long = LongId { generic: g.to_owned(), args };
        self.r
            .by_long
            .get(&long)
            .copied()
            .ok_or_else(|| RegistryError::MissingDeclaration(format!("{}: {g}", self.name)))
    }

    fn felt(&self) -> Spec<TypeId> {
        self.concrete("felt252", vec![])
    }

    fn range_check(&self) -> Spec<TypeId> {
        self.concrete("RangeCheck", vec![])
    }

    fn non_zero(&self, t: TypeId) -> Spec<TypeId> {
        self.concrete("NonZero", vec![GenericArg::Type(t)])
    }

    fn entry(&self, t: TypeId) -> Spec<&TypeEntry> {
        self.r.ty(t).map_or_else(|| self.bad("unknown type argument"), Ok)
    }

    fn info(&self, t: TypeId) -> Spec<TypeInfo> {
        Ok(self.entry(t)?.info)
    }

    fn zero(&self, t: TypeId) -> Spec<bool> {
        Ok(self.info(t)?.zero_sized)
    }

    fn snapshot_of(&self, t: TypeId) -> Spec<TypeId> {
        if self.info(t)?.duplicatable {
            Ok(t)
        } else {
            self.concrete("Snapshot", vec![GenericArg::Type(t)])
        }
    }

    fn single(&self) -> Spec<TypeId> {
        match self.args() {
            [GenericArg::Type(t)] => Ok(*t),
            _ => self.bad("expected a single type argument"),
        }
    }

    fn two(&self) -> Spec<(TypeId, TypeId)> {
        match self.args() {
            [GenericArg::Type(a), GenericArg::Type(b)] => Ok((*a, *b)),
            _ => self.bad("expected two type arguments"),
        }
    }

    fn no_args(&self) -> Spec<()> {
        if self.args().is_empty() { Ok(()) } else { self.bad("expected no generic arguments") }
    }

    fn value(&self) -> Spec<BigInt> {
        match self.args() {
            [GenericArg::Value(c)] => Ok(c.clone()),
            _ => self.bad("expected a value argument"),
        }
    }

    fn machine_literal(&self, ty: &CoreType) -> Spec<Kind> {
        match integer_constant(ty, self.args()) {
            Some(value) => Ok(Kind::UintConst(value.clone())),
            None => self.bad(INTEGER_RANGE_ERROR),
        }
    }

    fn uint_of(&self, w: UintWidth) -> Spec<TypeId> {
        self.concrete(w.name(), vec![])
    }

    fn array_of(&self, t: TypeId) -> Spec<TypeId> {
        self.concrete("Array", vec![GenericArg::Type(t)])
    }

    fn box_of(&self, t: TypeId) -> Spec<TypeId> {
        self.concrete("Box", vec![GenericArg::Type(t)])
    }

    fn nullable_of(&self, t: TypeId) -> Spec<TypeId> {
        self.concrete("Nullable", vec![GenericArg::Type(t)])
    }

    fn bounded_int(&self, lo: BigInt, hi: BigInt) -> Spec<TypeId> {
        self.concrete("BoundedInt", vec![GenericArg::Value(lo), GenericArg::Value(hi)])
    }

    fn sint_of(&self, bits: u32) -> Spec<TypeId> {
        self.concrete(&format!("i{bits}"), vec![])
    }

    fn u256(&self) -> Spec<TypeId> {
        let u = self.uint_of(UintWidth::U128)?;
        self.concrete("Struct", vec![u256_user_type(), GenericArg::Type(u), GenericArg::Type(u)])
    }

    fn bool_ty(&self) -> Spec<TypeId> {
        let unit = self.concrete("Struct", vec![tuple_user_type()])?;
        self.concrete(
            "Enum",
            vec![bool_user_type(), GenericArg::Type(unit), GenericArg::Type(unit)],
        )
    }

    /// `NonZero<T>`'s `T`, if `t` is one.
    fn nz_inner(&self, t: TypeId) -> Spec<Option<TypeId>> {
        Ok(match &self.entry(t)?.core {
            CoreType::NonZero(inner) => Some(*inner),
            _ => None,
        })
    }

    /// Two numeric type arguments and their ranges.
    fn bounded_args(&self) -> Spec<(TypeId, TypeId, Range, Range)> {
        let (lhs, rhs) = self.two()?;
        Ok((lhs, rhs, self.range_of_type(lhs)?, self.range_of_type(rhs)?))
    }

    /// `bounded_int_constrain<T, b>`: the type, the boundary, `NonZero`'s inner type and the range.
    fn constrain_args(&self) -> Spec<(TypeId, BigInt, Option<TypeId>, Range)> {
        match self.args() {
            [GenericArg::Type(t), GenericArg::Value(b)] => {
                let inner = self.nz_inner(*t)?;
                let rng = self.range_of_type(inner.unwrap_or(*t))?;
                if !(rng.lower < *b && *b < rng.upper) {
                    return self.bad("boundary outside the range");
                }
                Ok((*t, b.clone(), inner, rng))
            }
            _ => self.bad("expected a type and a boundary"),
        }
    }

    /// `bounded_int_trim_{min,max}<T>`: the type, the result's bounds and the trimmed value.
    fn trim_args(&self, is_max: bool) -> Spec<(TypeId, BigInt, BigInt, BigInt)> {
        let t = self.single()?;
        let r = self.range_of_type(t)?;
        Ok(if is_max {
            (t, r.lower.clone(), &r.upper - 2, &r.upper - 1)
        } else {
            (t, &r.lower + 1, &r.upper - 1, r.lower.clone())
        })
    }

    fn boxed_fields(&self, t: TypeId) -> Spec<Vec<TypeId>> {
        match self.entry(t)?.core {
            CoreType::Snapshot(inner) => {
                self.struct_members(inner)?.into_iter().map(|ty| self.snapshot_of(ty)).collect()
            }
            _ => self.struct_members(t),
        }
    }

    fn struct_members(&self, t: TypeId) -> Spec<Vec<TypeId>> {
        match &self.entry(t)?.core {
            CoreType::Struct(ms) => Ok(ms.clone()),
            _ => self.bad("not a struct"),
        }
    }

    fn match_v2(&self) -> Spec<(bool, Vec<TypeId>)> {
        let t = self.single()?;
        match self.entry(t)?.core {
            CoreType::Box(inner) => Ok((true, self.boxed_variants(inner)?)),
            _ => Ok((false, self.boxed_variants(t)?)),
        }
    }

    fn boxed_variants(&self, t: TypeId) -> Spec<Vec<TypeId>> {
        match self.entry(t)?.core {
            CoreType::Snapshot(inner) => {
                self.enum_variants(inner)?.into_iter().map(|ty| self.snapshot_of(ty)).collect()
            }
            _ => self.enum_variants(t),
        }
    }

    fn enum_variants(&self, t: TypeId) -> Spec<Vec<TypeId>> {
        match &self.entry(t)?.core {
            CoreType::Enum(vs) => Ok(vs.clone()),
            _ => self.bad("not an enum"),
        }
    }

    fn range_of_type(&self, t: TypeId) -> Spec<Range> {
        self.r.type_range(t).map_or_else(|| self.bad("not a numeric type"), Ok)
    }

    fn coupon_function(&self) -> Spec<FunctionId> {
        let t = self.single()?;
        match self.entry(t)?.core {
            CoreType::Coupon(id) if self.r.function_entry(id).is_some() => Ok(id),
            _ => self.bad("expected a coupon for a declared function"),
        }
    }

    /// The size estimator encodes the parameter and return types as two counted lists.
    /// Check each count against the remaining arguments before allocating or slicing.
    fn dummy_types(&self, at: &mut usize) -> Spec<Vec<TypeId>> {
        let Some(GenericArg::Value(n)) = self.args().get(*at) else {
            return self.bad("missing dummy type count");
        };
        *at += 1;
        let Ok(n) = usize::try_from(n) else {
            return self.bad("invalid dummy type count");
        };
        if n > self.args().len() - *at {
            return self.bad("truncated dummy signature");
        }
        let types = self.args()[*at..*at + n]
            .iter()
            .map(|arg| {
                let GenericArg::Type(t) = arg else {
                    return self.bad("expected a dummy signature type");
                };
                self.entry(*t)?;
                Ok(*t)
            })
            .collect::<Spec<_>>()?;
        *at += n;
        Ok(types)
    }

    fn dummy_target(&self) -> Spec<(FunctionId, bool)> {
        match self.args() {
            [GenericArg::UserFunc(f), GenericArg::Value(ap), ..]
                if self.r.function_entry(*f).is_some() =>
            {
                Ok((*f, !ap.is_zero()))
            }
            _ => self.bad("expected a dummy function target and ap change"),
        }
    }

    fn function(&self) -> Spec<&hc_sierra::Function> {
        match self.args() {
            [GenericArg::UserFunc(f)] => self
                .p
                .functions
                .iter()
                .find(|x| x.id == *f)
                .map_or_else(|| self.bad("unknown function"), Ok),
            _ => self.bad("expected a user function"),
        }
    }

    /// From, to, the intersected to-range, overflow above, overflow below.
    fn downcast_ranges(&self) -> Spec<(TypeId, TypeId, Range, bool, bool)> {
        let (from, to) = self.two()?;
        let from_r = self.range_of_type(from)?;
        let to_r0 = self.range_of_type(to)?;
        let lo = from_r.lower.clone().max(to_r0.lower);
        let hi = from_r.upper.clone().min(to_r0.upper);
        if lo >= hi {
            return self.bad("empty downcast range");
        }
        let to_r = Range::new(lo, hi);
        if !to_r.is_small() {
            return self.bad("downcast target is not a small range");
        }
        // The complementary interval uses validate_under_limit2. Its
        // decomposition requires a strict bound on the destination width.
        let field_cast = from_r.size() >= prime() && to_r.size() < prime() % u128::MAX;
        if !from_r.is_small() && !field_cast {
            return self.bad("unsupported downcast interval");
        }
        let same = from == to && from_r.lower.is_zero();
        let above = same || to_r.upper < from_r.upper;
        let below = !same && to_r.lower > from_r.lower;
        Ok((from, to, to_r, above, below))
    }

    fn specialise(&self) -> Spec<Libfunc> {
        if circuit::IDS.contains(&self.generic()) {
            return self.circuit();
        }
        if let Some(call) = self.system_call() {
            return call;
        }
        Ok(Libfunc {
            generic: self.generic().to_owned(),
            kind: self.kind()?,
            sig: self.signature()?,
        })
    }

    #[allow(clippy::too_many_lines)]
    fn kind(&self) -> Spec<Kind> {
        let g = self.generic();
        if let Some(o) = strip_felt(g, "").and_then(felt_op) {
            self.no_args()?;
            return Ok(Kind::FeltBinOp(o));
        }
        if let Some(o) = strip_felt(g, "_const").and_then(felt_op) {
            let c = self.value()?;
            if o == FeltOp::Div && (&c % prime()).is_zero() {
                return self.bad("division by the zero constant");
            }
            return Ok(Kind::FeltBinOpConst(o, c));
        }
        Ok(match g {
            "storage_base_address_const"
            | "contract_address_const"
            | "class_hash_const"
            | "bytes31_const" => {
                let value = self.value()?;
                let limit = match g {
                    "bytes31_const" => BigInt::one() << 248,
                    "storage_base_address_const" => (BigInt::one() << 251) - 256,
                    _ => BigInt::one() << 251,
                };
                if value.is_negative() || value >= limit {
                    return self.bad("constant outside type range");
                }
                Kind::UintConst(value)
            }
            "sha512_state_handle_init"
            | "sha512_state_handle_digest"
            | "contract_address_to_felt252"
            | "storage_address_to_felt252"
            | "class_hash_to_felt252"
            | "storage_address_from_base" => {
                self.no_args()?;
                Kind::UintToFelt
            }
            "storage_address_from_base_and_offset" => {
                self.no_args()?;
                Kind::BoundedIntOp(FeltOp::Add)
            }
            "storage_base_address_from_felt252" => {
                self.no_args()?;
                Kind::StorageBase
            }
            "class_hash_try_from_felt252"
            | "contract_address_try_from_felt252"
            | "storage_address_try_from_felt252" => {
                self.no_args()?;
                Kind::WideTryFromFelt(251)
            }
            "bounded_int_is_zero" | "bounded_int_wrap_non_zero" => {
                let range = self.range_of_type(self.single()?)?;
                let has_zero = !range.lower.is_positive() && range.upper.is_positive();
                if g == "bounded_int_is_zero" && has_zero {
                    Kind::UintIsZero
                } else if g == "bounded_int_wrap_non_zero"
                    && !has_zero
                    && range.lower > -prime()
                    && range.upper <= prime()
                {
                    Kind::Upcast
                } else {
                    return self.bad("invalid interval for bounded zero operation");
                }
            }
            "u128_to_u32_guarantees" => {
                self.no_args()?;
                Kind::SplitU32
            }
            "bounded_int_guarantee_verify" => {
                if !matches!(self.args(), [GenericArg::Value(lo),GenericArg::Value(hi)] if lo.is_zero() && *hi == BigInt::from(u32::MAX))
                {
                    return self.bad("expected u32 guarantee bounds");
                }
                Kind::VerifyU32
            }
            "into_box" => Kind::IntoBox(self.single()?),
            "local_into_box" => {
                self.single()?;
                Kind::LocalIntoBox
            }
            "span_from_tuple" => Kind::SpanFromTuple(self.single()?),
            "tuple_from_span" => Kind::TupleFromSpan(self.single()?),
            "cheatcode" => Kind::Cheatcode(self.value()?),
            "u256_guarantee_inv_mod_n" => {
                self.no_args()?;
                Kind::U256Inv
            }
            "bool_and_impl" | "bool_or_impl" | "bool_xor_impl" | "bool_to_felt252" => {
                self.no_args()?;
                match g {
                    "bool_and_impl" => Kind::BoolAnd,
                    "bool_or_impl" => Kind::BoolOr,
                    "bool_xor_impl" => Kind::BoolXor,
                    _ => Kind::Upcast,
                }
            }
            "squashed_felt252_dict_entries" => {
                self.single()?;
                Kind::Upcast
            }
            "struct_boxed_deconstruct" => Kind::StructBoxed(self.boxed_fields(self.single()?)?),
            "array_pop_front_consume" => Kind::ArrayPopConsume(self.single()?),
            "get_available_gas"
            | "get_unspent_gas"
            | "gas_reserve_create"
            | "gas_reserve_utilize"
            | "print"
            | "unsafe_panic" => {
                self.no_args()?;
                match g {
                    "get_available_gas" => Kind::Dup,
                    "get_unspent_gas" => Kind::UnspentGas,
                    "gas_reserve_create" => Kind::ReserveGas,
                    "gas_reserve_utilize" => Kind::UtilizeGas,
                    "print" => Kind::DebugPrint,
                    _ => Kind::UnsafePanic,
                }
            }
            "trace" => Kind::Trace(self.value()?),
            "enum_boxed_match" => Kind::EnumBoxed(self.boxed_variants(self.single()?)?),
            "int_range_try_new" | "int_range_pop_front" => {
                let t = self.single()?;
                if !matches!(
                    self.entry(t)?.core,
                    CoreType::Uint(_) | CoreType::Sint(_) | CoreType::BoundedInt(..)
                ) {
                    return self.bad("expected an integer range");
                }
                if g == "int_range_pop_front" {
                    Kind::RangePop
                } else if self.range_of_type(t)?.size() <= u128_bound() {
                    Kind::RangeNew
                } else {
                    return self.bad("integer range exceeds 128 bits");
                }
            }
            "ec_point_zero" | "ec_point_is_zero" | "ec_neg" | "ec_neg_nz"
            | "ec_point_from_x_nz" | "ec_state_add" => {
                self.no_args()?;
                match g {
                    "ec_point_zero" => Kind::EcZero,
                    "ec_point_is_zero" => Kind::EcIsZero,
                    "ec_point_from_x_nz" => Kind::EcFromX,
                    "ec_state_add" => Kind::EcAdd,
                    _ => Kind::EcNeg,
                }
            }
            "blake2s_compress"
            | "blake2s_finalize"
            | "blake2s_compress_guarantees"
            | "blake2s_finalize_guarantees" => {
                self.no_args()?;
                Kind::Blake(g.starts_with("blake2s_finalize"))
            }
            "qm31_const" => {
                if self.args().len() != 4 {
                    return self.bad("expected four m31 digits");
                }
                let mut packed = BigInt::zero();
                for arg in self.args().iter().rev() {
                    let GenericArg::Value(d) = arg else {
                        return self.bad("expected an m31 digit");
                    };
                    if d < &BigInt::zero() || d >= &BigInt::from(i32::MAX) {
                        return self.bad("m31 digit out of range");
                    }
                    packed = (packed << 36) + d;
                }
                Kind::FeltConst(packed)
            }
            "qm31_pack" | "qm31_unpack" | "qm31_from_m31" | "qm31_is_zero" => {
                self.no_args()?;
                match g {
                    "qm31_pack" => Kind::QmPack,
                    "qm31_unpack" => Kind::QmUnpack,
                    "qm31_from_m31" => Kind::Upcast,
                    _ => Kind::FeltIsZero,
                }
            }
            _ if let Some(op) = qm_op(g) => {
                self.no_args()?;
                Kind::QmBinary(op)
            }
            "coupon_buy" => Kind::CouponBuy(self.coupon_function()?),
            "coupon_refund" => Kind::CouponRefund(self.coupon_function()?),
            "coupon_call" => Kind::CouponCall(self.function()?.id),
            "dummy_function_call" => {
                let (f, unknown) = self.dummy_target()?;
                Kind::DummyCall(f, unknown)
            }
            "felt252_const" => Kind::FeltConst(self.value()?),
            "felt252_is_zero" => {
                self.no_args()?;
                Kind::FeltIsZero
            }
            "store_temp" => Kind::StoreTemp(self.single()?),
            "rename" | "box_forward_snapshot" | "nullable_forward_snapshot" => {
                self.single()?;
                Kind::Rename
            }
            "drop" => {
                self.single()?;
                Kind::Drop
            }
            "dup" => {
                self.single()?;
                Kind::Dup
            }
            "jump"
            | "branch_align"
            | "enable_ap_tracking"
            | "disable_ap_tracking"
            | "revoke_ap_tracking"
            | "u128_guarantee_mul"
            | "u128_mul_guarantee_verify" => {
                self.no_args()?;
                match g {
                    "jump" => Kind::Jump,
                    "branch_align" => Kind::BranchAlign,
                    "enable_ap_tracking" => Kind::EnableApTracking,
                    "disable_ap_tracking" => Kind::DisableApTracking,
                    "revoke_ap_tracking" => Kind::RevokeApTracking,
                    "u128_guarantee_mul" => Kind::U128GuaranteeMul,
                    _ => Kind::U128MulGuaranteeVerify,
                }
            }
            "function_call" => Kind::FunctionCall(self.function()?.id),
            "const_as_immediate" => Kind::ConstAsImmediate(self.single()?),
            "struct_construct" => {
                self.single()?;
                Kind::StructConstruct
            }
            "struct_deconstruct" | "struct_snapshot_deconstruct" => {
                Kind::StructDeconstruct(self.single()?)
            }
            "enum_init" => match self.args() {
                [GenericArg::Type(e), GenericArg::Value(i)] => {
                    let vs = self.enum_variants(*e)?;
                    match usize::try_from(i).ok().filter(|&i| i < vs.len()) {
                        Some(i) => Kind::EnumInit(i, vs.len()),
                        None => return self.bad("enum index out of range"),
                    }
                }
                _ => return self.bad("expected an enum type and an index"),
            },
            "enum_match_v2" => {
                let (boxed, fields) = self.match_v2()?;
                let deltas = match_ap_deltas(boxed, fields.len());
                Kind::EnumMatchV2 { boxed, fields, deltas }
            }
            "enum_match" | "enum_snapshot_match" => Kind::EnumMatch(self.single()?),
            "upcast" => {
                let (from, to) = self.two()?;
                let fr = self.range_of_type(from)?;
                let tr = self.range_of_type(to)?;
                if !(tr.lower <= fr.lower && fr.upper <= tr.upper) {
                    return self.bad("not an upcast");
                }
                Kind::Upcast
            }
            "downcast" => {
                let (from, _, to, above, below) = self.downcast_ranges()?;
                if self.range_of_type(from)?.is_small() {
                    Kind::Downcast(to, above, below)
                } else {
                    Kind::FeltDowncast(to)
                }
            }
            "snapshot_take" => {
                self.single()?;
                Kind::SnapshotTake
            }
            "unwrap_non_zero" => {
                self.single()?;
                Kind::UnwrapNonZero
            }
            "array_new" => {
                self.single()?;
                Kind::ArrayNew
            }
            "array_append" => Kind::ArrayAppend(self.single()?),
            "withdraw_gas"
            | "withdraw_gas_all"
            | "redeposit_gas"
            | "get_builtin_costs"
            | "finalize_locals"
            | "bitwise"
            | "pedersen"
            | "hades_permutation"
            | "u256_safe_divmod"
            | "u512_safe_divmod_by_u256"
            | "u128s_from_felt252"
            | "bool_not_impl"
            | "bytes31_to_felt252"
            | "bytes31_try_from_felt252" => {
                self.no_args()?;
                match g {
                    "withdraw_gas" => Kind::WithdrawGas,
                    "withdraw_gas_all" => Kind::WithdrawGasAll,
                    "redeposit_gas" => Kind::RedepositGas,
                    "get_builtin_costs" => Kind::GetBuiltinCosts,
                    "finalize_locals" => Kind::FinalizeLocals,
                    "bitwise" => Kind::Bitwise,
                    "pedersen" => Kind::Pedersen,
                    "hades_permutation" => Kind::HadesPermutation,
                    "u256_safe_divmod" => Kind::U256Divmod,
                    "u512_safe_divmod_by_u256" => Kind::U512DivmodU256,
                    "u128s_from_felt252" => Kind::U128sFromFelt,
                    "bool_not_impl" => Kind::BoolNot,
                    "bytes31_to_felt252" => Kind::UintToFelt,
                    _ => Kind::WideTryFromFelt(248),
                }
            }
            "u256_sqrt"
            | "u256_is_zero"
            | "ec_point_try_new_nz"
            | "ec_point_unwrap"
            | "ec_state_init"
            | "ec_state_add_mul"
            | "ec_state_try_finalize_nz"
            | "keccak_syscall"
            | "sha256_process_block_syscall"
            | "sha256_state_handle_init"
            | "sha256_state_handle_digest"
            | "u128_byte_reverse" => {
                self.no_args()?;
                match g {
                    "u256_sqrt" => Kind::U256Sqrt,
                    "u256_is_zero" => Kind::U256IsZero,
                    "ec_point_try_new_nz" => Kind::EcTryNew,
                    "ec_point_unwrap" => Kind::EcUnwrap,
                    "ec_state_init" => Kind::EcStateInit,
                    "ec_state_add_mul" => Kind::EcStateAddMul,
                    "ec_state_try_finalize_nz" => Kind::EcStateFinalize,
                    "keccak_syscall" => Kind::Syscall("Keccak", vec![2], vec![2], 2),
                    "sha256_process_block_syscall" => {
                        Kind::Syscall("Sha256ProcessBlock", vec![1, 1], vec![1], 2)
                    }
                    // `build_identity`, no cost, no ap change: an integer's `to_felt252`.
                    "sha256_state_handle_init" | "sha256_state_handle_digest" => Kind::UintToFelt,
                    _ => Kind::U128ByteReverse,
                }
            }
            "felt252_dict_new"
            | "felt252_dict_squash"
            | "felt252_dict_entry_get"
            | "felt252_dict_entry_finalize" => {
                self.single()?;
                match g {
                    "felt252_dict_new" => Kind::DictNew,
                    "felt252_dict_squash" => Kind::DictSquash,
                    "felt252_dict_entry_get" => Kind::DictEntryGet,
                    _ => Kind::DictEntryFinalize,
                }
            }
            "array_snapshot_multi_pop_front" | "array_snapshot_multi_pop_back" => {
                let popped = self.single()?;
                self.fixed_array_elem(popped)?;
                match self.r.type_size(popped) {
                    Some(n) if n > 0 => Kind::ArrayMultiPop(n, g.ends_with("_back")),
                    _ => return self.bad("empty or unsized popped type"),
                }
            }
            "alloc_local" => Kind::AllocLocal(self.single()?),
            "store_local" => Kind::StoreLocal(self.single()?),
            "bounded_int_add" => {
                self.bounded_args()?;
                Kind::BoundedIntOp(FeltOp::Add)
            }
            "bounded_int_sub" => {
                self.bounded_args()?;
                Kind::BoundedIntOp(FeltOp::Sub)
            }
            "bounded_int_mul" => {
                self.two()?;
                Kind::BoundedIntOp(FeltOp::Mul)
            }
            "bounded_int_trim_min" => Kind::BoundedIntTrim(self.trim_args(false)?.3),
            "bounded_int_trim_max" => Kind::BoundedIntTrim(self.trim_args(true)?.3),
            "bounded_int_div_rem" => {
                let (_, _, lr, rr) = self.bounded_args()?;
                Kind::BoundedIntDivRem(lr, rr)
            }
            "bounded_int_constrain" => Kind::BoundedIntConstrain(self.constrain_args()?.1),
            "enum_from_bounded_int" => {
                Kind::EnumFromBoundedInt(self.enum_variants(self.single()?)?.len())
            }
            "array_pop_front" | "array_snapshot_pop_front" => Kind::ArrayPopFront(self.single()?),
            "array_snapshot_pop_back" => Kind::ArrayPopBack(self.single()?),
            "array_get" => Kind::ArrayGet(self.single()?),
            "array_len" => Kind::ArrayLen(self.single()?),
            "array_slice" => Kind::ArraySlice(self.single()?),
            "unbox" => {
                self.single()?;
                Kind::Unbox
            }
            "const_as_box" => match self.args() {
                [GenericArg::Type(c), GenericArg::Value(seg)] => {
                    let seg = usize::try_from(seg).map_err(|_| {
                        RegistryError::Specialization(self.name.clone(), "segment".into())
                    })?;
                    Kind::ConstAsBox(seg, *c)
                }
                _ => return self.bad("expected a const type and a segment"),
            },
            "null" => {
                self.single()?;
                Kind::Null
            }
            "nullable_from_box" => {
                self.single()?;
                Kind::NullableFromBox
            }
            "match_nullable" => {
                self.single()?;
                Kind::MatchNullable
            }
            _ => {
                if let Some((bits, op)) = sint_op(g) {
                    let (lo, hi) = sint_range(bits);
                    if op == "_const" {
                        return self.machine_literal(&CoreType::Sint(bits));
                    }
                    self.no_args()?;
                    return Ok(match op {
                        "_to_felt252" => Kind::UintToFelt,
                        "_eq" => Kind::UintEq,
                        "_wide_mul" if bits != 128 => Kind::UintWideMul,
                        "_try_from_felt252" => Kind::SintTryFromFelt(Range::new(lo, hi + 1)),
                        "_diff" => Kind::SintDiff(hi - lo + 1),
                        "_overflowing_add_impl" => Kind::SintOverflowing(FeltOp::Add, lo, hi),
                        "_overflowing_sub_impl" => Kind::SintOverflowing(FeltOp::Sub, lo, hi),
                        _ => return self.unsupported(),
                    });
                }
                match uint_op(g) {
                    Some((w, "_const")) => return self.machine_literal(&CoreType::Uint(w)),
                    Some((w, op)) => {
                        self.no_args()?;
                        match op {
                            "_overflowing_add" => Kind::UintOverflowingAdd(w),
                            "_overflowing_sub" => Kind::UintOverflowingSub(w),
                            "_eq" => Kind::UintEq,
                            "_is_zero" => Kind::UintIsZero,
                            "_wide_mul" if w != UintWidth::U128 => Kind::UintWideMul,
                            "_safe_divmod" => Kind::UintDivmod(w),
                            "_to_felt252" => Kind::UintToFelt,
                            "_bitwise" if w != UintWidth::U128 => Kind::Bitwise,
                            "_sqrt" => Kind::UintSqrt,
                            "_try_from_felt252" if w != UintWidth::U128 => {
                                Kind::UintTryFromFelt(w.limit())
                            }
                            _ => return self.unsupported(),
                        }
                    }
                    None => return self.unsupported(),
                }
            }
        })
    }

    /// Upstream `fixed_size_array_ty` boxed: `Box<[uN; n]>`.
    fn fixed_array_box(&self, width: UintWidth, n: usize) -> Spec<TypeId> {
        let u = self.uint_of(width)?;
        let mut args = vec![tuple_user_type()];
        args.extend(std::iter::repeat_n(GenericArg::Type(u), n));
        let t = self.concrete("Struct", args)?;
        self.box_of(t)
    }

    /// Upstream `validate_tuple_and_fetch_ty`: a tuple of one repeated member type.
    fn fixed_array_elem(&self, t: TypeId) -> Spec<TypeId> {
        match &self.entry(t)?.core {
            CoreType::Struct(ms) if !ms.is_empty() && ms.iter().all(|m| *m == ms[0]) => Ok(ms[0]),
            _ => self.bad("expected a tuple of a single repeated type"),
        }
    }

    /// Upstream `SyscallGenericLibfunc`'s signature: gas and system, then the inputs; success
    /// returns the outputs, failure a revert reason.
    fn syscall_sig(&self, ins: &[TypeId], outs: &[TypeId]) -> Spec<Signature> {
        let gb = self.concrete("GasBuiltin", vec![])?;
        let sys = self.concrete("System", vec![])?;
        let reason = self.array_of(self.felt()?)?;
        let mut params = vec![gb, sys];
        params.extend_from_slice(ins);
        let mut ok = vec![out(gb, RefInfo::Deferred), out(sys, RefInfo::Deferred)];
        ok.extend(outs.iter().map(|t| out(*t, RefInfo::Deferred)));
        let failure = vec![
            out(gb, RefInfo::Deferred),
            out(sys, RefInfo::Deferred),
            out(reason, RefInfo::Deferred),
        ];
        Ok(Signature {
            params,
            branches: vec![
                BranchSig { vars: ok, ap_change: SierraApChange::Known(false) },
                BranchSig { vars: failure, ap_change: SierraApChange::Known(false) },
            ],
            fallthrough: Some(0),
        })
    }

    fn m31(&self) -> Spec<TypeId> {
        self.bounded_int(BigInt::zero(), BigInt::from(i32::MAX - 1))
    }

    fn u32_guarantee(&self) -> Spec<TypeId> {
        self.concrete(
            "BoundedIntGuarantee",
            vec![GenericArg::Value(BigInt::zero()), GenericArg::Value(BigInt::from(u32::MAX))],
        )
    }

    fn try_felt_sig(&self, ty: TypeId) -> Spec<Signature> {
        use RefInfo::{Deferred, SameAsParam};
        let rc = self.range_check()?;
        let branch = |vars| BranchSig { vars, ap_change: SierraApChange::Known(false) };
        Ok(Signature {
            params: vec![rc, self.felt()?],
            branches: vec![
                branch(vec![out(rc, Deferred), out(ty, SameAsParam(1))]),
                branch(vec![out(rc, Deferred)]),
            ],
            fallthrough: Some(0),
        })
    }

    fn is_zero_sig(&self, t: TypeId) -> Spec<Signature> {
        let nz = self.non_zero(t)?;
        Ok(Signature {
            params: vec![t],
            branches: vec![
                BranchSig { vars: vec![], ap_change: SierraApChange::Known(true) },
                BranchSig {
                    vars: vec![out(nz, RefInfo::SameAsParam(0))],
                    ap_change: SierraApChange::Known(true),
                },
            ],
            fallthrough: Some(0),
        })
    }

    fn overflowing(&self, t: TypeId, wrapping: RefInfo) -> Spec<Signature> {
        let rc = self.range_check()?;
        Ok(Signature {
            params: vec![rc, t, t],
            branches: vec![
                BranchSig {
                    vars: vec![out(rc, RefInfo::Deferred), out(t, RefInfo::NewTempVar(0))],
                    ap_change: SierraApChange::Known(false),
                },
                BranchSig {
                    vars: vec![out(rc, RefInfo::Deferred), out(t, wrapping)],
                    ap_change: SierraApChange::Known(false),
                },
            ],
            fallthrough: Some(0),
        })
    }

    fn bitwise_sig(&self, t: TypeId) -> Spec<Signature> {
        let bw = self.concrete("Bitwise", vec![])?;
        let o = out(t, RefInfo::Deferred);
        Ok(non_branch(
            vec![bw, t, t],
            vec![out(bw, RefInfo::Deferred), o, o, o],
            SierraApChange::Known(true),
        ))
    }

    fn return_vars(&self, tys: &[TypeId]) -> Spec<Vec<OutVar>> {
        let mut k = 0;
        let mut outs = Vec::with_capacity(tys.len());
        for &t in tys {
            if self.zero(t)? {
                outs.push(out(t, RefInfo::ZeroSized));
            } else {
                outs.push(out(t, RefInfo::NewTempVar(k)));
                k += 1;
            }
        }
        Ok(outs)
    }

    #[allow(clippy::too_many_lines, clippy::many_single_char_names)]
    fn signature(&self) -> Spec<Signature> {
        use RefInfo::{
            Deferred, NewLocalVar, NewTempVar, PartialParam, SameAsParam, SimpleDerefs, ZeroSized,
        };
        use SierraApChange::Known;
        let g = self.generic();
        if let Some(o) = strip_felt(g, "").and_then(felt_op) {
            let f = self.felt()?;
            let second = if o == FeltOp::Div { self.non_zero(f)? } else { f };
            let r = if o == FeltOp::Div { NewTempVar(0) } else { Deferred };
            return Ok(non_branch(vec![f, second], vec![out(f, r)], Known(true)));
        }
        if let Some(o) = strip_felt(g, "_const").and_then(felt_op) {
            let f = self.felt()?;
            let r = if o == FeltOp::Div { NewTempVar(0) } else { Deferred };
            return Ok(non_branch(vec![f], vec![out(f, r)], Known(true)));
        }
        let partial = |z: bool| if z { ZeroSized } else { PartialParam(0) };
        Ok(match g {
            "felt252_const" => non_branch(vec![], vec![out(self.felt()?, Deferred)], Known(true)),
            "felt252_is_zero" => self.is_zero_sig(self.felt()?)?,
            "store_temp" => {
                let t = self.single()?;
                let i = self.info(t)?;
                if !i.storable {
                    return self.bad("type is not storable");
                }
                let r = if i.zero_sized { ZeroSized } else { NewTempVar(0) };
                non_branch(vec![t], vec![out(t, r)], Known(true))
            }
            "rename" => {
                let t = self.single()?;
                cast_sig(t, t)
            }
            "drop" => {
                let t = self.single()?;
                if !self.info(t)?.droppable {
                    return self.bad("type is not droppable");
                }
                non_branch(vec![t], vec![], Known(true))
            }
            "dup" => {
                let t = self.single()?;
                if !self.info(t)?.duplicatable {
                    return self.bad("type is not duplicatable");
                }
                non_branch(
                    vec![t],
                    vec![out(t, SameAsParam(0)), out(t, SameAsParam(0))],
                    Known(true),
                )
            }
            "jump" => Signature {
                params: vec![],
                branches: vec![BranchSig { vars: vec![], ap_change: Known(true) }],
                fallthrough: None,
            },
            "branch_align" => non_branch(vec![], vec![], SierraApChange::BranchAlign),
            "enable_ap_tracking" | "disable_ap_tracking" => non_branch(vec![], vec![], Known(true)),
            "revoke_ap_tracking" => non_branch(vec![], vec![], SierraApChange::Unknown),
            "function_call" | "coupon_call" => {
                let f = self.function()?;
                let mut params = f.param_types.clone();
                if g == "coupon_call" {
                    params.push(self.concrete("Coupon", vec![GenericArg::UserFunc(f.id)])?);
                }
                non_branch(params, self.return_vars(&f.ret_types)?, SierraApChange::FunctionCall)
            }
            "coupon_buy" => non_branch(vec![], vec![out(self.single()?, ZeroSized)], Known(true)),
            "coupon_refund" => non_branch(vec![self.single()?], vec![], Known(true)),
            "dummy_function_call" => {
                let (_, unknown) = self.dummy_target()?;
                let mut at = 2;
                let params = self.dummy_types(&mut at)?;
                let returns = self.dummy_types(&mut at)?;
                if at != self.args().len() {
                    return self.bad("trailing dummy signature arguments");
                }
                let ap = if unknown { SierraApChange::Unknown } else { Known(false) };
                non_branch(params, self.return_vars(&returns)?, ap)
            }
            "const_as_immediate" => {
                let c = self.single()?;
                match &self.entry(c)?.core {
                    CoreType::Const(inner, _) => {
                        non_branch(vec![], vec![out(*inner, Deferred)], Known(true))
                    }
                    _ => return self.bad("not a const type"),
                }
            }
            "struct_construct" => {
                let s = self.single()?;
                let ms = self.struct_members(s)?;
                let zs: Vec<bool> = ms.iter().map(|&m| self.zero(m)).collect::<Spec<_>>()?;
                let non_zero: Vec<usize> =
                    zs.iter().enumerate().filter(|(_, z)| !**z).map(|(i, _)| i).collect();
                let r = if self.zero(s)? {
                    ZeroSized
                } else if let [i] = non_zero.as_slice() {
                    SameAsParam(*i)
                } else {
                    Deferred
                };
                non_branch(ms, vec![out(s, r)], Known(true))
            }
            "struct_deconstruct" => {
                let s = self.single()?;
                let ms = self.struct_members(s)?;
                let outs =
                    ms.iter().map(|&m| Ok(out(m, partial(self.zero(m)?)))).collect::<Spec<_>>()?;
                non_branch(vec![s], outs, Known(true))
            }
            "struct_snapshot_deconstruct" => {
                let s = self.single()?;
                let ms = self.struct_members(s)?;
                let sn = self.snapshot_of(s)?;
                let outs = ms
                    .iter()
                    .map(|&m| Ok(out(self.snapshot_of(m)?, partial(self.zero(m)?))))
                    .collect::<Spec<_>>()?;
                non_branch(vec![sn], outs, Known(true))
            }
            "enum_init" => match self.args() {
                [GenericArg::Type(e), GenericArg::Value(i)] => {
                    let vs = self.enum_variants(*e)?;
                    let i = usize::try_from(i).map_err(|_| {
                        RegistryError::Specialization(self.name.clone(), "enum index".into())
                    })?;
                    non_branch(vec![vs[i]], vec![out(*e, Deferred)], Known(true))
                }
                _ => return self.bad("expected an enum type and an index"),
            },
            "enum_match_v2" => {
                let (boxed, fields) = self.match_v2()?;
                let count = fields.len();
                let new_vars_only = count < if boxed { 2 } else { 3 };
                let branches = fields
                    .into_iter()
                    .map(|ty| {
                        let var = if boxed {
                            out(self.box_of(ty)?, Deferred)
                        } else {
                            out(ty, partial(self.zero(ty)?))
                        };
                        Ok(BranchSig { vars: vec![var], ap_change: Known(new_vars_only) })
                    })
                    .collect::<Spec<_>>()?;
                Signature {
                    params: vec![self.single()?],
                    branches,
                    fallthrough: (count > 0).then_some(0),
                }
            }
            "enum_match" | "enum_snapshot_match" => {
                let e = self.single()?;
                let vs = self.enum_variants(e)?;
                let snapshot = g == "enum_snapshot_match";
                let param = if snapshot { self.snapshot_of(e)? } else { e };
                let branches = vs
                    .iter()
                    .map(|&v| {
                        let ty = if snapshot { self.snapshot_of(v)? } else { v };
                        Ok(BranchSig {
                            vars: vec![out(ty, partial(self.zero(v)?))],
                            ap_change: Known(true),
                        })
                    })
                    .collect::<Spec<_>>()?;
                Signature {
                    params: vec![param],
                    branches,
                    fallthrough: if vs.is_empty() { None } else { Some(0) },
                }
            }
            "u128_guarantee_mul" => {
                let u = self.uint_of(UintWidth::U128)?;
                let gty = self.concrete("U128MulGuarantee", vec![])?;
                non_branch(
                    vec![u, u],
                    vec![out(u, NewTempVar(0)), out(u, NewTempVar(1)), out(gty, SimpleDerefs)],
                    Known(true),
                )
            }
            "u128_mul_guarantee_verify" => {
                let rc = self.range_check()?;
                let gty = self.concrete("U128MulGuarantee", vec![])?;
                non_branch(vec![rc, gty], vec![out(rc, Deferred)], Known(false))
            }
            "upcast" => {
                let (a, b) = self.two()?;
                cast_sig(a, b)
            }
            "downcast" => {
                let (from, to, ..) = self.downcast_ranges()?;
                let rc = self.range_check()?;
                Signature {
                    params: vec![rc, from],
                    branches: vec![
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(to, SameAsParam(1))],
                            ap_change: Known(false),
                        },
                        BranchSig { vars: vec![out(rc, Deferred)], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "snapshot_take" => {
                let t = self.single()?;
                let s = self.snapshot_of(t)?;
                non_branch(
                    vec![t],
                    vec![out(t, SameAsParam(0)), out(s, SameAsParam(0))],
                    Known(true),
                )
            }
            "unwrap_non_zero" => {
                let t = self.single()?;
                cast_sig(self.non_zero(t)?, t)
            }
            "array_new" => {
                let t = self.single()?;
                let a = self.concrete("Array", vec![GenericArg::Type(t)])?;
                non_branch(vec![], vec![out(a, SimpleDerefs)], Known(false))
            }
            "array_append" => {
                let t = self.single()?;
                let a = self.concrete("Array", vec![GenericArg::Type(t)])?;
                non_branch(vec![a, t], vec![out(a, Deferred)], Known(true))
            }
            "withdraw_gas" => {
                let rc = self.range_check()?;
                let gb = self.concrete("GasBuiltin", vec![])?;
                withdraw_sig(vec![rc, gb], rc, gb)
            }
            "withdraw_gas_all" => {
                let rc = self.range_check()?;
                let gb = self.concrete("GasBuiltin", vec![])?;
                let bc = self.concrete("BuiltinCosts", vec![])?;
                withdraw_sig(vec![rc, gb, bc], rc, gb)
            }
            "redeposit_gas" => {
                let gb = self.concrete("GasBuiltin", vec![])?;
                non_branch(vec![gb], vec![out(gb, Deferred)], Known(false))
            }
            "get_builtin_costs" => {
                let bc = self.concrete("BuiltinCosts", vec![])?;
                non_branch(vec![], vec![out(bc, Deferred)], Known(false))
            }
            "alloc_local" => {
                let t = self.single()?;
                let z = self.zero(t)?;
                let u = self.concrete("Uninitialized", vec![GenericArg::Type(t)])?;
                non_branch(
                    vec![],
                    vec![out(u, if z { ZeroSized } else { NewLocalVar })],
                    Known(true),
                )
            }
            "store_local" => {
                let t = self.single()?;
                let i = self.info(t)?;
                if !i.storable {
                    return self.bad("type is not storable");
                }
                let u = self.concrete("Uninitialized", vec![GenericArg::Type(t)])?;
                let r = if i.zero_sized { ZeroSized } else { NewLocalVar };
                non_branch(vec![u, t], vec![out(t, r)], Known(true))
            }
            "finalize_locals" | "trace" => non_branch(vec![], vec![], Known(false)),
            "bounded_int_add" | "bounded_int_sub" => {
                let (lhs, rhs, lr, rr) = self.bounded_args()?;
                let (lo, hi) = if g == "bounded_int_add" {
                    (&lr.lower + &rr.lower, (&lr.upper - 1) + (&rr.upper - 1))
                } else {
                    (&lr.lower - (&rr.upper - 1), (&lr.upper - 1) - &rr.lower)
                };
                let res = self.bounded_int(lo, hi)?;
                non_branch(vec![lhs, rhs], vec![out(res, Deferred)], Known(true))
            }
            "bounded_int_mul" => {
                let (lhs, rhs) = self.two()?;
                let ln = self.nz_inner(lhs)?;
                let rn = self.nz_inner(rhs)?;
                if ln.is_some() != rn.is_some() {
                    return self.bad("mixed NonZero operands");
                }
                let lr = self.range_of_type(ln.unwrap_or(lhs))?;
                let rr = self.range_of_type(rn.unwrap_or(rhs))?;
                let (l0, l1) = (lr.lower.clone(), &lr.upper - 1);
                let (r0, r1) = (rr.lower.clone(), &rr.upper - 1);
                let extremes = [&l0 * &r0, &l0 * &r1, &l1 * &r0, &l1 * &r1];
                let lo = extremes.iter().min().cloned().unwrap_or_default();
                let hi = extremes.iter().max().cloned().unwrap_or_default();
                let res = self.bounded_int(lo, hi)?;
                let o = if ln.is_none() { res } else { self.non_zero(res)? };
                non_branch(vec![lhs, rhs], vec![out(o, Deferred)], Known(true))
            }
            "bounded_int_trim_min" | "bounded_int_trim_max" => {
                let (t, lo, hi, trimmed) = self.trim_args(g == "bounded_int_trim_max")?;
                let res = self.bounded_int(lo, hi)?;
                let ch = Known(trimmed.is_zero());
                Signature {
                    params: vec![t],
                    branches: vec![
                        BranchSig { vars: vec![], ap_change: ch },
                        BranchSig { vars: vec![out(res, SameAsParam(0))], ap_change: ch },
                    ],
                    fallthrough: Some(0),
                }
            }
            "bounded_int_div_rem" => {
                let (lhs, rhs, lr, rr) = self.bounded_args()?;
                if lr.lower.is_negative() || rr.lower.is_negative() {
                    return self.bad("negative div_rem operand");
                }
                if div_rem_algorithm(&lr, &rr).is_none() {
                    return self.bad("no div_rem algorithm");
                }
                if rr.upper < BigInt::from(2) {
                    return self.bad("div_rem by a range below 2");
                }
                let q_min = &lr.lower / (&rr.upper - 1);
                let q_max = (&lr.upper - 1) / rr.lower.clone().max(BigInt::one());
                let rc = self.range_check()?;
                let nz = self.non_zero(rhs)?;
                let q = self.bounded_int(q_min, q_max)?;
                let r = self.bounded_int(BigInt::zero(), &rr.upper - 2)?;
                non_branch(
                    vec![rc, lhs, nz],
                    vec![out(rc, Deferred), out(q, SimpleDerefs), out(r, SimpleDerefs)],
                    Known(false),
                )
            }
            "bounded_int_constrain" => {
                let (t, b, inner, rng) = self.constrain_args()?;
                let rc = self.range_check()?;
                let branch = |lo: BigInt, hi: BigInt| -> Spec<BranchSig> {
                    let res0 = self.bounded_int(lo, hi - 1)?;
                    let res = if inner.is_none() { res0 } else { self.non_zero(res0)? };
                    Ok(BranchSig {
                        vars: vec![out(rc, Deferred), out(res, SameAsParam(1))],
                        ap_change: Known(false),
                    })
                };
                Signature {
                    params: vec![rc, t],
                    branches: vec![
                        branch(rng.lower.clone(), b.clone())?,
                        branch(b, rng.upper.clone())?,
                    ],
                    fallthrough: Some(0),
                }
            }
            "enum_from_bounded_int" => {
                let e = self.single()?;
                let n = self.enum_variants(e)?.len();
                let input = self.bounded_int(BigInt::zero(), BigInt::from(n) - 1)?;
                if n <= 2 {
                    cast_sig(input, e)
                } else {
                    non_branch(vec![input], vec![out(e, Deferred)], Known(false))
                }
            }
            "bitwise" => self.bitwise_sig(self.uint_of(UintWidth::U128)?)?,
            "pedersen" => {
                let p = self.concrete("Pedersen", vec![])?;
                let f = self.felt()?;
                non_branch(vec![p, f, f], vec![out(p, Deferred), out(f, Deferred)], Known(true))
            }
            "hades_permutation" => {
                let p = self.concrete("Poseidon", vec![])?;
                let f = self.felt()?;
                non_branch(
                    vec![p, f, f, f],
                    vec![out(p, Deferred), out(f, Deferred), out(f, Deferred), out(f, Deferred)],
                    Known(true),
                )
            }
            "u256_safe_divmod" => {
                let rc = self.range_check()?;
                let u = self.u256()?;
                let nz = self.non_zero(u)?;
                let gty = self.concrete("U128MulGuarantee", vec![])?;
                non_branch(
                    vec![rc, u, nz],
                    vec![
                        out(rc, Deferred),
                        out(u, SimpleDerefs),
                        out(u, SimpleDerefs),
                        out(gty, SimpleDerefs),
                    ],
                    Known(false),
                )
            }
            "u512_safe_divmod_by_u256" => {
                let rc = self.range_check()?;
                let u = self.u256()?;
                let nz = self.non_zero(u)?;
                let w = self.uint_of(UintWidth::U128)?;
                let u512 = self.concrete(
                    "Struct",
                    vec![
                        u512_user_type(),
                        GenericArg::Type(w),
                        GenericArg::Type(w),
                        GenericArg::Type(w),
                        GenericArg::Type(w),
                    ],
                )?;
                let gty = self.concrete("U128MulGuarantee", vec![])?;
                let mut vars =
                    vec![out(rc, Deferred), out(u512, SimpleDerefs), out(u, SimpleDerefs)];
                vars.extend(std::iter::repeat_n(out(gty, SimpleDerefs), 5));
                non_branch(vec![rc, u512, nz], vars, Known(false))
            }
            "u128s_from_felt252" => {
                let rc = self.range_check()?;
                let f = self.felt()?;
                let u = self.uint_of(UintWidth::U128)?;
                Signature {
                    params: vec![rc, f],
                    branches: vec![
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(u, SameAsParam(1))],
                            ap_change: Known(false),
                        },
                        BranchSig {
                            vars: vec![
                                out(rc, Deferred),
                                out(u, NewTempVar(0)),
                                out(u, NewTempVar(1)),
                            ],
                            ap_change: Known(false),
                        },
                    ],
                    fallthrough: Some(0),
                }
            }
            "bool_not_impl" => {
                let b = self.bool_ty()?;
                non_branch(vec![b], vec![out(b, Deferred)], Known(false))
            }
            "array_pop_front" => {
                let t = self.single()?;
                pop_sig(self.array_of(t)?, self.box_of(t)?, PartialParam(0))
            }
            "array_snapshot_pop_front" | "array_snapshot_pop_back" => {
                let t = self.single()?;
                let sa = self.snapshot_of(self.array_of(t)?)?;
                let bx = self.box_of(self.snapshot_of(t)?)?;
                pop_sig(
                    sa,
                    bx,
                    if g == "array_snapshot_pop_front" { PartialParam(0) } else { Deferred },
                )
            }
            "array_get" => {
                let t = self.single()?;
                let rc = self.range_check()?;
                let sa = self.snapshot_of(self.array_of(t)?)?;
                let idx = self.uint_of(UintWidth::U32)?;
                let bx = self.box_of(self.snapshot_of(t)?)?;
                Signature {
                    params: vec![rc, sa, idx],
                    branches: vec![
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(bx, Deferred)],
                            ap_change: Known(false),
                        },
                        BranchSig { vars: vec![out(rc, Deferred)], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "array_len" => {
                let t = self.single()?;
                let sa = self.snapshot_of(self.array_of(t)?)?;
                let idx = self.uint_of(UintWidth::U32)?;
                non_branch(vec![sa], vec![out(idx, Deferred)], Known(false))
            }
            "array_slice" => {
                let t = self.single()?;
                let rc = self.range_check()?;
                let sa = self.snapshot_of(self.array_of(t)?)?;
                let idx = self.uint_of(UintWidth::U32)?;
                Signature {
                    params: vec![rc, sa, idx, idx],
                    branches: vec![
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(sa, Deferred)],
                            ap_change: Known(false),
                        },
                        BranchSig { vars: vec![out(rc, Deferred)], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "unbox" => {
                let t = self.single()?;
                let r = if self.zero(t)? { ZeroSized } else { Deferred };
                non_branch(vec![self.box_of(t)?], vec![out(t, r)], Known(true))
            }
            "const_as_box" => match self.args() {
                [GenericArg::Type(c), GenericArg::Value(_)] => {
                    let inner = match &self.entry(*c)?.core {
                        CoreType::Const(inner, _) => *inner,
                        _ => return self.bad("not a const type"),
                    };
                    non_branch(vec![], vec![out(self.box_of(inner)?, NewTempVar(0))], Known(false))
                }
                _ => return self.bad("expected a const type and a segment"),
            },
            "null" => {
                let t = self.single()?;
                non_branch(vec![], vec![out(self.nullable_of(t)?, Deferred)], Known(true))
            }
            "nullable_from_box" => {
                let t = self.single()?;
                cast_sig(self.box_of(t)?, self.nullable_of(t)?)
            }
            "match_nullable" => {
                let t = self.single()?;
                let n = self.nullable_of(t)?;
                let bx = self.box_of(t)?;
                Signature {
                    params: vec![n],
                    branches: vec![
                        BranchSig { vars: vec![], ap_change: Known(true) },
                        BranchSig { vars: vec![out(bx, SameAsParam(0))], ap_change: Known(true) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "sha512_state_handle_init" | "sha512_state_handle_digest" => {
                let state = self.concrete("Sha512StateHandle", vec![])?;
                let words = self.fixed_array_box(UintWidth::U64, 8)?;
                let (src, dst) = if g.ends_with("_init") { (words, state) } else { (state, words) };
                non_branch(vec![src], vec![out(dst, Deferred)], Known(false))
            }
            "class_hash_const"
            | "contract_address_const"
            | "storage_base_address_const"
            | "bytes31_const" => {
                let ty = match g {
                    "class_hash_const" => "ClassHash",
                    "contract_address_const" => "ContractAddress",
                    "storage_base_address_const" => "StorageBaseAddress",
                    _ => "bytes31",
                };
                non_branch(vec![], vec![out(self.concrete(ty, vec![])?, Deferred)], Known(true))
            }
            "contract_address_to_felt252" => {
                cast_sig(self.concrete("ContractAddress", vec![])?, self.felt()?)
            }
            "class_hash_to_felt252" => cast_sig(self.concrete("ClassHash", vec![])?, self.felt()?),
            "storage_address_to_felt252" => {
                cast_sig(self.concrete("StorageAddress", vec![])?, self.felt()?)
            }
            "class_hash_try_from_felt252" => {
                self.try_felt_sig(self.concrete("ClassHash", vec![])?)?
            }
            "contract_address_try_from_felt252" => {
                self.try_felt_sig(self.concrete("ContractAddress", vec![])?)?
            }
            "storage_address_try_from_felt252" => {
                self.try_felt_sig(self.concrete("StorageAddress", vec![])?)?
            }
            "storage_address_from_base" => cast_sig(
                self.concrete("StorageBaseAddress", vec![])?,
                self.concrete("StorageAddress", vec![])?,
            ),
            "storage_address_from_base_and_offset" => non_branch(
                vec![self.concrete("StorageBaseAddress", vec![])?, self.uint_of(UintWidth::U8)?],
                vec![out(self.concrete("StorageAddress", vec![])?, Deferred)],
                Known(true),
            ),
            "storage_base_address_from_felt252" => {
                let rc = self.range_check()?;
                non_branch(
                    vec![rc, self.felt()?],
                    vec![
                        out(rc, Deferred),
                        out(self.concrete("StorageBaseAddress", vec![])?, NewTempVar(0)),
                    ],
                    Known(false),
                )
            }
            "bounded_int_is_zero" => self.is_zero_sig(self.single()?)?,
            "bounded_int_wrap_non_zero" => cast_sig(self.single()?, self.non_zero(self.single()?)?),
            "u128_to_u32_guarantees" => non_branch(
                vec![self.uint_of(UintWidth::U128)?],
                vec![out(self.u32_guarantee()?, SimpleDerefs); 4],
                Known(false),
            ),
            "bounded_int_guarantee_verify" => {
                let rc = self.range_check()?;
                non_branch(vec![rc, self.u32_guarantee()?], vec![out(rc, Deferred)], Known(false))
            }
            "into_box" | "local_into_box" => {
                let t = self.single()?;
                let heap = g == "into_box";
                let loc = if heap { NewTempVar(0) } else { Deferred };
                non_branch(vec![t], vec![out(self.box_of(t)?, loc)], Known(heap))
            }
            "box_forward_snapshot" | "nullable_forward_snapshot" => {
                let wrap = |t| {
                    if g == "box_forward_snapshot" { self.box_of(t) } else { self.nullable_of(t) }
                };
                let t = self.single()?;
                cast_sig(self.snapshot_of(wrap(t)?)?, wrap(self.snapshot_of(t)?)?)
            }
            "span_from_tuple" | "tuple_from_span" => {
                let tuple = self.single()?;
                let elem = self.fixed_array_elem(tuple)?;
                let span = self.snapshot_of(self.array_of(elem)?)?;
                if g == "span_from_tuple" {
                    non_branch(
                        vec![self.box_of(self.snapshot_of(tuple)?)?],
                        vec![out(span, Deferred)],
                        Known(true),
                    )
                } else {
                    let ptr = self.snapshot_of(self.box_of(tuple)?)?;
                    Signature {
                        params: vec![span],
                        branches: vec![
                            BranchSig {
                                vars: vec![out(ptr, PartialParam(0))],
                                ap_change: Known(false),
                            },
                            BranchSig { vars: vec![], ap_change: Known(false) },
                        ],
                        fallthrough: Some(0),
                    }
                }
            }
            "cheatcode" => {
                let span = self.felt_span()?;
                non_branch(vec![span], vec![out(span, NewTempVar(0))], Known(true))
            }
            "u256_guarantee_inv_mod_n" => {
                let rc = self.range_check()?;
                let u = self.u256()?;
                let n = self.non_zero(u)?;
                let token = out(self.concrete("U128MulGuarantee", vec![])?, SimpleDerefs);
                let branch = |mut vars: Vec<OutVar>, count| {
                    vars.extend(std::iter::repeat_n(token, count));
                    BranchSig { vars, ap_change: Known(false) }
                };
                Signature {
                    params: vec![rc, u, n],
                    branches: vec![
                        branch(vec![out(rc, Deferred), out(n, SimpleDerefs)], 8),
                        branch(vec![out(rc, Deferred)], 2),
                    ],
                    fallthrough: Some(0),
                }
            }
            "bool_and_impl" | "bool_or_impl" | "bool_xor_impl" => {
                let b = self.bool_ty()?;
                non_branch(vec![b, b], vec![out(b, Deferred)], Known(g == "bool_and_impl"))
            }
            "bool_to_felt252" => cast_sig(self.bool_ty()?, self.felt()?),
            "squashed_felt252_dict_entries" => {
                let t = self.single()?;
                let dict = self.concrete("SquashedFelt252Dict", vec![GenericArg::Type(t)])?;
                let triple = self.concrete(
                    "Struct",
                    vec![
                        tuple_user_type(),
                        GenericArg::Type(self.felt()?),
                        GenericArg::Type(t),
                        GenericArg::Type(t),
                    ],
                )?;
                cast_sig(dict, self.array_of(triple)?)
            }
            "struct_boxed_deconstruct" => {
                let t = self.single()?;
                let mut at_base = true;
                let mut outputs = Vec::new();
                for field in self.boxed_fields(t)? {
                    let info = if at_base { SameAsParam(0) } else { Deferred };
                    outputs.push(out(self.box_of(field)?, info));
                    at_base &= self.zero(field)?;
                }
                non_branch(vec![self.box_of(t)?], outputs, Known(true))
            }
            "array_pop_front_consume" => {
                let t = self.single()?;
                let mut sig = pop_sig(self.array_of(t)?, self.box_of(t)?, PartialParam(0));
                sig.branches[1].vars.clear();
                sig
            }
            "get_available_gas" | "get_unspent_gas" => {
                let gas = self.concrete("GasBuiltin", vec![])?;
                let u128_ty = self.uint_of(UintWidth::U128)?;
                let counter_only = g == "get_available_gas";
                non_branch(
                    vec![gas],
                    vec![
                        out(gas, SameAsParam(0)),
                        out(u128_ty, if counter_only { SameAsParam(0) } else { Deferred }),
                    ],
                    Known(counter_only),
                )
            }
            "gas_reserve_create" => {
                let rc = self.range_check()?;
                let gas = self.concrete("GasBuiltin", vec![])?;
                let reserve = self.concrete("GasReserve", vec![])?;
                Signature {
                    params: vec![rc, gas, self.uint_of(UintWidth::U128)?],
                    branches: vec![
                        BranchSig {
                            vars: vec![
                                out(rc, Deferred),
                                out(gas, NewTempVar(0)),
                                out(reserve, SameAsParam(2)),
                            ],
                            ap_change: Known(false),
                        },
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(gas, SameAsParam(1))],
                            ap_change: Known(false),
                        },
                    ],
                    fallthrough: Some(0),
                }
            }
            "gas_reserve_utilize" => {
                let gas = self.concrete("GasBuiltin", vec![])?;
                non_branch(
                    vec![gas, self.concrete("GasReserve", vec![])?],
                    vec![out(gas, Deferred)],
                    Known(true),
                )
            }
            "print" => non_branch(vec![self.array_of(self.felt()?)?], vec![], Known(true)),
            "unsafe_panic" => Signature { params: vec![], branches: vec![], fallthrough: None },
            "enum_boxed_match" => {
                let t = self.single()?;
                let fields = self.boxed_variants(t)?;
                let n = fields.len();
                let branches = fields
                    .into_iter()
                    .map(|f| {
                        Ok(BranchSig {
                            vars: vec![out(self.box_of(f)?, Deferred)],
                            ap_change: Known(n <= 1),
                        })
                    })
                    .collect::<Spec<Vec<_>>>()?;
                Signature {
                    params: vec![self.box_of(t)?],
                    branches,
                    fallthrough: (n > 0).then_some(0),
                }
            }
            "int_range_try_new" => {
                let t = self.single()?;
                let rc = self.range_check()?;
                let range = self.concrete("IntRange", vec![GenericArg::Type(t)])?;
                let case = BranchSig {
                    vars: vec![out(rc, Deferred), out(range, SimpleDerefs)],
                    ap_change: Known(false),
                };
                Signature { params: vec![rc, t, t], branches: vec![case; 2], fallthrough: Some(0) }
            }
            "int_range_pop_front" => {
                let t = self.single()?;
                let range = self.concrete("IntRange", vec![GenericArg::Type(t)])?;
                Signature {
                    params: vec![range],
                    branches: vec![
                        BranchSig { vars: vec![], ap_change: Known(false) },
                        BranchSig {
                            vars: vec![out(range, Deferred), out(t, PartialParam(0))],
                            ap_change: Known(false),
                        },
                    ],
                    fallthrough: Some(0),
                }
            }
            "ec_point_zero" => non_branch(
                vec![],
                vec![out(self.concrete("EcPoint", vec![])?, Deferred)],
                Known(true),
            ),
            "ec_point_is_zero" => self.is_zero_sig(self.concrete("EcPoint", vec![])?)?,
            "ec_neg" | "ec_neg_nz" => {
                let point = self.concrete("EcPoint", vec![])?;
                let t = if g == "ec_neg" { point } else { self.non_zero(point)? };
                non_branch(vec![t], vec![out(t, Deferred)], Known(true))
            }
            "ec_point_from_x_nz" => {
                let rc = self.range_check()?;
                let point = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                Signature {
                    params: vec![rc, self.felt()?],
                    branches: vec![
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(point, Deferred)],
                            ap_change: Known(false),
                        },
                        BranchSig { vars: vec![out(rc, Deferred)], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "ec_state_add" => {
                let state = self.concrete("EcState", vec![])?;
                let point = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                non_branch(vec![state, point], vec![out(state, Deferred)], Known(false))
            }
            "blake2s_compress"
            | "blake2s_finalize"
            | "blake2s_compress_guarantees"
            | "blake2s_finalize_guarantees" => {
                let state = self.fixed_array_box(UintWidth::U32, 8)?;
                let count = self.uint_of(UintWidth::U32)?;
                let message = if g.ends_with("_guarantees") {
                    let mut tuple = vec![tuple_user_type()];
                    tuple.extend(std::iter::repeat_n(GenericArg::Type(self.u32_guarantee()?), 16));
                    self.box_of(self.concrete("Struct", tuple)?)?
                } else {
                    self.fixed_array_box(UintWidth::U32, 16)?
                };
                non_branch(
                    vec![state, count, message],
                    vec![out(state, NewTempVar(0))],
                    Known(true),
                )
            }
            _ if let Some(op) = qm_op(g) => {
                let t =
                    if g.starts_with('q') { self.concrete("qm31", vec![])? } else { self.m31()? };
                let rhs = if op == FeltOp::Div { self.non_zero(t)? } else { t };
                non_branch(vec![t, rhs], vec![out(t, NewTempVar(0))], Known(true))
            }
            "qm31_const" => {
                non_branch(vec![], vec![out(self.concrete("qm31", vec![])?, Deferred)], Known(true))
            }
            "qm31_pack" => non_branch(
                vec![self.m31()?; 4],
                vec![out(self.concrete("qm31", vec![])?, Deferred)],
                Known(false),
            ),
            "qm31_unpack" => {
                let rc = self.range_check()?;
                let mut outputs = vec![out(rc, Deferred)];
                outputs.extend(std::iter::repeat_n(out(self.m31()?, SimpleDerefs), 4));
                non_branch(vec![rc, self.concrete("qm31", vec![])?], outputs, Known(false))
            }
            "qm31_from_m31" => cast_sig(self.m31()?, self.concrete("qm31", vec![])?),
            "qm31_is_zero" => self.is_zero_sig(self.concrete("qm31", vec![])?)?,
            "bytes31_to_felt252" => cast_sig(self.concrete("bytes31", vec![])?, self.felt()?),
            "u256_is_zero" => self.is_zero_sig(self.u256()?)?,
            "u256_sqrt" => {
                let rc = self.range_check()?;
                let u = self.u256()?;
                let w = self.uint_of(UintWidth::U128)?;
                non_branch(vec![rc, u], vec![out(rc, Deferred), out(w, SimpleDerefs)], Known(false))
            }
            "ec_point_try_new_nz" => {
                let f = self.felt()?;
                let nz = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                Signature {
                    params: vec![f, f],
                    branches: vec![
                        BranchSig { vars: vec![out(nz, Deferred)], ap_change: Known(false) },
                        BranchSig { vars: vec![], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "ec_point_unwrap" => {
                let f = self.felt()?;
                let nz = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                non_branch(
                    vec![nz],
                    vec![out(f, PartialParam(0)), out(f, PartialParam(0))],
                    Known(true),
                )
            }
            "ec_state_init" => {
                let st = self.concrete("EcState", vec![])?;
                non_branch(vec![], vec![out(st, NewTempVar(0))], Known(false))
            }
            "ec_state_add_mul" => {
                let ec = self.concrete("EcOp", vec![])?;
                let st = self.concrete("EcState", vec![])?;
                let f = self.felt()?;
                let nz = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                non_branch(
                    vec![ec, st, f, nz],
                    vec![out(ec, Deferred), out(st, Deferred)],
                    Known(true),
                )
            }
            "ec_state_try_finalize_nz" => {
                let st = self.concrete("EcState", vec![])?;
                let nz = self.non_zero(self.concrete("EcPoint", vec![])?)?;
                Signature {
                    params: vec![st],
                    branches: vec![
                        BranchSig { vars: vec![out(nz, NewTempVar(0))], ap_change: Known(false) },
                        BranchSig { vars: vec![], ap_change: Known(false) },
                    ],
                    fallthrough: Some(0),
                }
            }
            "keccak_syscall" => {
                let u64t = self.uint_of(UintWidth::U64)?;
                let sa = self.snapshot_of(self.array_of(u64t)?)?;
                let span =
                    self.concrete("Struct", vec![span_u64_user_type(), GenericArg::Type(sa)])?;
                self.syscall_sig(&[span], &[self.u256()?])?
            }
            "sha256_process_block_syscall" => {
                let h = self.concrete("Sha256StateHandle", vec![])?;
                let block = self.fixed_array_box(UintWidth::U32, 16)?;
                self.syscall_sig(&[h, block], &[h])?
            }
            "sha256_state_handle_init" => {
                let h = self.concrete("Sha256StateHandle", vec![])?;
                let st = self.fixed_array_box(UintWidth::U32, 8)?;
                non_branch(vec![st], vec![out(h, Deferred)], Known(false))
            }
            "sha256_state_handle_digest" => {
                let h = self.concrete("Sha256StateHandle", vec![])?;
                let st = self.fixed_array_box(UintWidth::U32, 8)?;
                non_branch(vec![h], vec![out(st, Deferred)], Known(false))
            }
            "array_snapshot_multi_pop_front" | "array_snapshot_multi_pop_back" => {
                let popped = self.single()?;
                let t = self.fixed_array_elem(popped)?;
                let rc = self.range_check()?;
                let sa = self.snapshot_of(self.array_of(t)?)?;
                let bx = self.snapshot_of(self.box_of(popped)?)?;
                Signature {
                    params: vec![rc, sa],
                    branches: vec![
                        BranchSig {
                            vars: vec![
                                out(rc, Deferred),
                                out(sa, SimpleDerefs),
                                out(
                                    bx,
                                    if g.ends_with("_back") {
                                        NewTempVar(0)
                                    } else {
                                        PartialParam(1)
                                    },
                                ),
                            ],
                            ap_change: Known(false),
                        },
                        BranchSig {
                            vars: vec![out(rc, Deferred), out(sa, SameAsParam(1))],
                            ap_change: Known(false),
                        },
                    ],
                    fallthrough: Some(0),
                }
            }
            // Upstream `extensions/modules/felt252_dict.rs`.
            "felt252_dict_new" => {
                let t = self.single()?;
                let sa = self.concrete("SegmentArena", vec![])?;
                let dict = self.concrete("Felt252Dict", vec![GenericArg::Type(t)])?;
                non_branch(vec![sa], vec![out(sa, Deferred), out(dict, Deferred)], Known(false))
            }
            "felt252_dict_squash" => {
                let t = self.single()?;
                let rc = self.range_check()?;
                let gb = self.concrete("GasBuiltin", vec![])?;
                let sa = self.concrete("SegmentArena", vec![])?;
                let dict = self.concrete("Felt252Dict", vec![GenericArg::Type(t)])?;
                let squashed = self.concrete("SquashedFelt252Dict", vec![GenericArg::Type(t)])?;
                non_branch(
                    vec![rc, gb, sa, dict],
                    vec![
                        out(rc, NewTempVar(0)),
                        out(gb, NewTempVar(1)),
                        out(sa, NewTempVar(2)),
                        out(squashed, NewTempVar(3)),
                    ],
                    SierraApChange::Unknown,
                )
            }
            "felt252_dict_entry_get" => {
                let t = self.single()?;
                let f = self.felt()?;
                let dict = self.concrete("Felt252Dict", vec![GenericArg::Type(t)])?;
                let entry = self.concrete("Felt252DictEntry", vec![GenericArg::Type(t)])?;
                non_branch(vec![dict, f], vec![out(entry, Deferred), out(t, Deferred)], Known(true))
            }
            "felt252_dict_entry_finalize" => {
                let t = self.single()?;
                let dict = self.concrete("Felt252Dict", vec![GenericArg::Type(t)])?;
                let entry = self.concrete("Felt252DictEntry", vec![GenericArg::Type(t)])?;
                non_branch(vec![entry, t], vec![out(dict, SameAsParam(0))], Known(true))
            }
            "u128_byte_reverse" => {
                let bw = self.concrete("Bitwise", vec![])?;
                let u = self.uint_of(UintWidth::U128)?;
                non_branch(vec![bw, u], vec![out(bw, Deferred), out(u, Deferred)], Known(false))
            }
            "bytes31_try_from_felt252" => self.try_felt_sig(self.concrete("bytes31", vec![])?)?,
            _ if sint_op(g).is_some() => {
                let Some((bits, op)) = sint_op(g) else { return self.unsupported() };
                let t = self.sint_of(bits)?;
                match op {
                    "_const" => non_branch(vec![], vec![out(t, Deferred)], Known(true)),
                    "_to_felt252" => cast_sig(t, self.felt()?),
                    "_eq" => Signature {
                        params: vec![t, t],
                        branches: vec![
                            BranchSig { vars: vec![], ap_change: Known(false) },
                            BranchSig { vars: vec![], ap_change: Known(false) },
                        ],
                        fallthrough: Some(0),
                    },
                    "_try_from_felt252" => self.try_felt_sig(t)?,
                    "_wide_mul" if bits != 128 => {
                        let res = self.sint_of(2 * bits)?;
                        non_branch(vec![t, t], vec![out(res, Deferred)], Known(true))
                    }
                    "_diff" => {
                        let rc = self.range_check()?;
                        let u = self.uint_of(uint_of_bits(bits))?;
                        let wrapping = if bits == 128 { NewTempVar(0) } else { Deferred };
                        Signature {
                            params: vec![rc, t, t],
                            branches: vec![
                                BranchSig {
                                    vars: vec![out(rc, Deferred), out(u, NewTempVar(0))],
                                    ap_change: Known(false),
                                },
                                BranchSig {
                                    vars: vec![out(rc, Deferred), out(u, wrapping)],
                                    ap_change: Known(false),
                                },
                            ],
                            fallthrough: Some(0),
                        }
                    }
                    "_overflowing_add_impl" | "_overflowing_sub_impl" => {
                        let rc = self.range_check()?;
                        let wrapping = BranchSig {
                            vars: vec![out(rc, Deferred), out(t, Deferred)],
                            ap_change: Known(false),
                        };
                        Signature {
                            params: vec![rc, t, t],
                            branches: vec![
                                BranchSig {
                                    vars: vec![out(rc, Deferred), out(t, SimpleDerefs)],
                                    ap_change: Known(false),
                                },
                                wrapping.clone(),
                                wrapping,
                            ],
                            fallthrough: Some(0),
                        }
                    }
                    _ => return self.unsupported(),
                }
            }
            _ => match uint_op(g) {
                Some((w, op)) => {
                    let t = self.uint_of(w)?;
                    match op {
                        "_const" => non_branch(vec![], vec![out(t, Deferred)], Known(true)),
                        "_overflowing_add" => self.overflowing(t, NewTempVar(0))?,
                        "_overflowing_sub" => self.overflowing(
                            t,
                            if w == UintWidth::U128 { NewTempVar(0) } else { Deferred },
                        )?,
                        "_eq" => Signature {
                            params: vec![t, t],
                            branches: vec![
                                BranchSig { vars: vec![], ap_change: Known(false) },
                                BranchSig { vars: vec![], ap_change: Known(false) },
                            ],
                            fallthrough: Some(0),
                        },
                        "_is_zero" => self.is_zero_sig(t)?,
                        "_wide_mul" => match w.wider() {
                            Some(wide) => {
                                let res = self.uint_of(wide)?;
                                non_branch(vec![t, t], vec![out(res, Deferred)], Known(true))
                            }
                            None => return self.unsupported(),
                        },
                        "_safe_divmod" => {
                            let rc = self.range_check()?;
                            let nz = self.non_zero(t)?;
                            non_branch(
                                vec![rc, t, nz],
                                vec![
                                    out(rc, Deferred),
                                    out(t, NewTempVar(0)),
                                    out(t, NewTempVar(1)),
                                ],
                                Known(false),
                            )
                        }
                        "_to_felt252" => cast_sig(t, self.felt()?),
                        "_bitwise" if w != UintWidth::U128 => self.bitwise_sig(t)?,
                        "_try_from_felt252" if w != UintWidth::U128 => {
                            let rc = self.range_check()?;
                            Signature {
                                params: vec![rc, self.felt()?],
                                branches: vec![
                                    BranchSig {
                                        vars: vec![out(rc, Deferred), out(t, SameAsParam(1))],
                                        ap_change: Known(false),
                                    },
                                    BranchSig {
                                        vars: vec![out(rc, Deferred)],
                                        ap_change: Known(false),
                                    },
                                ],
                                fallthrough: Some(0),
                            }
                        }
                        "_sqrt" => {
                            let rc = self.range_check()?;
                            // Upstream `SQUARE_ROOT_TYPE_ID`: u8 for u8 and u16, then half width.
                            let root = match w {
                                UintWidth::U8 | UintWidth::U16 => UintWidth::U8,
                                UintWidth::U32 => UintWidth::U16,
                                UintWidth::U64 => UintWidth::U32,
                                UintWidth::U128 => UintWidth::U64,
                            };
                            non_branch(
                                vec![rc, t],
                                vec![out(rc, Deferred), out(self.uint_of(root)?, NewTempVar(0))],
                                Known(false),
                            )
                        }
                        _ => return self.unsupported(),
                    }
                }
                None => return self.unsupported(),
            },
        })
    }
}
