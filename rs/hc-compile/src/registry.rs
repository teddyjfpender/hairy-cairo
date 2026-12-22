//! What a program declares: each concrete type and its cells, and each concrete libfunc,
//! specialised from the shared descriptions ([`crate::describe`]).
//!
//! Sizes follow `cairo-lang-sierra-type-size-2.22.0/src/lib.rs` (cited, not copied). A program
//! that uses a libfunc without a description is declined naming that libfunc.

mod circuit;
pub(crate) use circuit::Layout;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use hc_sierra::{FunctionId, GenericArg, LibfuncId, LongId, SierraProgram, TypeId, TypeInfo};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};

use crate::describe::{ApRule, Code, Descriptions, SHIPPED, Specializer};
use crate::gas::BranchCost;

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

/// Upstream `DeferredOutputKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeferredKind {
    /// A constant.
    Const,
    /// A cell plus a constant.
    AddConst,
    /// Anything else.
    Generic,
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
    Deferred(DeferredKind),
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
    FunctionCall(FunctionId),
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
    /// Its generic arguments.
    pub args: Vec<GenericArg>,
    /// Its signature.
    pub sig: Signature,
    /// Each branch's `ap` change.
    pub ap: Vec<ApRule>,
    pub(crate) price: Vec<BranchCost>,
    /// Its code.
    pub code: Code,
    /// The `ap` changes and code of the off-chain profiles that replace the ordinary ones.
    pub(crate) compact: Vec<(&'static str, Vec<ApRule>, Code)>,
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
    circuits: BTreeMap<TypeId, Layout>,
    /// Libfuncs.
    pub libfuncs: BTreeMap<LibfuncId, Libfunc>,
    entries: BTreeMap<FunctionId, usize>,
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

/// Additional AP cells on each arm of a Sierra 1.10 enum match.
pub(crate) fn match_ap_deltas(boxed: bool, count: usize) -> Vec<usize> {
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
        let shipped = SHIPPED.as_ref();
        Self::described(
            p,
            shipped.map_err(|e| RegistryError::Specialization("operations".into(), e.clone()))?,
        )
    }

    /// As [`Registry::new`], with other descriptions.
    pub fn described(p: &SierraProgram, ds: &Descriptions) -> Result<Self, RegistryError> {
        let unknown = |g: &str| !ds.operations.contains_key(g);
        if let Some(d) = p.libfuncs.iter().find(|d| unknown(&d.long.generic)) {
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
            circuits: circuit::layouts(p, ds.tags.get("tuple"))?,
            libfuncs: BTreeMap::new(),
            entries,
        };
        // Validate raw literals before any Const is lowered to field cells.
        for (id, entry) in &registry.types {
            if let CoreType::Const(inner, args) = &entry.core {
                registry.check_constant(*inner, args, addresses.contains(inner)).map_err(
                    |why| RegistryError::Specialization(p.type_name(*id), why.to_owned()),
                )?;
            }
        }
        let specializer = Specializer {
            descriptions: ds,
            registry: &registry,
            functions: p.functions.iter().map(|f| (f.id, f)).collect(),
        };
        let libfuncs = p
            .libfuncs
            .iter()
            .map(|d| Ok((d.id, specializer.libfunc(&p.libfunc_name(d.id), &d.long)?)))
            .collect::<Result<_, RegistryError>>()?;
        registry.libfuncs = libfuncs;
        Ok(registry)
    }

    /// Replaces the lowering of every libfunc that has one for an off-chain profile. Prices
    /// stay those of the ordinary lowering.
    pub(crate) fn select(&mut self, profiles: &[&str]) {
        for lf in self.libfuncs.values_mut() {
            if let Some(i) = lf.compact.iter().position(|(p, ..)| profiles.contains(p)) {
                (_, lf.ap, lf.code) = lf.compact.swap_remove(i);
            }
        }
    }

    /// The type declared with this long id.
    pub(crate) fn declared(&self, long: &LongId) -> Option<TypeId> {
        self.by_long.get(long).copied()
    }

    pub(crate) fn circuit(&self, t: TypeId) -> Option<&Layout> {
        self.circuits.get(&t)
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
