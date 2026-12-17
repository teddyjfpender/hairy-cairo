//! Type and libfunc specialisation for the supported subset: what each concrete type is, how many
//! cells it occupies, and each concrete libfunc's signature (parameter types, branch outputs with
//! their reference kinds, and Sierra ap change).
//!
//! Signatures follow upstream `cairo-lang-sierra-2.19.6/src/extensions/modules/*.rs` and sizes
//! `cairo-lang-sierra-type-size-2.19.6/src/lib.rs` (cited, not copied). The subset is the one the
//! Haskell reference compiler supports (`hs/hc-sierra` `Registry`); a program that uses a libfunc
//! outside it is declined naming that libfunc.

use std::collections::BTreeMap;
use std::fmt;

use hc_sierra::{FunctionId, GenericArg, LibfuncId, LongId, SierraProgram, TypeId, TypeInfo};
use num_bigint::BigInt;
use num_traits::{One, Zero};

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
    Box,
    /// `Array<T>`.
    Array,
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
    /// `snapshot_take<T>`.
    SnapshotTake,
    /// `unwrap_non_zero<T>`.
    UnwrapNonZero,
    /// `array_new<T>`.
    ArrayNew,
    /// `array_append<T>`.
    ArrayAppend,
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
    /// Libfuncs.
    pub libfuncs: BTreeMap<LibfuncId, Libfunc>,
    entries: BTreeMap<FunctionId, usize>,
}

/// The generic libfunc ids this compiler implements.
pub fn supported_generic(g: &str) -> bool {
    const FIXED: &[&str] = &[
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
    ];
    FIXED.contains(&g)
        || uint_op(g).is_some_and(|(w, op)| op != "_wide_mul" || w != UintWidth::U128)
}

const UINT_SUFFIXES: [&str; 8] = [
    "_const",
    "_overflowing_add",
    "_overflowing_sub",
    "_eq",
    "_is_zero",
    "_safe_divmod",
    "_to_felt252",
    "_wide_mul",
];

/// `uN<suffix>` as its width and suffix.
fn uint_op(g: &str) -> Option<(UintWidth, &str)> {
    WIDTHS.iter().find_map(|&w| {
        let rest = g.strip_prefix(w.name())?;
        UINT_SUFFIXES.contains(&rest).then_some((w, rest))
    })
}

const BUILTIN_TYPES: [&str; 12] = [
    "RangeCheck",
    "RangeCheck96",
    "Bitwise",
    "Pedersen",
    "Poseidon",
    "EcOp",
    "GasBuiltin",
    "BuiltinCosts",
    "SegmentArena",
    "System",
    "AddMod",
    "MulMod",
];

/// `felt252_<op><suffix>` with an operator without `_`.
fn strip_felt<'a>(g: &'a str, suffix: &str) -> Option<&'a str> {
    let core = g.strip_prefix("felt252_")?.strip_suffix(suffix)?;
    (!core.contains('_')).then_some(core)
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
        ("Box", [Type(_)]) => CoreType::Box,
        ("Array", [Type(_)]) => CoreType::Array,
        ("Struct", [UserType(_), ms @ ..]) => {
            CoreType::Struct(ms.iter().map(member).collect::<Result<_, _>>()?)
        }
        ("Enum", [UserType(_), vs @ ..]) => {
            CoreType::Enum(vs.iter().map(member).collect::<Result<_, _>>()?)
        }
        ("Const", [Type(t), rest @ ..]) => CoreType::Const(*t, rest.to_vec()),
        ("BoundedInt", [Value(lo), Value(hi)]) => CoreType::BoundedInt(lo.clone(), hi.clone()),
        ("U128MulGuarantee", []) => CoreType::U128MulGuarantee,
        _ => return Err(RegistryError::UnsupportedType(name.to_owned())),
    })
}

fn size_of(known: &BTreeMap<TypeId, TypeEntry>, core: &CoreType, info: TypeInfo) -> Option<usize> {
    let dep = |t: &TypeId| known.get(t).and_then(|e| e.size);
    match core {
        CoreType::Felt252
        | CoreType::Uint(_)
        | CoreType::Sint(_)
        | CoreType::Builtin
        | CoreType::Box
        | CoreType::BoundedInt(..) => Some(1),
        CoreType::Array => Some(2),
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
        _ => return None,
    })
}

impl Registry {
    /// Builds the registry: rejects the first unsupported libfunc (in declaration order), then the
    /// first unsupported type.
    pub fn new(p: &SierraProgram) -> Result<Self, RegistryError> {
        if let Some(d) = p.libfuncs.iter().find(|d| !supported_generic(&d.long.generic)) {
            return Err(RegistryError::Unsupported(d.long.generic.clone(), p.libfunc_name(d.id)));
        }
        let mut types = BTreeMap::new();
        for d in &p.types {
            let name = p.type_name(d.id);
            let core = core_type(&name, &d.long)?;
            let info = d.info.ok_or_else(|| {
                RegistryError::Specialization(name.clone(), "missing declared_type_info".into())
            })?;
            let size = size_of(&types, &core, info);
            types.insert(d.id, TypeEntry { core, info, size });
        }
        let by_long = p.types.iter().map(|d| (d.long.clone(), d.id)).collect();
        let entries = p.functions.iter().map(|f| (f.id, f.entry)).collect();
        let mut registry = Self { types, by_long, libfuncs: BTreeMap::new(), entries };
        let mut libfuncs = BTreeMap::new();
        for d in &p.libfuncs {
            let lf = Specializer { r: &registry, p, name: p.libfunc_name(d.id), long: &d.long }
                .specialise()?;
            libfuncs.insert(d.id, lf);
        }
        registry.libfuncs = libfuncs;
        Ok(registry)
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
            (CoreType::NonZero(_), [GenericArg::Type(t)]) => self.const_values(*t),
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

    fn uint_of(&self, w: UintWidth) -> Spec<TypeId> {
        self.concrete(w.name(), vec![])
    }

    fn struct_members(&self, t: TypeId) -> Spec<Vec<TypeId>> {
        match &self.entry(t)?.core {
            CoreType::Struct(ms) => Ok(ms.clone()),
            _ => self.bad("not a struct"),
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
        if !from_r.is_small() {
            return self.bad("downcast from a full felt252 range is outside the supported subset");
        }
        let same = from == to && from_r.lower.is_zero();
        let above = same || to_r.upper < from_r.upper;
        let below = !same && to_r.lower > from_r.lower;
        Ok((from, to, to_r, above, below))
    }

    fn specialise(&self) -> Spec<Libfunc> {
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
            if o == FeltOp::Div && c.is_zero() {
                return self.bad("division by the zero constant");
            }
            return Ok(Kind::FeltBinOpConst(o, c));
        }
        Ok(match g {
            "felt252_const" => Kind::FeltConst(self.value()?),
            "felt252_is_zero" => {
                self.no_args()?;
                Kind::FeltIsZero
            }
            "store_temp" => Kind::StoreTemp(self.single()?),
            "rename" => {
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
                let (_, _, to, above, below) = self.downcast_ranges()?;
                Kind::Downcast(to, above, below)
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
            "array_append" => {
                self.single()?;
                Kind::ArrayAppend
            }
            _ => match uint_op(g) {
                Some((_, "_const")) => Kind::UintConst(self.value()?),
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
                        _ => return self.unsupported(),
                    }
                }
                None => return self.unsupported(),
            },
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

    #[allow(clippy::too_many_lines)]
    fn signature(&self) -> Spec<Signature> {
        use RefInfo::{Deferred, NewTempVar, PartialParam, SameAsParam, SimpleDerefs, ZeroSized};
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
            "function_call" => {
                let f = self.function()?;
                let outs = self.return_vars(&f.ret_types)?;
                non_branch(f.param_types.clone(), outs, SierraApChange::FunctionCall)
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
                        _ => return self.unsupported(),
                    }
                }
                None => return self.unsupported(),
            },
        })
    }
}
