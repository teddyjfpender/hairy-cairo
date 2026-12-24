//! What is known about a Sierra value before a call runs, and how each operation changes it.
//!
//! Only facts that decide how often a loop runs, or how long an event is, are kept: small
//! constants, lengths of arrays and the variants of an enum. An operation that is not listed here
//! gives unknown values on all its branches, so a missing rule can only make a limit looser.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use hc_sierra::{GenericArg, LongId, SierraProgram, TypeId};
use num_bigint::BigInt;

/// A value, or what is known about it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Known {
    Nothing,
    Int(BigInt),
    /// An array or a span with this many elements.
    Array(u64),
    /// The members of a struct. A box, a snapshot and `NonZero` are like the value inside.
    Struct(Rc<[Known]>),
    /// The variants that are possible.
    Enum(Rc<BTreeMap<usize, Known>>),
}

use Known::{Array, Enum, Int, Nothing, Struct};

impl Known {
    fn members(values: Vec<Self>) -> Self {
        if values.iter().all(|value| *value == Nothing) { Nothing } else { Struct(values.into()) }
    }

    fn variant(index: usize, value: Self) -> Self {
        Enum(Rc::new(BTreeMap::from([(index, value)])))
    }

    /// What is true of both values.
    pub(super) fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Struct(a), Struct(b)) if a.len() == b.len() => Self::members(
                a.iter().zip(b.iter()).map(|(a, b)| a.clone().join(b.clone())).collect(),
            ),
            (Enum(a), Enum(b)) => {
                let mut out = BTreeMap::clone(&a);
                for (&index, value) in b.iter() {
                    let joined = match out.remove(&index) {
                        Some(old) => old.join(value.clone()),
                        None => value.clone(),
                    };
                    out.insert(index, joined);
                }
                Enum(Rc::new(out))
            }
            _ => Nothing,
        }
    }

    /// The number of elements of an array, or of a `Span`, which is a struct with one member.
    pub(super) fn length(&self) -> Option<u64> {
        match self {
            Array(length) => Some(*length),
            Struct(members) => match &**members {
                [Array(length)] => Some(*length),
                _ => None,
            },
            _ => None,
        }
    }

    fn int(&self) -> Option<&BigInt> {
        if let Int(value) = self { Some(value) } else { None }
    }
}

/// The results of a branch, or nothing if the branch is impossible.
pub(super) type Branch = Option<Vec<Known>>;

/// The declared types of a program.
pub(super) struct Types<'a> {
    types: HashMap<TypeId, &'a LongId>,
    prime: BigInt,
}

impl<'a> Types<'a> {
    pub(super) fn new(program: &'a SierraProgram) -> Self {
        let types = program.types.iter().map(|ty| (ty.id, &ty.long)).collect();
        let prime = (BigInt::from(1) << 251) + BigInt::from(17) * (BigInt::from(1) << 192) + 1;
        Self { types, prime }
    }

    fn felt(&self, value: &BigInt) -> BigInt {
        let rest = value % &self.prime;
        if rest < BigInt::ZERO { rest + &self.prime } else { rest }
    }

    /// The least and the greatest value of an integer type.
    fn range(&self, ty: TypeId) -> Option<(BigInt, BigInt)> {
        let long = self.types.get(&ty)?;
        match (long.generic.as_str(), long.args.as_slice()) {
            ("BoundedInt", [GenericArg::Value(low), GenericArg::Value(high)]) => {
                Some((low.clone(), high.clone()))
            }
            ("NonZero", [GenericArg::Type(inner)]) => self.range(*inner),
            (name, []) => {
                let one = BigInt::from(1);
                let (sign, bits) = name.split_at_checked(1)?;
                let bits: u32 = bits.parse().ok().filter(|bits| *bits <= 128)?;
                match sign {
                    "u" => Some((BigInt::ZERO, (&one << bits) - &one)),
                    "i" => Some((-(&one << (bits - 1)), (&one << (bits - 1)) - &one)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The value of a constant type.
    fn constant(&self, ty: TypeId) -> Known {
        let Some(long) = self.types.get(&ty).filter(|long| long.generic == "Const") else {
            return Nothing;
        };
        let Some((GenericArg::Type(inner), rest)) = long.args.split_first() else {
            return Nothing;
        };
        let kind = self.types.get(inner).map_or("", |long| long.generic.as_str());
        match (kind, rest) {
            ("Enum", [GenericArg::Value(index), GenericArg::Type(value)]) => {
                match usize::try_from(index) {
                    Ok(index) => Known::variant(index, self.constant(*value)),
                    Err(_) => Nothing,
                }
            }
            ("NonZero", [GenericArg::Type(value)]) => self.constant(*value),
            ("Struct", members) => {
                let member = |arg: &GenericArg| match arg {
                    GenericArg::Type(ty) => self.constant(*ty),
                    _ => Nothing,
                };
                Known::members(members.iter().map(member).collect())
            }
            ("felt252", [GenericArg::Value(value)]) => Int(self.felt(value)),
            (_, [GenericArg::Value(value)]) if self.range(*inner).is_some() => Int(value.clone()),
            _ => Nothing,
        }
    }

    fn members(&self, ty: TypeId) -> Option<usize> {
        let long = self.types.get(&ty)?;
        match (long.generic.as_str(), long.args.as_slice()) {
            ("Snapshot" | "Box" | "NonZero", [GenericArg::Type(inner)]) => self.members(*inner),
            ("Struct", args) => args.len().checked_sub(1),
            _ => None,
        }
    }

    /// The results of an operation on each branch. `outs` has the number of results of each
    /// branch. A rule gives only the last results, and the ones before it are unknown.
    pub(super) fn apply(&self, long: &LongId, args: &[Known], outs: &[usize]) -> Vec<Branch> {
        let unknown = || outs.iter().map(|&count| Some(vec![Nothing; count])).collect();
        let Some(ways) = self.rule(long, args, outs.first().copied().unwrap_or(0)) else {
            return unknown();
        };
        if ways.len() != outs.len() {
            return unknown();
        }
        let fill = |(way, &count): (Branch, &usize)| {
            way.map(|values| {
                let skip = values.len().saturating_sub(count);
                let mut row = vec![Nothing; count.saturating_sub(values.len())];
                row.extend(values.into_iter().skip(skip));
                row
            })
        };
        ways.into_iter().zip(outs).map(fill).collect()
    }

    fn rule(&self, long: &LongId, args: &[Known], first: usize) -> Option<Vec<Branch>> {
        let last = args.last().cloned().unwrap_or(Nothing);
        let one = |value: Known| Some(vec![Some(vec![value])]);
        let ty = || match long.args.first() {
            Some(GenericArg::Type(ty)) => Some(*ty),
            _ => None,
        };
        match long.generic.as_str() {
            "store_temp"
            | "rename"
            | "store_local"
            | "into_box"
            | "unbox"
            | "box_forward_snapshot"
            | "unwrap_non_zero" => one(last),
            "upcast" => match long.args.get(1) {
                // Only an integer keeps its value. A negative number is a large felt.
                Some(GenericArg::Type(to)) if self.range(*to).is_some() => one(last),
                _ => one(last.int().map_or(Nothing, |value| Int(self.felt(value)))),
            },
            "dup" | "snapshot_take" => Some(vec![Some(vec![last.clone(), last])]),
            "const_as_immediate" | "const_as_box" => one(self.constant(ty()?)),
            "struct_construct" => one(Known::members(args.to_vec())),
            "struct_deconstruct" | "struct_snapshot_deconstruct" => {
                let Struct(members) = last else { return None };
                (members.len() == first).then(|| vec![Some(members.to_vec())])
            }
            "enum_init" => match long.args.get(1) {
                Some(GenericArg::Value(index)) => {
                    one(Known::variant(usize::try_from(index).ok()?, last))
                }
                _ => None,
            },
            "enum_from_bounded_int" => {
                one(Known::variant(usize::try_from(last.int()?).ok()?, Nothing))
            }
            "bool_not_impl" => {
                let Enum(variants) = last else { return None };
                let flip = variants.keys().map(|&index| (1 - index.min(1), Nothing)).collect();
                one(Enum(Rc::new(flip)))
            }
            "bool_to_felt252" => {
                let Enum(variants) = last else { return None };
                let only = variants.keys().next().filter(|_| variants.len() == 1)?;
                one(Int(BigInt::from(*only)))
            }
            name if name.contains("array") || name.contains("span") => self.array(long, args),
            name => self.number(name, long, args),
        }
    }

    fn matched(variants: usize, value: &Known) -> Option<Vec<Branch>> {
        let Enum(known) = value else { return None };
        Some((0..variants).map(|i| known.get(&i).map(|value| vec![value.clone()])).collect())
    }

    /// The match operations, whose number of branches comes from the statement.
    pub(super) fn split(&self, long: &LongId, args: &[Known], outs: &[usize]) -> Vec<Branch> {
        if matches!(
            long.generic.as_str(),
            "enum_match" | "enum_match_v2" | "enum_snapshot_match" | "enum_snapshot_match_v2"
        ) && let Some(ways) = args.last().and_then(|value| Self::matched(outs.len(), value))
        {
            return ways;
        }
        self.apply(long, args, outs)
    }

    fn array(&self, long: &LongId, args: &[Known]) -> Option<Vec<Branch>> {
        match (long.generic.as_str(), args) {
            ("array_new", []) => Some(vec![Some(vec![Array(0)])]),
            ("array_append", [Array(length), _]) => {
                Some(vec![Some(vec![length.checked_add(1).map_or(Nothing, Array)])])
            }
            ("array_len", [Array(length)]) => Some(vec![Some(vec![Int(BigInt::from(*length))])]),
            (
                "array_pop_front" | "array_snapshot_pop_front" | "array_snapshot_pop_back",
                [span],
            ) => {
                let length = span.length()?;
                choose(length > 0, vec![Array(length.saturating_sub(1)), Nothing], vec![Array(0)])
            }
            ("array_pop_front_consume", [Array(length)]) => {
                choose(*length > 0, vec![Array(length.saturating_sub(1)), Nothing], vec![])
            }
            ("array_snapshot_multi_pop_front" | "array_snapshot_multi_pop_back", [_, span]) => {
                let length = span.length()?;
                let GenericArg::Type(popped) = long.args.first()? else { return None };
                let count = u64::try_from(self.members(*popped)?).ok()?;
                let rest = Array(length.saturating_sub(count));
                choose(length >= count, vec![rest, Nothing], vec![Array(length)])
            }
            ("array_slice", [_, _, _, Int(length)]) => {
                Some(vec![Some(vec![Array(u64::try_from(length).ok()?)]), Some(vec![])])
            }
            ("span_from_tuple", [_]) => {
                let GenericArg::Type(tuple) = long.args.first()? else { return None };
                Some(vec![Some(vec![Array(u64::try_from(self.members(*tuple)?).ok()?)])])
            }
            _ => None,
        }
    }

    /// Casts, ranges and the integers that carry their range in the type.
    fn ranged(&self, name: &str, long: &LongId, args: &[Known]) -> Option<Vec<Branch>> {
        let ty = |index: usize| match long.args.get(index) {
            Some(GenericArg::Type(ty)) => Some(*ty),
            _ => None,
        };
        let last = args.last().and_then(Known::int);
        let pair = || pair(args);
        match name {
            "bounded_int_add" | "bounded_int_sub" | "bounded_int_mul" => {
                let (a, b) = pair()?;
                one(match name {
                    "bounded_int_add" => a + b,
                    "bounded_int_sub" => a - b,
                    _ => a * b,
                })
            }
            "bounded_int_constrain" => {
                let value = last?;
                choose(
                    value < constant_arg(long)?,
                    vec![Int(value.clone())],
                    vec![Int(value.clone())],
                )
            }
            "bounded_int_trim_min" | "bounded_int_trim_max" => {
                let (low, high) = self.range(ty(0)?)?;
                let edge = if name == "bounded_int_trim_min" { low } else { high };
                let value = last?;
                choose(*value == edge, vec![], vec![Int(value.clone())])
            }
            "downcast" => {
                // Without a small source range, such as that of a felt, a large value can also
                // stand for a negative number.
                let (from_low, from_high) = self.range(ty(0)?)?;
                if from_high - from_low >= BigInt::from(1) << 128 {
                    return None;
                }
                let (value, (low, high)) = (last?, self.range(ty(1)?)?);
                let fits = low <= *value && *value <= high;
                choose(fits, vec![Int(value.clone())], vec![])
            }
            "int_range_try_new" => {
                let (low, high) = pair()?;
                let range =
                    |low: &BigInt| vec![Struct([Int(low.clone()), Int(high.clone())].into())];
                choose(low <= high, range(low), range(high))
            }
            "int_range_pop_front" => {
                let Some(Struct(bounds)) = args.last() else { return None };
                let [Int(low), Int(high)] = &**bounds else { return None };
                let rest = Struct([Int(low + 1), Int(high.clone())].into());
                choose(low >= high, vec![], vec![rest, Int(low.clone())])
            }
            _ => None,
        }
    }

    /// Arithmetic and comparisons of integers.
    fn number(&self, name: &str, long: &LongId, args: &[Known]) -> Option<Vec<Branch>> {
        let fixed = constant_arg(long);
        let last = args.last().and_then(Known::int);
        let pair = || pair(args);
        match name {
            "felt252_const" => return one(self.felt(fixed?)),
            "felt252_add" | "felt252_sub" | "felt252_mul" => {
                // A constant second operand is part of the operation.
                let (a, b) = if let Some(b) = fixed { (last?, b) } else { pair()? };
                return one(self.felt(&match name {
                    "felt252_add" => a + b,
                    "felt252_sub" => a - b,
                    _ => a * b,
                }));
            }
            name if name.starts_with("int_range") || name == "downcast" => {
                return self.ranged(name, long, args);
            }
            _ => {}
        }
        if name.starts_with("bounded_int") && name != "bounded_int_is_zero" {
            return self.ranged(name, long, args);
        }
        if let Some(kind) = name.strip_suffix("_is_zero") {
            let value = last.filter(|_| kind != "u256" && kind != "u512")?;
            return choose(*value == BigInt::ZERO, vec![], vec![Int(value.clone())]);
        }
        if name.ends_with("_to_felt252") {
            return one(self.felt(last?));
        }
        let (kind, operation) = name.split_once('_')?;
        if let Some(bits) = kind.strip_prefix('i') {
            return signed(bits.parse().ok()?, operation, fixed, args);
        }
        let bits: u32 = kind.strip_prefix('u')?.parse().ok().filter(|bits| *bits <= 128)?;
        let size = BigInt::from(1) << bits;
        match operation {
            "const" => one(fixed?.clone()),
            "eq" => {
                let (a, b) = pair()?;
                choose(a != b, vec![], vec![])
            }
            "try_from_felt252" => choose(*last? < size, vec![Int(last?.clone())], vec![]),
            "overflowing_add" => {
                let (a, b) = pair()?;
                let sum = a + b;
                choose(sum < size, vec![Int(sum.clone())], vec![Int(&sum - &size)])
            }
            "overflowing_sub" => {
                let (a, b) = pair()?;
                let rest = a - b;
                choose(a >= b, vec![Int(rest.clone())], vec![Int(&rest + &size)])
            }
            "safe_divmod" => {
                let (a, b) = pair().filter(|(_, b)| **b > BigInt::ZERO)?;
                Some(vec![Some(vec![Int(a / b), Int(a % b)])])
            }
            _ => None,
        }
    }
}

/// The two last arguments, if both are known.
fn pair(args: &[Known]) -> Option<(&BigInt, &BigInt)> {
    if let [.., Int(a), Int(b)] = args { Some((a, b)) } else { None }
}

/// The first number in the name of an operation.
fn constant_arg(long: &LongId) -> Option<&BigInt> {
    long.args.iter().find_map(|arg| match arg {
        GenericArg::Value(value) => Some(value),
        _ => None,
    })
}

/// An operation with one branch and one known result.
#[expect(clippy::unnecessary_wraps, reason = "a rule returns an option")]
fn one(value: BigInt) -> Option<Vec<Branch>> {
    Some(vec![Some(vec![Int(value)])])
}

/// An operation with two branches, of which the first runs if `yes`.
#[expect(clippy::unnecessary_wraps, reason = "a rule returns an option")]
fn choose(yes: bool, hit: Vec<Known>, miss: Vec<Known>) -> Option<Vec<Branch>> {
    Some(vec![yes.then_some(hit), (!yes).then_some(miss)])
}

/// Operations of the signed integers with this many bits.
fn signed(
    bits: u32,
    operation: &str,
    fixed: Option<&BigInt>,
    args: &[Known],
) -> Option<Vec<Branch>> {
    let half = BigInt::from(1) << (1..=128).contains(&bits).then(|| bits - 1)?;
    if operation == "const" {
        return Some(vec![Some(vec![Int(fixed?.clone())])]);
    }
    let [.., Int(a), Int(b)] = args else { return None };
    let sum = match operation {
        "eq" => return Some(vec![(a != b).then(Vec::new), (a == b).then(Vec::new)]),
        "diff" => {
            let rest = a - b;
            let wrapped = &rest + (&half << 1);
            return Some(vec![
                (a >= b).then(|| vec![Int(rest)]),
                (a < b).then(|| vec![Int(wrapped)]),
            ]);
        }
        "overflowing_add_impl" => a + b,
        "overflowing_sub_impl" => a - b,
        _ => return None,
    };
    // In range, below the range and above it.
    let (below, above) = (sum < -&half, sum >= half);
    Some(vec![
        (!below && !above).then(|| vec![Int(sum)]),
        below.then(|| vec![Nothing]),
        above.then(|| vec![Nothing]),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn long(generic: &str, args: Vec<GenericArg>) -> LongId {
        LongId { generic: generic.into(), args }
    }

    fn int(value: i64) -> Known {
        Int(BigInt::from(value))
    }

    #[test]
    fn follows_a_counter_to_its_end() {
        let program = SierraProgram::default();
        let types = Types::new(&program);
        let less = long("u32_overflowing_sub", vec![]);
        let row = types.apply(&less, &[Nothing, int(3), int(5)], &[2, 2]);
        assert_eq!(row, [None, Some(vec![Nothing, int((1 << 32) - 2)])]);
        let row = types.apply(&less, &[Nothing, int(5), int(5)], &[2, 2]);
        assert_eq!(row, [Some(vec![Nothing, int(0)]), None]);
        let row = types.apply(&less, &[Nothing, int(5), Nothing], &[2, 2]);
        assert_eq!(row, [Some(vec![Nothing; 2]), Some(vec![Nothing; 2])]);
        let equal = types.apply(&long("u32_eq", vec![]), &[int(5), int(5)], &[0, 0]);
        assert_eq!(equal, [None, Some(vec![])]);
    }

    #[test]
    fn counts_the_elements_of_arrays() {
        let program = SierraProgram::default();
        let types = Types::new(&program);
        let new = types.apply(&long("array_new", vec![]), &[], &[1]);
        assert_eq!(new, [Some(vec![Array(0)])]);
        let pop = long("array_snapshot_pop_front", vec![]);
        assert_eq!(types.apply(&pop, &[Array(0)], &[2, 1]), [None, Some(vec![Array(0)])]);
        assert_eq!(types.apply(&pop, &[Array(2)], &[2, 1]), [Some(vec![Array(1), Nothing]), None]);
        assert_eq!(types.apply(&pop, &[Nothing], &[2, 1]).iter().flatten().count(), 2);
    }

    #[test]
    fn signed_integers_leave_their_range_on_both_sides() {
        let program = SierraProgram::default();
        let types = Types::new(&program);
        let run = |name: &str, a: i64, b: i64, results: &[usize]| {
            types.apply(&long(name, vec![]), &[Nothing, int(a), int(b)], results)
        };
        let add = |a, b| run("i8_overflowing_add_impl", a, b, &[2, 2, 2]);
        assert_eq!(add(-100, 27), [Some(vec![Nothing, int(-73)]), None, None]);
        assert_eq!(add(-100, -29), [None, Some(vec![Nothing; 2]), None]);
        assert_eq!(add(100, 28), [None, None, Some(vec![Nothing; 2])]);
        let difference = |a, b| run("i8_diff", a, b, &[2, 2]);
        assert_eq!(difference(3, -4), [Some(vec![Nothing, int(7)]), None]);
        assert_eq!(difference(-4, 3), [None, Some(vec![Nothing, int(249)])]);
    }

    #[test]
    fn a_negative_number_is_a_large_felt() {
        let mut program = SierraProgram::default();
        for (id, name) in [(0, "i8"), (1, "felt252"), (2, "i16")] {
            program.types.push(hc_sierra::TypeDeclaration {
                id: TypeId(id),
                long: long(name, vec![]),
                info: None,
            });
        }
        let types = Types::new(&program);
        let cast = |name: &str, from: u64, to: u64, value: Known, results: &[usize]| {
            let args = vec![GenericArg::Type(TypeId(from)), GenericArg::Type(TypeId(to))];
            types.apply(&long(name, args), &[value], results)
        };
        let minus = Int(&types.prime - 1);
        assert_eq!(cast("upcast", 0, 1, int(-1), &[1]), [Some(vec![minus.clone()])]);
        assert_eq!(cast("upcast", 0, 2, int(-1), &[1]), [Some(vec![int(-1)])]);
        // This cast succeeds with -1.
        let both = [Some(vec![Nothing; 2]), Some(vec![Nothing])];
        assert_eq!(cast("downcast", 1, 0, minus, &[2, 1]), both);
        assert_eq!(cast("downcast", 2, 0, int(-129), &[2, 1]), [None, Some(vec![Nothing])]);
    }

    #[test]
    fn felts_wrap_and_an_unknown_operation_knows_nothing() {
        let program = SierraProgram::default();
        let types = Types::new(&program);
        let sub = long("felt252_sub", vec![GenericArg::Value(1.into())]);
        let row = types.apply(&sub, &[int(0)], &[1]);
        assert_eq!(row, [Some(vec![Int(&types.prime - 1)])]);
        let other = types.apply(&long("u32_bitwise", vec![]), &[int(1), int(2)], &[4]);
        assert_eq!(other, [Some(vec![Nothing; 4])]);
    }

    #[test]
    fn a_join_keeps_what_both_sides_know() {
        let ok = Known::variant(0, int(1));
        let both = ok.clone().join(Known::variant(1, Nothing));
        assert_eq!(both, Enum(Rc::new(BTreeMap::from([(0, int(1)), (1, Nothing)]))));
        assert_eq!(ok.join(Known::variant(0, int(2))), Known::variant(0, Nothing));
        assert_eq!(Array(2).join(Array(3)), Nothing);
    }
}
