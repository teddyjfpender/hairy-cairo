//! What a type declaration must satisfy, and the properties it must declare. These follow the
//! `specialize` functions of `cairo-lang-sierra-2.22.0/src/extensions` (cited, not copied).
//! `hc-conform descriptions` compares both backends with upstream on generated declarations.

use std::collections::BTreeMap;

use hc_sierra::{GenericArg, LongId, SierraProgram, TypeId, TypeInfo};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

use super::{ec_beta, prime};
use crate::describe::Descriptions;

type Check<T> = Result<T, &'static str>;

const ARGUMENT: &str = "unsupported type argument";

/// The declarations of a program, by id.
pub(super) struct Declared<'a> {
    types: BTreeMap<TypeId, (&'a LongId, TypeInfo)>,
    tags: &'a BTreeMap<&'static str, BigUint>,
}

const fn info([storable, droppable, duplicatable, zero_sized]: [bool; 4]) -> TypeInfo {
    TypeInfo { storable, droppable, duplicatable, zero_sized }
}
const DATA: TypeInfo = info([true, true, true, false]);
/// Used exactly once.
const LINEAR: TypeInfo = info([true, false, false, false]);
/// Metadata without a run-time value.
const GATE: TypeInfo = info([false, false, false, true]);

/// The bounds of an integer type, inclusive.
fn bounds(long: &LongId) -> Option<(BigInt, BigInt)> {
    let two = |n: u32| BigInt::one() << n;
    let unsigned = |n: u32| (BigInt::zero(), two(n) - 1);
    let signed = |n: u32| (-two(n - 1), two(n - 1) - 1);
    Some(match (long.generic.as_str(), long.args.as_slice()) {
        ("u8", []) => unsigned(8),
        ("u16", []) => unsigned(16),
        ("u32", []) => unsigned(32),
        ("u64", []) => unsigned(64),
        ("u128", []) => unsigned(128),
        ("i8", []) => signed(8),
        ("i16", []) => signed(16),
        ("i32", []) => signed(32),
        ("i64", []) => signed(64),
        ("i128", []) => signed(128),
        ("BoundedInt", [GenericArg::Value(lo), GenericArg::Value(hi)]) => (lo.clone(), hi.clone()),
        _ => return None,
    })
}

fn is_gate(long: &LongId) -> bool {
    matches!(
        long.generic.as_str(),
        "CircuitInput" | "AddModGate" | "SubModGate" | "MulModGate" | "InverseGate"
    )
}

impl<'a> Declared<'a> {
    pub(super) fn new(p: &'a SierraProgram, ds: &'a Descriptions) -> Self {
        let types = p.types.iter().filter_map(|d| Some((d.id, (&d.long, d.info?)))).collect();
        Self { types, tags: &ds.tags }
    }

    fn get(&self, arg: &GenericArg) -> Check<(&'a LongId, TypeInfo)> {
        let GenericArg::Type(t) = arg else { return Err(ARGUMENT) };
        self.types.get(t).copied().ok_or("unknown type argument")
    }

    /// The properties of this type. An error if there is no such type.
    pub(super) fn properties(&self, long: &LongId) -> Check<TypeInfo> {
        let need = |condition: bool| if condition { Ok(()) } else { Err(ARGUMENT) };
        let args = long.args.as_slice();
        Ok(match (long.generic.as_str(), args) {
            ("GasReserve", []) => info([true, true, false, false]),
            (
                "RangeCheck"
                | "RangeCheck96"
                | "Bitwise"
                | "Pedersen"
                | "Poseidon"
                | "EcOp"
                | "GasBuiltin"
                | "SegmentArena"
                | "System"
                | "AddMod"
                | "MulMod"
                | "U128MulGuarantee"
                | "CircuitFailureGuarantee"
                | "U96Guarantee",
                [],
            )
            | ("BoundedIntGuarantee" | "U96LimbsLtGuarantee", _) => LINEAR,
            // The caller knows every other type without arguments.
            (_, []) => DATA,
            ("BoundedInt", [GenericArg::Value(lo), GenericArg::Value(hi)]) => {
                let p = prime();
                if !(-&p < *lo && lo <= hi && *hi < p && hi - lo < p) {
                    return Err("invalid integer bounds");
                }
                DATA
            }
            ("Coupon", _) => info([true, true, false, true]),
            ("Struct", [_, members @ ..]) => self.product(members)?,
            ("Enum", [_, variants @ ..]) => {
                let all = self.product(variants)?;
                need(all.storable)?;
                TypeInfo { zero_sized: false, ..all }
            }
            ("Const", [inner, data @ ..]) => {
                self.constant(self.get(inner)?.0, data)?;
                info([false, false, false, false])
            }
            // A circuit's layout is computed later.
            ("CircuitInput" | "Circuit", _) => GATE,
            ("AddModGate" | "SubModGate" | "MulModGate" | "InverseGate", inputs) => {
                for input in inputs {
                    need(is_gate(self.get(input)?.0))?;
                }
                GATE
            }
            (generic, [arg]) => {
                let (inner, of) = self.get(arg)?;
                let circuit = || need(inner.generic == "Circuit");
                match generic {
                    "CircuitInputAccumulator" | "CircuitData" | "CircuitPartialOutputs" => {
                        circuit()?;
                        info([true, true, false, false])
                    }
                    "CircuitOutputs" | "CircuitDescriptor" => {
                        circuit()?;
                        DATA
                    }
                    "IntRange" => {
                        need(bounds(inner).is_some() && of == DATA)?;
                        DATA
                    }
                    "Felt252Dict" | "Felt252DictEntry" => {
                        need(self.dictionary_value(inner) && of.storable && of.droppable)?;
                        LINEAR
                    }
                    _ => {
                        need(of.storable)?;
                        match generic {
                            "Box" | "Nullable" => TypeInfo { zero_sized: false, ..of },
                            "NonZero" => of,
                            "Uninitialized" => info([false, true, false, of.zero_sized]),
                            "Snapshot" => {
                                need(!of.duplicatable)?;
                                info([true, true, true, of.zero_sized])
                            }
                            "Array" | "SquashedFelt252Dict" => {
                                need(!of.zero_sized)?;
                                info([true, of.droppable, false, false])
                            }
                            _ => return Err(ARGUMENT),
                        }
                    }
                }
            }
            _ => return Err(ARGUMENT),
        })
    }

    /// The properties that hold for every member.
    fn product(&self, members: &[GenericArg]) -> Check<TypeInfo> {
        let mut all = info([true, true, true, true]);
        for member in members {
            let (_, of) = self.get(member)?;
            all.storable &= of.storable;
            all.droppable &= of.droppable;
            all.duplicatable &= of.duplicatable;
            all.zero_sized &= of.zero_sized;
        }
        Ok(all)
    }

    /// Types whose zero is a default: numbers, `Nullable` and enums like `bool`.
    fn dictionary_value(&self, long: &LongId) -> bool {
        let unit = |arg: &GenericArg| {
            self.get(arg).is_ok_and(|(long, of)| {
                of.zero_sized && long.generic == "Struct" && long.args.len() == 1
            })
        };
        match long.generic.as_str() {
            "felt252" | "u8" | "u16" | "u32" | "u64" | "u128" | "Nullable" => true,
            "Enum" => long.args.len() == 3 && long.args[1..].iter().all(unit),
            _ => false,
        }
    }

    /// The type of a declared constant, and its data.
    fn of_constant(&self, arg: &GenericArg) -> Check<(&'a GenericArg, &'a [GenericArg])> {
        match self.get(arg)?.0 {
            LongId { generic, args } if generic == "Const" => args.split_first().ok_or(ARGUMENT),
            _ => Err("expected a constant"),
        }
    }

    fn constant(&self, long: &LongId, data: &[GenericArg]) -> Check<()> {
        use GenericArg::Value;
        let mismatch = "const data does not match the declared const type";
        let matches = |t: &GenericArg, c: &GenericArg| {
            if self.of_constant(c)?.0 == t { Ok(()) } else { Err(mismatch) }
        };
        match (long.generic.as_str(), data) {
            ("Struct", _) => {
                if long.args.len() != data.len() + 1 {
                    return Err(mismatch);
                }
                long.args[1..].iter().zip(data).try_for_each(|(t, c)| matches(t, c))
            }
            ("Enum", [Value(i), variant]) => {
                let i = i.to_usize().and_then(|i| i.checked_add(1));
                let t = i.and_then(|i| long.args.get(i));
                matches(t.ok_or("const enum variant out of range")?, variant)
            }
            ("NonZero", [c]) => {
                let inner = long.args.first().ok_or(mismatch)?;
                matches(inner, c)?;
                let (long, _) = self.get(inner)?;
                match self.nonzero(long, self.of_constant(c)?.1)? {
                    true => Ok(()),
                    false if long.generic == "felt252" => Err("invalid NonZero felt252 constant"),
                    false => Err("zero or unsupported NonZero constant"),
                }
            }
            ("EcPoint", [Value(x), Value(y)]) => {
                let p = prime();
                let cell = |v: &BigInt| !v.is_negative() && *v < p;
                let curve = || ((y * y - x * x * x - x - ec_beta()) % &p).is_zero();
                if (x.is_zero() && y.is_zero()) || (cell(x) && cell(y) && curve()) {
                    Ok(())
                } else {
                    Err("invalid point constant")
                }
            }
            ("Enum" | "NonZero" | "EcPoint", _) => Err(mismatch),
            (generic, [Value(v)]) => {
                let (lo, hi) = match generic {
                    "felt252" => (BigInt::one() - prime(), prime() - 1),
                    "bytes31" => (BigInt::zero(), (BigInt::one() << 248) - 1),
                    "ContractAddress" | "ClassHash" => (BigInt::zero(), (BigInt::one() << 251) - 1),
                    _ => bounds(long).ok_or("unsupported const type")?,
                };
                if lo <= *v && *v <= hi {
                    Ok(())
                } else if bounds(long).is_some() {
                    Err("integer constant outside type range")
                } else {
                    Err("constant outside type range")
                }
            }
            _ => Err(mismatch),
        }
    }

    /// Whether valid data of this type is a supported nonzero constant.
    fn nonzero(&self, long: &LongId, data: &[GenericArg]) -> Check<bool> {
        use GenericArg::Value;
        Ok(match (long.generic.as_str(), data) {
            ("EcPoint", [_, Value(y)]) => !y.is_zero(),
            ("Struct", limbs) => {
                let tag = |name| {
                    matches!((long.args.first(), self.tags.get(name)),
                        (Some(GenericArg::UserType(u)), Some(tag)) if u == tag)
                };
                if !(tag("u256") && limbs.len() == 2 || tag("u512") && limbs.len() == 4) {
                    return Ok(false);
                }
                let mut nonzero = false;
                for limb in limbs {
                    let (ty, data) = self.of_constant(limb)?;
                    let [Value(v)] = data else { return Ok(false) };
                    if self.get(ty)?.0.generic != "u128" {
                        return Ok(false);
                    }
                    nonzero |= !v.is_zero();
                }
                nonzero
            }
            ("ContractAddress" | "ClassHash", _) => false,
            (_, [Value(v)]) => !v.is_zero(),
            _ => false,
        })
    }
}
