//! What one operation does: its results on each branch, what a branch says about the operands, and what
//! others can see of it.
//!
//! An operation without a rule here gives unknown values, and each of its branches can be taken. Only an
//! operation that takes the system pointer can make a system call. One that this file does not know is an
//! effect of its own, so that no effect can hide behind a new name.

use std::collections::BTreeMap;
use std::rc::Rc;

use hc_sierra::{GenericArg, Invocation, LongId, TypeId};
use num_bigint::{BigInt, BigUint};

use super::value::{Case, Facts, Relation, Sources, Term, Test, Val};
use crate::diff::program::Program;

/// Something that an operation does besides its results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Effect {
    Read {
        at: Val,
    },
    Write {
        at: Val,
        value: Val,
    },
    /// A system call that runs other code: its name, whose code, and which entry point.
    Call {
        kind: &'static str,
        target: Val,
        selector: Option<Val>,
    },
    ReplaceClass {
        class: Val,
    },
    Event {
        keys: Val,
    },
    Message {
        to: Val,
    },
    /// A question about a block or about the class of a contract.
    Question {
        kind: &'static str,
    },
    /// A system call that only computes, such as a hash.
    Computation {
        name: String,
    },
    /// A field of the execution info takes part in a computation.
    Uses {
        field: &'static str,
    },
    /// A read of the gas that is left.
    Gas,
    /// The run ends in a panic with this data.
    Panic {
        data: Val,
    },
    /// An operation that this file does not know, or that only a test can run.
    Unknown {
        name: String,
    },
}

/// What happens on a branch.
#[derive(Debug)]
pub(super) struct Way {
    pub(super) results: Vec<Val>,
    pub(super) facts: Facts,
}

/// The branches in their order. `None` stands for one that no run can take.
#[derive(Debug, Default)]
pub(super) struct Step {
    pub(super) ways: Vec<Option<Way>>,
    pub(super) effects: Vec<Effect>,
}

type Ways = Vec<Option<Way>>;

/// 2^251 + 17 * 2^192 + 1
fn prime() -> BigUint {
    (BigUint::from(1u8) << 251) + (BigUint::from(17u8) << 192) + 1u8
}

/// A number as an element of the field.
fn felt(n: &BigInt) -> BigUint {
    let p = BigInt::from(prime());
    let n = ((n % &p) + &p) % &p;
    n.to_biguint().unwrap_or_default()
}

fn number(n: &BigInt) -> Val {
    Val::number(felt(n))
}

fn known(v: &Val) -> Option<&BigUint> {
    match v {
        Val::Num(n) => Some(n),
        _ => None,
    }
}

fn small(v: &Val) -> Option<usize> {
    known(v).and_then(|n| usize::try_from(n).ok())
}

fn way(results: Vec<Val>) -> Way {
    Way { results, facts: Facts::default() }
}

/// The first of two branches if `first`, or the second.
fn choose(first: Option<bool>, yes: Way, no: Way) -> Ways {
    match first {
        Some(true) => vec![Some(yes), None],
        Some(false) => vec![None, Some(no)],
        None => vec![Some(yes), Some(no)],
    }
}

/// The value of a constant type.
pub(super) fn constant(program: &Program, id: TypeId) -> Option<Val> {
    let long = program.kind(id);
    let ("Const", [GenericArg::Type(of), rest @ ..]) = (long.generic.as_str(), &long.args[..])
    else {
        return None;
    };
    let nested = |arg: &GenericArg| match arg {
        GenericArg::Type(id) => constant(program, *id),
        _ => None,
    };
    match (program.kind(*of).generic.as_str(), rest) {
        ("Struct", members) => {
            Some(Val::structure(members.iter().map(nested).collect::<Option<_>>()?))
        }
        ("Enum", [GenericArg::Value(index), value]) => {
            Some(Val::variant(usize::try_from(index).ok()?, nested(value)?))
        }
        ("NonZero", [value]) => nested(value),
        (_, [GenericArg::Value(n)]) => Some(number(n)),
        _ => None,
    }
}

/// Whether a type is that of a function that can panic: an enum whose second variant has a `Panic` and an
/// array of felts.
pub(super) fn is_panic_result(program: &Program, id: TypeId) -> bool {
    let last_two = |id: TypeId, generic: &str| {
        let long = program.kind(id);
        match &long.args[..] {
            [_, GenericArg::Type(a), GenericArg::Type(b)] if long.generic == generic => {
                Some((*a, *b))
            }
            _ => None,
        }
    };
    let Some((_, bad)) = last_two(id, "Enum") else { return false };
    let Some((mark, data)) = last_two(bad, "Struct") else { return false };
    let named = matches!(&program.kind(mark).args[..], [GenericArg::UserType(name)]
        if format!("{name:#x}") == crate::names::selector("core::panics::Panic"));
    let felts = match &program.kind(data).args[..] {
        [GenericArg::Type(of)] => program.kind(*of).generic == "felt252",
        _ => false,
    };
    named && felts && program.kind(data).generic == "Array"
}

/// The least and the greatest value of a type of integers.
fn range(program: &Program, id: TypeId) -> Option<(BigInt, BigInt)> {
    let long = program.kind(id);
    if let ("BoundedInt", [GenericArg::Value(low), GenericArg::Value(high)]) =
        (long.generic.as_str(), &long.args[..])
    {
        return Some((low.clone(), high.clone()));
    }
    let (signed, bits) = long.generic.split_at_checked(1)?;
    let bits: u32 = bits.parse().ok().filter(|bits| [8, 16, 32, 64, 128].contains(bits))?;
    let one = BigInt::from(1u8);
    match signed {
        "u" => Some((BigInt::ZERO, (one << bits) - 1)),
        "i" => Some((-(one.clone() << (bits - 1)), (one << (bits - 1)) - 1)),
        _ => None,
    }
}

/// The integer that a field element stands for in a type with negative numbers.
fn signed(n: &BigUint) -> BigInt {
    let n = BigInt::from(n.clone());
    let p = BigInt::from(prime());
    if &n * 2 > p { n - p } else { n }
}

/// Operations that give their only operand back, perhaps as another type.
const KEEP: [&str; 13] = [
    "store_temp",
    "rename",
    "unwrap_non_zero",
    "upcast",
    "storage_address_from_base",
    "into_box",
    "unbox",
    "local_into_box",
    "box_forward_snapshot",
    "nullable_forward_snapshot",
    "nullable_from_box",
    "bounded_int_wrap_non_zero",
    "into_u96_guarantee",
];

/// Operations that only move values. A field of the execution info that such an operation takes is not
/// used by that.
fn moves(name: &str) -> bool {
    KEEP.contains(&name)
        || name.starts_with("struct_")
        || name.starts_with("enum_")
        || name.ends_with("_to_felt252")
        || [
            "drop",
            "dup",
            "snapshot_take",
            "store_local",
            "function_call",
            "coupon_call",
            "array_append",
            "match_nullable",
            "span_from_tuple",
            "tuple_from_span",
        ]
        .contains(&name)
        || name.starts_with("array_") && name.contains("pop")
}

/// The width of an unsigned type in front of a name, such as 8 for `u8_is_zero`.
fn unsigned(name: &str) -> Option<(u32, &str)> {
    let (digits, rest) = name.strip_prefix('u')?.split_once('_')?;
    let bits: u32 = digits.parse().ok()?;
    [8, 16, 32, 64, 128].contains(&bits).then_some((bits, rest))
}

/// The fields of the execution info in the order of the struct, for all of its versions.
const BLOCK: [&str; 3] = ["block_number", "block_timestamp", "sequencer"];
const TRANSACTION: [&str; 14] = [
    "transaction_version",
    "account",
    "max_fee",
    "signature",
    "transaction_hash",
    "chain_id",
    "nonce",
    "resource_bounds",
    "tip",
    "paymaster_data",
    "nonce_data_availability_mode",
    "fee_data_availability_mode",
    "account_deployment_data",
    "proof_facts",
];

fn execution_info(version: usize) -> Val {
    let count = [7, 13, 14][version.clamp(1, 3) - 1];
    let fields = |names: &[&'static str]| names.iter().map(|name| Val::field(name)).collect();
    Val::structure(vec![
        Val::structure(fields(&BLOCK)),
        Val::structure(fields(&TRANSACTION[..count])),
        Val::field("caller"),
        Val::field("contract"),
        Val::field("selector"),
    ])
}

/// All fields of the execution info in a value.
pub(super) fn fields(value: &Val, out: &mut Vec<&'static str>) {
    match value {
        Val::Term(term) => match &**term {
            Term::Field(name) => out.push(name),
            Term::Hash(a, b) | Term::Offset(a, b) | Term::Minus(a, b) => {
                fields(a, out);
                fields(b, out);
            }
            Term::Stored(v) | Term::From(v) => fields(v, out),
            Term::Sponge(_, vs) => vs.iter().for_each(|v| fields(v, out)),
            _ => {}
        },
        Val::OneOf(vs) | Val::Struct(vs) => vs.iter().for_each(|v| fields(v, out)),
        Val::Enum(cases) => cases.values().for_each(|case| fields(&case.value, out)),
        Val::Array(list) => list.items.iter().chain(&list.rest).for_each(|v| fields(v, out)),
        Val::Mix(_) | Val::System | Val::Num(_) => {}
    }
}

/// Every result unknown, on every branch. Cursors of builtins come first and come back first, and they
/// have no source.
fn unknown(call: &Invocation, args: &[Val]) -> Ways {
    let plain = Val::Mix(Sources::NONE);
    let cursors = args.iter().take_while(|v| **v == plain).count();
    let mixed = Val::computed(args);
    let results = |count: usize| {
        (0..count).map(|k| if k < cursors { plain.clone() } else { mixed.clone() }).collect()
    };
    call.branches.iter().map(|branch| Some(way(results(branch.results.len())))).collect()
}

/// What an operation does with these operands.
pub(super) fn step(program: &Program, call: &Invocation, args: &[Val]) -> Step {
    let long = program.operation(call.libfunc);
    let name = long.generic.as_str();
    let mut out = Step::default();
    if let Some(kind) = name.strip_suffix("_syscall") {
        match args {
            [gas, Val::System, rest @ ..] => system_call(kind, gas, rest, &mut out),
            _ => out.effects.push(Effect::Unknown { name: name.to_owned() }),
        }
    } else {
        let special = ["cheatcode", "dummy_function_call"].contains(&name);
        let known = name != "function_call" && name != "coupon_call";
        if special || !moves(name) && known && args.iter().any(Val::has_system) {
            out.effects.push(Effect::Unknown { name: name.to_owned() });
        }
        if ["get_unspent_gas", "get_available_gas", "gas_reserve_create"].contains(&name) {
            out.effects.push(Effect::Gas);
        }
        if let ("enum_init", [GenericArg::Type(to), GenericArg::Value(index)], [data]) =
            (name, &long.args[..], args)
            && *index == BigInt::from(1u8)
            && is_panic_result(program, *to)
            && !matches!(data, Val::Term(term) if **term == Term::Raised)
        {
            out.effects.push(Effect::Panic { data: data.clone() });
        }
        if name == "unsafe_panic" {
            out.effects.push(Effect::Panic { data: Val::array(vec![], None) });
        }
        out.ways = rule(program, long, args, call.branches.len()).unwrap_or_default();
    }
    if !moves(name) {
        let mut used = vec![];
        for v in args {
            fields(v, &mut used);
        }
        used.sort_unstable();
        used.dedup();
        out.effects.extend(used.into_iter().map(|field| Effect::Uses { field }));
    }
    let counts = |ways: &Ways| {
        ways.len() == call.branches.len()
            && ways.iter().zip(&call.branches).all(|(way, branch)| {
                way.as_ref().is_none_or(|way| way.results.len() == branch.results.len())
            })
    };
    // A rule that does not fit the declaration says nothing.
    if !counts(&out.ways) {
        out.ways = unknown(call, args);
        if name.ends_with("_syscall") {
            // The system pointer goes on, or later calls would be lost.
            for way in out.ways.iter_mut().flatten() {
                if let Some(second) = way.results.get_mut(1) {
                    *second = Val::System;
                }
            }
        }
    }
    out
}

/// The rule for an operation without system pointer. No rule means that nothing is known.
fn rule(program: &Program, long: &LongId, args: &[Val], branches: usize) -> Option<Ways> {
    let name = long.generic.as_str();
    let one = |results: Vec<Val>| Some(vec![Some(way(results))]);
    if KEEP.contains(&name) {
        return one(args.to_vec()).filter(|_| args.len() == 1);
    }
    if let Some(ways) = structure(name, long, args, branches).or_else(|| array(name, args)) {
        return Some(ways);
    }
    if let Some(ways) = arithmetic(program, name, long, args) {
        return Some(ways);
    }
    match (name, args) {
        ("drop", [_]) | ("jump" | "branch_align", []) => one(vec![]),
        ("dup" | "snapshot_take", [v]) => one(vec![v.clone(), v.clone()]),
        ("store_local", [_, v]) => one(vec![v.clone()]),
        ("const_as_immediate" | "const_as_box", []) => match long.args.first()? {
            GenericArg::Type(id) => one(vec![constant(program, *id)?]),
            _ => None,
        },
        (_, []) if name.ends_with("_const") => match &long.args[..] {
            [GenericArg::Value(n)] => one(vec![number(n)]),
            _ => None,
        },
        (_, [v]) if name.ends_with("_to_felt252") && name != "bool_to_felt252" => {
            one(vec![v.clone()])
        }
        ("pedersen", [cursor, a, b]) => {
            one(vec![cursor.clone(), Val::term(Term::Hash(a.clone(), b.clone()))])
        }
        ("hades_permutation", [cursor, a, b, c]) => {
            let result = |k| Val::term(Term::Sponge(k, [a.clone(), b.clone(), c.clone()]));
            one(vec![cursor.clone(), result(0), result(1), result(2)])
        }
        ("storage_base_address_from_felt252", [cursor, v]) => {
            let top = (BigUint::from(1u8) << 251) - 256u32;
            let base = known(v).map_or_else(|| v.clone(), |n| Val::number(n % top));
            one(vec![cursor.clone(), base])
        }
        ("storage_address_from_base_and_offset", [base, by]) => {
            one(vec![match (known(base), known(by)) {
                (_, Some(n)) if *n == BigUint::ZERO => base.clone(),
                (Some(a), Some(b)) => Val::number(a + b),
                _ => Val::term(Term::Offset(base.clone(), by.clone())),
            }])
        }
        ("match_nullable", [v]) => Some(vec![Some(way(vec![])), Some(way(vec![v.clone()]))]),
        _ => None,
    }
}

fn structure(name: &str, long: &LongId, args: &[Val], branches: usize) -> Option<Ways> {
    let one = |results: Vec<Val>| Some(vec![Some(way(results))]);
    match (name, args) {
        ("struct_construct", members) => one(vec![Val::structure(members.to_vec())]),
        (
            "struct_deconstruct" | "struct_snapshot_deconstruct" | "struct_boxed_deconstruct",
            [Val::Struct(members)],
        ) => one(members.to_vec()),
        ("enum_init", [v]) => match &long.args[..] {
            [_, GenericArg::Value(index)] => {
                one(vec![Val::variant(usize::try_from(index).ok()?, v.clone())])
            }
            _ => None,
        },
        (
            "enum_match" | "enum_match_v2" | "enum_snapshot_match" | "enum_boxed_match",
            [Val::Enum(cases)],
        ) => {
            let of = |index| {
                let case = cases.get(&index)?;
                Some(Way { results: vec![case.value.clone()], facts: case.facts.clone() })
            };
            Some((0..branches).map(of).collect())
        }
        ("bool_not_impl", [Val::Enum(cases)]) => {
            let other = cases.iter().map(|(index, case)| (1 - index.min(&1), case.clone()));
            one(vec![Val::Enum(Rc::new(other.collect()))])
        }
        ("bool_and_impl" | "bool_or_impl", [Val::Enum(a), Val::Enum(b)]) => {
            // For `and`, the answer is 1 only if both are, and 0 if one of them is. `or` is the mirror.
            let both = usize::from(name == "bool_and_impl");
            let mut out = BTreeMap::new();
            if let (Some(a), Some(b)) = (a.get(&both), b.get(&both)) {
                out.insert(both, Case { value: a.value.clone(), facts: a.facts.and(&b.facts) });
            }
            let sides = [a.get(&(1 - both)), b.get(&(1 - both))].into_iter().flatten();
            let either = sides
                .cloned()
                .reduce(|a, b| Case { value: a.value.or(&b.value), facts: a.facts.or(&b.facts) });
            if let Some(case) = either {
                out.insert(1 - both, case);
            }
            one(vec![Val::Enum(Rc::new(out))])
        }
        ("bool_to_felt252", [Val::Enum(cases)]) if cases.len() == 1 => {
            one(vec![Val::number(*cases.keys().next()?)])
        }
        _ => None,
    }
}

fn array(name: &str, args: &[Val]) -> Option<Ways> {
    let one = |results: Vec<Val>| Some(vec![Some(way(results))]);
    match (name, args) {
        ("array_new", []) => return one(vec![Val::array(vec![], None)]),
        ("span_from_tuple", [Val::Struct(members)]) => {
            return one(vec![Val::array(members.to_vec(), None)]);
        }
        (
            "array_snapshot_pop_front" | "array_pop_front" | "array_pop_front_consume",
            [Val::Term(term)],
        ) if let Term::ArgumentsFrom(k) = **term => {
            let rest = Val::Term(Rc::new(Term::ArgumentsFrom(k + 1)));
            let left = if name.ends_with("consume") { vec![] } else { args.to_vec() };
            let first = Val::Term(Rc::new(Term::Argument(k)));
            return Some(vec![Some(way(vec![rest, first])), Some(way(left))]);
        }
        ("array_get", [cursor, Val::Term(term), Val::Num(at)])
            if let Term::ArgumentsFrom(k) = **term =>
        {
            let at = k.checked_add(usize::try_from(&**at).ok()?)?;
            let item = Val::Term(Rc::new(Term::Argument(at)));
            return Some(vec![
                Some(way(vec![cursor.clone(), item])),
                Some(way(vec![cursor.clone()])),
            ]);
        }
        _ => {}
    }
    let at = usize::from(["array_get", "array_slice"].contains(&name));
    let list = args.get(at)?.elements()?;
    let len = list.len();
    let end = Val::array(vec![], None);
    match (name, args) {
        ("array_append", [_, new]) => one(vec![Val::Array(Rc::new(list.and(new)))]),
        ("array_len", [_]) => {
            one(vec![len.map_or_else(|| Val::Mix(args[0].sources()), Val::number)])
        }
        ("array_snapshot_pop_front" | "array_pop_front" | "array_pop_front_consume", [_]) => {
            let left = if name.ends_with("consume") { vec![] } else { vec![end] };
            let some = match (&list.items[..], &list.rest) {
                ([first, rest @ ..], more) => {
                    Some(way(vec![Val::array(rest.to_vec(), more.clone()), first.clone()]))
                }
                ([], Some(more)) => {
                    Some(way(vec![Val::array(vec![], Some(more.clone())), more.clone()]))
                }
                ([], None) => None,
            };
            Some(vec![some, if list.items.is_empty() { Some(way(left)) } else { None }])
        }
        ("array_snapshot_pop_back", [_]) => {
            let some = match (&list.items[..], &list.rest) {
                ([rest @ .., end], None) => {
                    Some(way(vec![Val::array(rest.to_vec(), None), end.clone()]))
                }
                (_, None) => None,
                // One of the elements in front can be the last one.
                (_, Some(_)) => {
                    let any = list.any()?;
                    Some(way(vec![Val::array(vec![], Some(any.clone())), any]))
                }
            };
            Some(vec![some, if list.items.is_empty() { Some(way(vec![end])) } else { None }])
        }
        ("array_get", [cursor, _, at]) => {
            let out = Some(way(vec![cursor.clone()]));
            let Some(any) = list.any() else { return Some(vec![None, out]) };
            let get = |v: &Val| Some(way(vec![cursor.clone(), v.clone()]));
            Some(match (small(at), len) {
                (Some(k), _) if k < list.items.len() => vec![get(&list.items[k]), None],
                (Some(_), Some(_)) => vec![None, out],
                _ => vec![get(&any), out],
            })
        }
        ("array_slice", [cursor, _, start, count]) => {
            let out = Some(way(vec![cursor.clone()]));
            let get = |v: Val| Some(way(vec![cursor.clone(), v]));
            Some(match (small(start), small(count), len) {
                (Some(a), Some(n), Some(len)) => match a.checked_add(n) {
                    Some(b) if b <= len => {
                        vec![get(Val::array(list.items[a..b].to_vec(), None)), None]
                    }
                    _ => vec![None, out],
                },
                _ => vec![get(Val::array(vec![], list.any())), out],
            })
        }
        _ => None,
    }
}

/// Whether a test says something that a reader of the report wants to know.
fn telling(test: &Test) -> bool {
    let sources = Sources::CALLER
        .with(Sources::ACCOUNT)
        .with(Sources::STORAGE)
        .with(Sources::ANSWERS)
        .with(Sources::NETWORK);
    test.sources().meets(sources) || test.checks_sender()
}

fn when(results: Vec<Val>, left: &Val, relation: Relation, right: &Val) -> Way {
    let test = Test { left: left.clone(), relation, right: right.clone() };
    let facts = Facts::default();
    Way { results, facts: if telling(&test) { facts.with(test) } else { facts } }
}

/// The answer to `v == 0`: nothing on the first branch, and the number on the second.
fn is_zero(v: &Val) -> Ways {
    let zero = Val::number(0u8);
    let (left, right) = match v {
        Val::Term(term) => match &**term {
            Term::Minus(a, b) => (a, b),
            _ => (v, &zero),
        },
        _ => (v, &zero),
    };
    choose(
        known(v).map(|n| *n == BigUint::ZERO),
        when(vec![], left, Relation::Equal, right),
        when(vec![v.clone()], left, Relation::Differ, right),
    )
}

fn arithmetic(program: &Program, name: &str, long: &LongId, args: &[Val]) -> Option<Ways> {
    let one = |results: Vec<Val>| Some(vec![Some(way(results))]);
    let mixed = || Val::computed(args);
    match (name, args) {
        ("felt252_is_zero" | "bounded_int_is_zero", [v]) => return Some(is_zero(v)),
        ("felt252_add" | "bounded_int_add", [a, b]) => {
            return one(vec![match (known(a), known(b)) {
                (Some(a), Some(b)) => Val::number((a + b) % prime()),
                (Some(n), _) if *n == BigUint::ZERO => b.clone(),
                (_, Some(n)) if *n == BigUint::ZERO => a.clone(),
                (_, Some(_)) => Val::term(Term::Offset(a.clone(), b.clone())),
                (Some(_), _) => Val::term(Term::Offset(b.clone(), a.clone())),
                _ => mixed(),
            }]);
        }
        ("felt252_sub" | "bounded_int_sub", [a, b]) => {
            return one(vec![match (known(a), known(b)) {
                (Some(a), Some(b)) => Val::number((a + prime() - b) % prime()),
                (_, Some(n)) if *n == BigUint::ZERO => a.clone(),
                _ => Val::term(Term::Minus(a.clone(), b.clone())),
            }]);
        }
        ("felt252_mul" | "bounded_int_mul", [a, b]) => {
            let product = known(a).zip(known(b)).map(|(a, b)| Val::number(a * b % prime()));
            return one(vec![product.unwrap_or_else(mixed)]);
        }
        ("bounded_int_constrain", [cursor, v]) => {
            let [_, GenericArg::Value(bound)] = &long.args[..] else { return None };
            let same = || way(vec![cursor.clone(), v.clone()]);
            return Some(choose(known(v).map(|n| signed(n) < *bound), same(), same()));
        }
        ("downcast", [cursor, v]) => {
            let [_, GenericArg::Type(to)] = &long.args[..] else { return None };
            let fits = known(v).zip(range(program, *to)).map(|(n, (low, high))| {
                let n = signed(n);
                low <= n && n <= high
            });
            let same = way(vec![cursor.clone(), v.clone()]);
            return Some(choose(fits, same, way(vec![cursor.clone()])));
        }
        ("bounded_int_div_rem", [cursor, a, b]) => return divide(cursor, a, b),
        ("u128s_from_felt252", [cursor, v]) => {
            let half = BigUint::from(1u8) << 128;
            let parts = known(v).map_or_else(
                || vec![mixed(), mixed()],
                |n| vec![Val::number(n / &half), Val::number(n % &half)],
            );
            let wide = [vec![cursor.clone()], parts].concat();
            return Some(choose(
                known(v).map(|n| *n < half),
                way(vec![cursor.clone(), v.clone()]),
                way(wide),
            ));
        }
        _ => {}
    }
    if let (Some(kind), [cursor, v]) = (name.strip_suffix("_try_from_felt252"), args) {
        let bits = match kind {
            "class_hash" | "contract_address" | "storage_address" => Some(251),
            "bytes31" => Some(248),
            _ => unsigned(&format!("{kind}_")).map(|(bits, _)| bits),
        };
        let fits = known(v).zip(bits).map(|(n, bits)| n.bits() <= u64::from(bits));
        let same = way(vec![cursor.clone(), v.clone()]);
        return Some(choose(fits, same, way(vec![cursor.clone()])));
    }
    let (bits, operation) = unsigned(name)?;
    let limit = BigUint::from(1u8) << bits;
    let both = |a: &Val, b: &Val| Some((known(a)?.clone(), known(b)?.clone()));
    match (operation, args) {
        ("is_zero", [v]) => Some(is_zero(v)),
        ("eq", [a, b]) => Some(choose(
            both(a, b).map(|(a, b)| a != b),
            when(vec![], a, Relation::Differ, b),
            when(vec![], a, Relation::Equal, b),
        )),
        ("overflowing_add", [cursor, a, b]) => {
            let sum = both(a, b).map(|(a, b)| a + b);
            let value = sum.as_ref().map_or_else(mixed, |n| Val::number(n % &limit));
            let result = way(vec![cursor.clone(), value.clone()]);
            Some(choose(sum.map(|n| n < limit), result, way(vec![cursor.clone(), value])))
        }
        ("overflowing_sub", [cursor, a, b]) => {
            let value = both(a, b).map(|(a, b)| Val::number((&limit + a - b) % &limit));
            let value = value.unwrap_or_else(mixed);
            Some(choose(
                both(a, b).map(|(a, b)| a >= b),
                when(vec![cursor.clone(), value.clone()], a, Relation::AtLeast, b),
                when(vec![cursor.clone(), value], a, Relation::Below, b),
            ))
        }
        ("safe_divmod", [cursor, a, b]) => divide(cursor, a, b),
        ("wide_mul", [a, b]) => {
            one(vec![both(a, b).map_or_else(mixed, |(a, b)| Val::number(a * b))])
        }
        _ => None,
    }
}

fn divide(cursor: &Val, a: &Val, b: &Val) -> Option<Ways> {
    let natural = |v: &Val| known(v).filter(|n| n.bits() <= 128).cloned();
    let (a, b) = (natural(a)?, natural(b)?);
    if b == BigUint::ZERO {
        return None;
    }
    Some(vec![Some(way(vec![cursor.clone(), Val::number(&a / &b), Val::number(a % b)]))])
}

/// The system calls that only compute.
fn computes(kind: &str) -> bool {
    ["keccak", "sha256_process_block", "sha512_process_block"].contains(&kind)
        || kind.starts_with("secp256k1_")
        || kind.starts_with("secp256r1_")
}

fn system_call(kind: &str, gas: &Val, args: &[Val], out: &mut Step) {
    let answer = Val::array(vec![], Some(Val::Mix(Sources::ANSWERS)));
    let call = |kind, target: &Val, selector: Option<&Val>| Effect::Call {
        kind,
        target: target.clone(),
        selector: selector.cloned(),
    };
    // The execution info is no effect. Its fields count where they are used.
    let info = |version| (None, vec![execution_info(version)]);
    let (effect, results) = match (kind, args) {
        ("storage_read", [_, at]) => {
            (Some(Effect::Read { at: at.clone() }), vec![Val::term(Term::Stored(at.clone()))])
        }
        ("storage_write", [_, at, value]) => {
            (Some(Effect::Write { at: at.clone(), value: value.clone() }), vec![])
        }
        ("call_contract", [to, selector, _]) => {
            (Some(call("call", to, Some(selector))), vec![answer])
        }
        ("library_call", [class, selector, _]) => {
            (Some(call("library call", class, Some(selector))), vec![answer])
        }
        ("meta_tx_v0", [to, selector, _, _]) => {
            (Some(call("meta transaction", to, Some(selector))), vec![answer])
        }
        ("deploy", [class, _, _, _]) => {
            (Some(call("deployment", class, None)), vec![Val::Mix(Sources::ANSWERS), answer])
        }
        ("replace_class", [class]) => (Some(Effect::ReplaceClass { class: class.clone() }), vec![]),
        ("emit_event", [keys, _]) => (Some(Effect::Event { keys: keys.clone() }), vec![]),
        ("send_message_to_l1", [to, _]) => (Some(Effect::Message { to: to.clone() }), vec![]),
        ("get_block_hash", [_]) => {
            (Some(Effect::Question { kind: "block hash" }), vec![Val::Mix(Sources::NETWORK)])
        }
        ("get_class_hash_at", [_]) => (
            Some(Effect::Question { kind: "class of a contract" }),
            vec![Val::Mix(Sources::NETWORK)],
        ),
        ("get_execution_info", []) => info(1),
        ("get_execution_info_v2", []) => info(2),
        ("get_execution_info_v3", []) => info(3),
        _ if computes(kind) => {
            let count = if kind.ends_with("_get_xy") { 2 } else { 1 };
            let result = Val::computed(args);
            (Some(Effect::Computation { name: kind.to_owned() }), vec![result; count])
        }
        _ => {
            // The number of results is unknown here, so the declaration decides.
            out.effects.push(Effect::Unknown { name: format!("{kind}_syscall") });
            return;
        }
    };
    out.effects.extend(effect);
    let failure = Val::array(vec![], Some(Val::Term(Rc::new(Term::Failure(kind.into())))));
    let done = [vec![gas.clone(), Val::System], results].concat();
    out.ways = vec![Some(way(done)), Some(way(vec![gas.clone(), Val::System, failure]))];
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term(name: &'static str) -> Val {
        Val::field(name)
    }

    #[test]
    fn a_comparison_is_known_on_its_branch() {
        let difference = Val::term(Term::Minus(term("caller"), Val::number(7u8)));
        let ways = is_zero(&difference);
        let test = |way: &Option<Way>| {
            let facts = &way.as_ref().expect("a branch").facts;
            facts.iter().flat_map(|fact| fact.iter()).cloned().collect::<Vec<_>>()
        };
        let [equal, other] = &ways[..] else { panic!("two branches") };
        assert_eq!(test(equal)[0].relation, Relation::Equal);
        assert_eq!(test(equal)[0].left, term("caller"));
        assert_eq!(test(other)[0].relation, Relation::Differ);
        assert!(is_zero(&Val::number(0u8))[1].is_none());
        assert!(is_zero(&Val::number(1u8))[0].is_none());
    }

    #[test]
    fn an_array_that_can_be_longer_has_no_length() {
        let (a, b) = (Val::number(1u8), Val::number(2u8));
        let short = Val::array(vec![a.clone()], None);
        let long = Val::array(vec![a.clone(), b.clone()], None);
        let joined = short.or(&long);
        assert_eq!(joined, Val::array(vec![a.clone()], Some(b)));
        let ways = array("array_len", std::slice::from_ref(&joined)).expect("a rule");
        assert_eq!(ways[0].as_ref().map(|w| w.results[0].clone()), Some(Val::Mix(Sources::NONE)));
        // The first element is there in both, so the array is not empty.
        let ways = array("array_pop_front", &[joined]).expect("a rule");
        assert!(ways[0].is_some() && ways[1].is_none());
        let ways = array("array_pop_front", &[Val::array(vec![], Some(a))]).expect("a rule");
        assert!(ways[0].is_some() && ways[1].is_some());
    }

    #[test]
    fn a_field_element_can_be_negative() {
        assert_eq!(signed(&felt(&BigInt::from(-5))), BigInt::from(-5));
        assert_eq!(signed(&felt(&BigInt::from(5))), BigInt::from(5));
        assert_eq!(felt(&BigInt::from(-1)), prime() - 1u8);
    }
}
