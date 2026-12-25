//! Number the values of a function.
//!
//! The lists here say which operations are functions of their operands, as the checker reads them
//! (`Improve/Read.lean`). They are a search aid: a wrong entry gives a use that the checker refuses.

use std::collections::{BTreeMap, BTreeSet};

use hc_compile::registry::prime;
use hc_sierra::{GenericArg, SierraProgram, TypeId};
use num_bigint::BigInt;

use super::super::body::{Body, From, Info, Pass, Values, moves};
use super::number::word;

/// The types of a program.
#[derive(Default)]
pub(in crate::engine) struct Types {
    /// Cells that an operation takes first and gives back first.
    pub(in crate::engine) cursors: BTreeSet<u64>,
    pub(in crate::engine) ranges: BTreeMap<u64, (BigInt, BigInt)>,
    /// The type inside `NonZero`.
    pub(in crate::engine) positive: BTreeMap<u64, u64>,
    pub(in crate::engine) long: BTreeMap<u64, (String, Vec<GenericArg>)>,
}

const CURSORS: [&str; 12] = [
    "RangeCheck",
    "RangeCheck96",
    "Bitwise",
    "Pedersen",
    "Poseidon",
    "EcOp",
    "AddMod",
    "MulMod",
    "SegmentArena",
    "GasBuiltin",
    "System",
    "BuiltinCosts",
];

impl Types {
    pub(in crate::engine) fn new(p: &SierraProgram) -> Self {
        let mut types = Self::default();
        for t in &p.types {
            types.add(t.id.0, &t.long.generic, &t.long.args);
        }
        types
    }

    pub(super) fn add(&mut self, t: u64, name: &str, args: &[GenericArg]) {
        self.long.insert(t, (name.into(), args.to_vec()));
        if CURSORS.contains(&name) {
            self.cursors.insert(t);
        }
        let bits =
            |digits: &str| digits.parse::<u32>().ok().filter(|n| [8, 16, 32, 64, 128].contains(n));
        let range = if name == "felt252" {
            Some((BigInt::ZERO, prime() - 1))
        } else if let Some(n) = name.strip_prefix('u').and_then(bits) {
            Some((BigInt::ZERO, (BigInt::from(1) << n) - 1))
        } else if let Some(n) = name.strip_prefix('i').and_then(bits) {
            let half = BigInt::from(1) << (n - 1);
            Some((-half.clone(), half - 1))
        } else {
            match (name, args) {
                ("BoundedInt", [GenericArg::Value(lo), GenericArg::Value(hi)]) => {
                    Some((lo.clone(), hi.clone()))
                }
                ("NonZero", [GenericArg::Type(TypeId(u))]) => {
                    self.positive.insert(t, *u);
                    self.ranges.get(u).map(|(lo, hi)| (lo.clone().max(1.into()), hi.clone()))
                }
                _ => None,
            }
        };
        if let Some(range) = range {
            self.ranges.insert(t, range);
        }
    }

    /// A short name, with the arguments that matter to a reader.
    pub(in crate::engine) fn name(&self, t: u64) -> String {
        let Some((name, args)) = self.long.get(&t) else { return format!("[{t}]") };
        let args: Vec<_> = args.iter().map(|a| self.arg(a)).collect();
        if args.is_empty() { name.clone() } else { format!("{name}<{}>", args.join(", ")) }
    }

    pub(in crate::engine) fn arg(&self, a: &GenericArg) -> String {
        match a {
            GenericArg::Type(t) => self.name(t.0),
            GenericArg::Value(n) => n.to_string(),
            GenericArg::UserType(_) => "_".into(),
            GenericArg::UserFunc(f) => format!("function {}", f.0),
            GenericArg::Libfunc(l) => format!("libfunc {}", l.0),
        }
    }

    /// How many of these operands are cursors.
    pub(in crate::engine) fn lead(&self, params: &[u64]) -> usize {
        params.iter().take_while(|t| self.cursors.contains(t)).count()
    }

    /// The number that a constant type stands for.
    fn constant(&self, t: u64) -> Option<BigInt> {
        let (name, args) = self.long.get(&t)?;
        match (name.as_str(), args.as_slice()) {
            ("Const", [GenericArg::Type(_), GenericArg::Value(n)]) => Some(n.clone()),
            ("Const", [GenericArg::Type(outer), GenericArg::Type(inner)])
                if self.positive.contains_key(&outer.0) =>
            {
                self.constant(inner.0)
            }
            _ => None,
        }
    }
}

/// The branch and the results depend on the operands alone.
pub(in crate::engine) fn settled(name: &str) -> bool {
    if let Some((_, rest)) = word(name) {
        return matches!(
            rest,
            "overflowing_add" | "overflowing_sub" | "safe_divmod" | "eq" | "is_zero" | "wide_mul"
        ) || (rest == "try_from_felt252" && name != "u128_try_from_felt252");
    }
    matches!(
        name,
        "pedersen"
            | "hades_permutation"
            | "storage_base_address_from_felt252"
            | "storage_base_address_const"
            | "storage_address_from_base_and_offset"
            | "contract_address_const"
            | "class_hash_const"
            | "felt252_add"
            | "felt252_sub"
            | "felt252_mul"
            | "felt252_is_zero"
            | "bool_to_felt252"
            | "bool_and_impl"
            | "bool_or_impl"
            | "bool_xor_impl"
            | "bool_not_impl"
            | "u128s_from_felt252"
            | "bitwise"
            | "contract_address_try_from_felt252"
            | "class_hash_try_from_felt252"
            | "storage_address_try_from_felt252"
            | "downcast"
            | "bounded_int_add"
            | "bounded_int_sub"
            | "bounded_int_mul"
            | "bounded_int_div_rem"
            | "bounded_int_constrain"
            | "bounded_int_is_zero"
            | "array_len"
            | "array_get"
            | "u256_is_zero"
    )
}

/// What is known on every path to a line.
#[derive(Clone, Default)]
pub(in crate::engine) struct Facts {
    pub(in crate::engine) vars: BTreeMap<u64, u32>,
    /// Lines that ran, each with the branch that it took.
    pub(in crate::engine) ran: BTreeSet<(usize, usize)>,
    /// Lines that ran, whichever branch each took.
    pub(in crate::engine) passed: BTreeSet<usize>,
}

/// The values of a line that ran.
#[derive(Clone, Default)]
pub(in crate::engine) struct Trace {
    pub(in crate::engine) args: Vec<u32>,
    pub(in crate::engine) outs: Vec<Vec<u32>>,
}

/// The values of one function.
#[derive(Default)]
pub(in crate::engine) struct Scan {
    values: Values,
    pub(in crate::engine) constants: BTreeMap<u32, BigInt>,
    pub(in crate::engine) traces: BTreeMap<usize, Trace>,
    /// For a value that a place gets where paths meet, the values that it can be.
    merged: BTreeMap<u32, BTreeSet<u32>>,
    /// Values that the function returns.
    returned: BTreeSet<u32>,
}

/// The results that something in a function takes, with the lines that do. Lines that only move or
/// drop a value do not count. A line that computes the same again does not need the first result.
pub(in crate::engine) struct Readers {
    /// The results of each line, by branch.
    outs: BTreeMap<usize, Vec<Vec<u32>>>,
    lines: BTreeMap<u32, BTreeSet<usize>>,
    returned: BTreeSet<u32>,
}

impl Readers {
    pub(super) fn new(pass: &Pass<'_>, types: &Types, body: &Body) -> Self {
        let mut lines: BTreeMap<u32, BTreeSet<usize>> = BTreeMap::new();
        let mut scan = Scan::default();
        scan.values.apart = true;
        scan.walk(
            pass,
            types,
            body,
            |_| true,
            |_, i, info, args, _| {
                let name = info.name.as_str();
                if moves(name) || matches!(name, "drop" | "dup" | "snapshot_take" | "store_local") {
                    return;
                }
                for x in args {
                    lines.entry(*x).or_default().insert(body.lines[i].mark);
                }
            },
        );
        // What takes a value from several paths takes each of the values that it can be.
        let mut returned = scan.returned;
        for (x, all) in &scan.merged {
            let takers = lines.get(x).cloned().unwrap_or_default();
            for y in all {
                lines.entry(*y).or_default().extend(&takers);
            }
            if returned.contains(x) {
                returned.extend(all);
            }
        }
        let outs = scan.traces.into_iter().map(|(mark, trace)| (mark, trace.outs)).collect();
        Self { outs, lines, returned }
    }

    /// Something other than these lines needs result `j` of branch `b` of a line.
    pub(in crate::engine) fn beyond(
        &self,
        (line, b, j): (usize, usize, usize),
        lines: &BTreeSet<usize>,
    ) -> bool {
        let value = self.outs.get(&line).and_then(|outs| outs.get(b)?.get(j)).copied();
        let Some(value) = value else { return true };
        self.returned.contains(&value)
            || self.lines.get(&value).is_some_and(|all| !all.is_subset(lines))
    }
}

impl Scan {
    /// Walk the lines, predecessors first. `see` gets each line with its operands before it runs.
    /// Lines in `keep` stay in the facts.
    pub(in crate::engine) fn walk(
        &mut self,
        pass: &Pass<'_>,
        types: &Types,
        body: &Body,
        keep: impl Fn(&Info) -> bool,
        mut see: impl FnMut(&Self, usize, &Info, &[u32], &Facts),
    ) {
        let place = body.places();
        let mut before: Vec<Option<Facts>> = vec![None; body.lines.len() + 1];
        let vars = body.params.iter().map(|&v| (v, self.values.fresh())).collect();
        before[0] = Some(Facts { vars, ..Facts::default() });
        for (i, line) in body.lines.iter().enumerate() {
            let Some(mut facts) = before[i].take() else { continue };
            if line.dead {
                self.join(&mut before[i + 1], facts);
                continue;
            }
            let Some(info) = pass.info(line) else {
                self.returned.extend(line.args.iter().filter_map(|x| facts.vars.get(x)));
                continue;
            };
            let args: Vec<u32> = line
                .args
                .iter()
                .map(|x| facts.vars.get(x).copied().unwrap_or_else(|| self.values.fresh()))
                .collect();
            see(self, i, info, &args, &facts);
            for x in &line.args {
                facts.vars.remove(x);
            }
            let kept = keep(info);
            let outs: Vec<Vec<u32>> = line
                .branches
                .iter()
                .enumerate()
                .map(|(b, (_, outs))| self.results(types, info, &args, b, outs.len()))
                .collect();
            for (b, ((to, vars), results)) in line.branches.iter().zip(&outs).enumerate() {
                let mut next = facts.clone();
                if kept {
                    next.ran.insert((line.mark, b));
                    next.passed.insert(line.mark);
                }
                next.vars.extend(vars.iter().copied().zip(results.iter().copied()));
                let to = to.map_or(i + 1, |mark| place[&mark]);
                self.join(&mut before[to], next);
            }
            if kept {
                self.traces.insert(line.mark, Trace { args, outs });
            }
        }
    }

    fn results(
        &mut self,
        types: &Types,
        info: &Info,
        args: &[u32],
        b: usize,
        n: usize,
    ) -> Vec<u32> {
        let values = &mut self.values;
        let name = info.name.as_str();
        match (name, args) {
            (_, [x]) if n == 1 && (moves(name) || (b == 1 && name.ends_with("_is_zero"))) => {
                vec![*x]
            }
            ("store_local", [_, x]) => vec![*x],
            ("dup" | "snapshot_take", [x]) if n == 2 => vec![*x; 2],
            ("struct_construct", _) if n == 1 => {
                let x = values.of("struct".into(), args);
                values.parts.insert(x, args.to_vec());
                vec![x]
            }
            ("struct_deconstruct", [x]) => match values.parts.get(x) {
                Some(parts) if parts.len() == n => parts.clone(),
                _ => (0..n).map(|j| values.of(format!("part {j}"), args)).collect(),
            },
            ("const_as_immediate" | "u128_const", []) if n == 1 => {
                let number = match info.args.as_slice() {
                    [GenericArg::Type(t)] => types.constant(t.0),
                    [GenericArg::Value(n)] => Some(n.clone()),
                    _ => None,
                };
                let what = number
                    .as_ref()
                    .map_or_else(|| info.spelling.clone(), |n| format!("number {n}"));
                let x = values.of(what, args);
                if let Some(n) = number {
                    self.constants.insert(x, n);
                }
                vec![x]
            }
            _ if settled(name) => {
                let k = types.lead(&info.params).min(n);
                (0..n)
                    .map(|j| {
                        if j < k {
                            values.fresh()
                        } else {
                            let what = format!("{} {b} {}", info.spelling, j - k);
                            values.of(what, args.get(k..).unwrap_or_default())
                        }
                    })
                    .collect()
            }
            _ => (0..n).map(|_| values.fresh()).collect(),
        }
    }

    /// Keep what holds on both paths.
    fn join(&mut self, old: &mut Option<Facts>, new: Facts) {
        let Some(old) = old else {
            *old = Some(new);
            return;
        };
        for (var, x) in &mut old.vars {
            let other = new.vars.get(var);
            if other != Some(x) {
                let mut all = self.origins(*x);
                all.extend(other.into_iter().flat_map(|y| self.origins(*y)));
                *x = self.values.fresh();
                if other.is_some() {
                    self.merged.insert(*x, all);
                }
            }
        }
        old.ran.retain(|line| new.ran.contains(line));
        old.passed.retain(|line| new.passed.contains(line));
    }

    /// The values that a value can be, on the paths that lead here.
    pub(super) fn origins(&self, x: u32) -> BTreeSet<u32> {
        self.merged.get(&x).cloned().unwrap_or_else(|| BTreeSet::from([x]))
    }
}

/// Where a value of a match is, with its variable and type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    /// An operand of the line that the rule replaces.
    Here(usize),
    There(From),
}
