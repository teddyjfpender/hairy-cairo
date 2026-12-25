//! One Sierra program with an index, and words for its parts.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;

use anyhow::{Context, Result, ensure};
use hc_sierra::{
    Function, FunctionId, GenericArg, LibfuncId, LongId, SierraProgram, Statement, TypeId,
    next_statement,
};
use num_bigint::BigInt;

/// Names in the debug data of a class, by number. A release build can have none.
#[derive(Debug, Default)]
pub(super) struct Names {
    pub(super) types: HashMap<u64, String>,
    pub(super) functions: HashMap<u64, String>,
}

#[derive(Debug)]
pub(super) struct Program {
    pub(super) sierra: SierraProgram,
    types: HashMap<TypeId, usize>,
    libfuncs: HashMap<LibfuncId, usize>,
    functions: HashMap<FunctionId, usize>,
    /// Statements that a branch names. Only these can be reached in two ways.
    joins: HashSet<usize>,
    names: Names,
}

impl Program {
    /// Indexes a program. After this, every number in it leads to a declaration or a statement.
    pub(super) fn new(sierra: SierraProgram, names: Names) -> Result<Self> {
        let types = sierra.types.iter().enumerate().map(|(i, t)| (t.id, i)).collect();
        let libfuncs = sierra.libfuncs.iter().enumerate().map(|(i, l)| (l.id, i)).collect();
        let functions = sierra.functions.iter().enumerate().map(|(i, f)| (f.id, i)).collect();
        let mut out = Self { sierra, types, libfuncs, functions, joins: HashSet::new(), names };
        out.check()?;
        for statement in &out.sierra.statements {
            if let Statement::Invoke(call) = statement {
                out.joins.extend(call.branches.iter().filter_map(|branch| match branch.target {
                    hc_sierra::BranchTarget::Statement(n) => Some(n),
                    hc_sierra::BranchTarget::Fallthrough => None,
                }));
            }
        }
        Ok(out)
    }

    fn check(&self) -> Result<()> {
        let end = self.sierra.statements.len();
        let args = |args: &[GenericArg]| {
            args.iter().all(|arg| match arg {
                GenericArg::Type(id) => self.types.contains_key(id),
                GenericArg::UserFunc(id) => self.functions.contains_key(id),
                GenericArg::Libfunc(id) => self.libfuncs.contains_key(id),
                GenericArg::Value(_) | GenericArg::UserType(_) => true,
            })
        };
        let longs = self.sierra.types.iter().map(|t| &t.long);
        for long in longs.chain(self.sierra.libfuncs.iter().map(|l| &l.long)) {
            ensure!(args(&long.args), "{} names something that is not declared", long.generic);
        }
        for f in &self.sierra.functions {
            let mut types =
                f.param_types.iter().chain(&f.ret_types).chain(f.params.iter().map(|p| &p.1));
            ensure!(f.entry < end, "function {} starts after the program", f.id.0);
            ensure!(types.all(|id| self.types.contains_key(id)), "function {} has no type", f.id.0);
        }
        for (at, statement) in self.sierra.statements.iter().enumerate() {
            let Statement::Invoke(call) = statement else { continue };
            ensure!(self.libfuncs.contains_key(&call.libfunc), "statement {at} has no operation");
            let inside = call.branches.iter().all(|b| next_statement(at, b.target) < end);
            ensure!(inside, "statement {at} leads out of the program");
        }
        Ok(())
    }

    pub(super) fn kind(&self, id: TypeId) -> &LongId {
        &self.sierra.types[self.types[&id]].long
    }

    pub(super) fn operation(&self, id: LibfuncId) -> &LongId {
        &self.sierra.libfuncs[self.libfuncs[&id]].long
    }

    pub(super) fn position(&self, id: FunctionId) -> usize {
        self.functions[&id]
    }

    pub(super) fn function(&self, position: usize) -> Result<&Function> {
        self.sierra.functions.get(position).context("the class has no such function")
    }

    /// The statements of a function. A compiler writes the functions one after the other.
    pub(super) fn statements_of(&self, position: usize) -> Range<usize> {
        let start = self.sierra.functions.get(position).map_or(0, |f| f.entry);
        let later = self.sierra.functions.iter().map(|f| f.entry).filter(|entry| *entry > start);
        start..later.min().unwrap_or(self.sierra.statements.len())
    }

    pub(super) fn is_join(&self, statement: usize) -> bool {
        self.joins.contains(&statement)
    }

    /// The name of a function in the debug data, with its generic arguments.
    pub(super) fn full_name(&self, position: usize) -> Option<&str> {
        self.names.functions.get(&self.sierra.functions.get(position)?.id.0).map(String::as_str)
    }

    /// The name of a function for a reader, if the class has one.
    pub(super) fn known_name(&self, position: usize) -> Option<String> {
        self.full_name(position).map(plain)
    }

    pub(super) fn name(&self, position: usize) -> String {
        self.known_name(position).unwrap_or_else(|| format!("function {position}"))
    }

    pub(super) fn type_names(&self) -> impl Iterator<Item = &str> {
        self.names.types.values().chain(self.names.functions.values()).map(String::as_str)
    }

    pub(super) fn type_name(&self, id: TypeId) -> Option<&str> {
        self.names.types.get(&id.0).map(String::as_str)
    }

    /// The functions that a function calls, by position.
    pub(super) fn calls(&self, position: usize) -> Vec<usize> {
        let Some(first) = self.sierra.functions.get(position).map(|f| f.entry) else {
            return vec![];
        };
        let (mut seen, mut todo, mut out) = (HashSet::new(), vec![first], vec![]);
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            if let Statement::Invoke(call) = &self.sierra.statements[at] {
                out.extend(self.operation(call.libfunc).args.iter().filter_map(|arg| match arg {
                    GenericArg::UserFunc(id) => Some(self.position(*id)),
                    _ => None,
                }));
                todo.extend(call.branches.iter().map(|b| next_statement(at, b.target)));
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// All functions that these lead to, with them.
    pub(super) fn reach(&self, first: usize) -> HashSet<usize> {
        let (mut seen, mut todo) = (HashSet::new(), vec![first]);
        while let Some(at) = todo.pop() {
            if seen.insert(at) {
                todo.extend(self.calls(at));
            }
        }
        seen
    }

    /// Names that two builds can have in common. Before 2.21 the compiler named a loop after its place
    /// in the file, which any edit before it moves. Later it counts the loops of a function, and here
    /// all loops get such a number.
    pub(super) fn common_names(&self) -> BTreeMap<String, usize> {
        let mut out = BTreeMap::new();
        let mut loops: BTreeMap<(String, String), Vec<(u64, usize)>> = BTreeMap::new();
        for position in 0..self.sierra.functions.len() {
            let Some(name) = self.full_name(position) else { continue };
            if let Some((before, place, after)) = place_of_loop(name) {
                loops.entry((before.into(), after.into())).or_default().push((place, position));
            } else {
                out.insert(name.to_owned(), position);
            }
        }
        for ((before, after), mut places) in loops {
            places.sort_unstable();
            for (number, (_, position)) in places.into_iter().enumerate() {
                out.insert(format!("{before}::{{loop#{number}}}{after}"), position);
            }
        }
        out
    }

    /// A type for a reader. Structs and enums have a name only in the debug data.
    pub(super) fn describe_type(&self, id: TypeId) -> String {
        self.type_text(id, 0)
    }

    fn type_text(&self, id: TypeId, depth: usize) -> String {
        let long = self.kind(id);
        if long.generic == "Const" {
            let values: Vec<String> = long.args[1.min(long.args.len())..]
                .iter()
                .filter_map(|arg| match arg {
                    GenericArg::Value(value) => Some(number(value)),
                    GenericArg::Type(id) if depth < 4 => Some(self.type_text(*id, depth + 1)),
                    _ => None,
                })
                .collect();
            return if values.len() == 1 {
                values[0].clone()
            } else {
                format!("({})", values.join(", "))
            };
        }
        if let Some(name) = self.type_name(id) {
            return short(name);
        }
        if matches!(long.args.first(), Some(GenericArg::UserType(_))) {
            return format!("unnamed {}", long.generic.to_lowercase());
        }
        self.with_args(long, depth)
    }

    /// A type with all its parts, for two types that look the same to a reader.
    pub(super) fn explain_type(&self, id: TypeId) -> String {
        self.with_args(self.kind(id), 0)
    }

    fn with_args(&self, long: &LongId, depth: usize) -> String {
        let args: Vec<String> = long
            .args
            .iter()
            .map(|arg| match arg {
                GenericArg::Type(id) if depth < 4 => self.type_text(*id, depth + 1),
                GenericArg::Type(_) | GenericArg::Libfunc(_) => "..".into(),
                GenericArg::Value(value) => number(value),
                GenericArg::UserType(_) => "unnamed".into(),
                GenericArg::UserFunc(id) => last(&self.name(self.position(*id))),
            })
            .collect();
        if args.is_empty() {
            long.generic.clone()
        } else {
            format!("{}<{}>", long.generic, args.join(", "))
        }
    }

    /// An operation for a reader.
    pub(super) fn describe(&self, id: LibfuncId) -> String {
        self.with_args(self.operation(id), 0)
    }
}

/// A number, and the text that it holds if it looks like a short string.
fn number(value: &BigInt) -> String {
    let (sign, bytes) = value.to_bytes_be();
    let readable = bytes.len() >= 3 && bytes.iter().all(|b| *b == b' ' || b.is_ascii_graphic());
    match String::from_utf8(bytes) {
        Ok(text) if readable && sign == num_bigint::Sign::Plus => format!("'{text}'"),
        _ if value.bits() > 64 => format!("{value:#x}"),
        _ => value.to_string(),
    }
}

/// A name without its generic arguments.
pub(super) fn plain(name: &str) -> String {
    let (mut out, mut depth) = (String::new(), 0usize);
    for c in name.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            c if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out.replace("::::", "::").trim_end_matches("::").to_owned()
}

/// The last part of a path.
pub(super) fn last(path: &str) -> String {
    path.rsplit("::").next().unwrap_or(path).to_owned()
}

/// A type as text with only the last part of each path.
pub(super) fn short(name: &str) -> String {
    let (mut out, mut word) = (String::new(), String::new());
    let name = name.replace("::<", "<");
    for c in name.chars() {
        if c.is_alphanumeric() || c == '_' || c == ':' {
            word.push(c);
        } else {
            out += &last(&word);
            word.clear();
            out.push(c);
        }
    }
    out + &last(&word)
}

/// The parts around the place in the name of a loop: `f[12-80]` in newer and `f[expr12]` in older
/// versions.
fn place_of_loop(name: &str) -> Option<(&str, u64, &str)> {
    name.match_indices('[').find_map(|(at, _)| {
        let (inside, after) = name[at + 1..].split_once(']')?;
        let digits = match inside.split_once('-') {
            Some((start, end)) if end.bytes().all(|b| b.is_ascii_digit()) => start,
            Some(_) => return None,
            None => inside.strip_prefix("expr")?,
        };
        Some((&name[..at], digits.parse().ok()?, after))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_readable() {
        assert_eq!(plain("a::b::<c::D, e::<f>>::g"), "a::b::g");
        assert_eq!(short("core::option::Option::<core::integer::u256>"), "Option<u256>");
        assert_eq!(short("(core::felt252, @a::B)"), "(felt252, @B)");
    }

    #[test]
    fn a_loop_has_a_place_in_its_name() {
        assert_eq!(place_of_loop("a::f[12-80]"), Some(("a::f", 12, "")));
        assert_eq!(place_of_loop("a::f[expr7]{x}"), Some(("a::f", 7, "{x}")));
        for name in ["a::f::{loop#0}", "a::f::<[u8; 4]>", "a::f[", "a::f[a-b]", "a::f"] {
            assert_eq!(place_of_loop(name), None, "{name}");
        }
    }

    #[test]
    fn numbers_show_their_text() {
        assert_eq!(number(&BigInt::from(100)), "100");
        assert_eq!(number(&BigInt::from(0x746f_6f20_6d75_6368_u64)), "'too much'");
        assert_eq!(number(&(BigInt::from(1) << 128)), "0x100000000000000000000000000000000");
        assert_eq!(number(&BigInt::from(-5)), "-5");
    }
}
