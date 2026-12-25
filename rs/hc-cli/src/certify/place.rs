//! Find the place in the user's source for a Sierra statement. Places help to read a refusal.
//! They come from the front end, and no proof covers them.

use std::collections::{BTreeSet, VecDeque};
use std::path::PathBuf;

use hc_sierra::json::GenericArg;
use hc_sierra::{SierraProgram, Statement};
use serde_json::{Value, json};

/// One source file of the user, with the module that it holds.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct File {
    pub(super) name: String,
    pub(super) module: String,
    pub(super) text: String,
    /// Where the module system looks for the file, below the directory of the first file.
    pub(super) mounts: Vec<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct Place {
    pub(super) file: Option<String>,
    pub(super) line: usize,
    pub(super) column: usize,
    pub(super) function: Option<String>,
    /// The library function that holds the statement, when the place is a call to it.
    pub(super) inside: Option<String>,
}

impl Place {
    pub(super) fn json(&self) -> Value {
        let known = self.file.is_some();
        json!({"file": self.file, "line": known.then_some(self.line),
               "column": known.then_some(self.column), "function": self.function,
               "inside": self.inside})
    }
}

/// One-based line and column, counted in characters.
pub(super) fn position(text: &str, offset: usize) -> Option<(usize, usize)> {
    let before = text.get(..offset)?;
    let line = before.matches('\n').count() + 1;
    let start = before.rfind('\n').map_or(0, |n| n + 1);
    Some((line, before[start..].chars().count() + 1))
}

pub(super) struct Map {
    pub(super) files: Vec<File>,
    /// The lowered blocks and the certificate that links them to Sierra statements.
    pub(super) lowered: Option<(Value, Value)>,
}

fn operation(program: &SierraProgram, n: usize) -> Option<&str> {
    match program.statements.get(n)? {
        Statement::Invoke(call) => program.libfunc(call.libfunc).map(|op| op.generic.as_str()),
        Statement::Return(_) => Some("return"),
    }
}

fn library(name: &str) -> bool {
    name.starts_with("core::")
}

fn index(value: &Value) -> Option<usize> {
    usize::try_from(value.as_u64()?).ok()
}

impl Map {
    fn file(&self, function: &str) -> Option<&File> {
        if let [only] = self.files.as_slice() {
            return Some(only);
        }
        let holds =
            |module: &str| function.strip_prefix(module).is_some_and(|rest| rest.starts_with("::"));
        self.files.iter().filter(|f| holds(&f.module)).max_by_key(|f| f.module.len())
    }

    /// The lowered function that holds a statement, and the bytes of the statement in its file.
    fn origin(&self, program: &SierraProgram, n: usize) -> Option<(&str, Option<usize>)> {
        let (lowered, cert) = self.lowered.as_ref()?;
        for (function, ranges) in
            lowered["functions"].as_array()?.iter().zip(cert["functions"].as_array()?)
        {
            for range in ranges["blocks"].as_array()? {
                let (start, stop) = (index(&range["start"])?, index(&range["stop"])?);
                if !(start..stop).contains(&n) {
                    continue;
                }
                let name = function["name"].as_str()?;
                let block =
                    function["blocks"].as_array()?.iter().find(|b| b["id"] == range["id"])?;
                return Some((name, offset(program, block, start..stop, n)));
            }
        }
        None
    }

    /// The place of a statement whose code the user wrote.
    pub(super) fn direct(&self, program: &SierraProgram, n: usize) -> Option<Place> {
        let (function, offset) = self.origin(program, n)?;
        if library(function) {
            return None;
        }
        let file = self.file(function);
        let at = file.and_then(|file| {
            position(&file.text, offset.or_else(|| declaration(&file.text, function))?)
        });
        let mut place = Place { function: Some(function.to_owned()), ..Place::default() };
        if let (Some((line, column)), Some(file)) = (at, file) {
            place = Place { file: Some(file.name.clone()), line, column, ..place };
        }
        Some(place)
    }

    /// The place of a statement. For library code this is the nearest call in the user's code.
    pub(super) fn statement(&self, program: &SierraProgram, n: usize) -> Option<Place> {
        if let Some(place) = self.direct(program, n) {
            return Some(place);
        }
        let holder = |n: usize| {
            program.functions.iter().filter(|f| f.entry <= n).max_by_key(|f| f.entry).map(|f| f.id)
        };
        let first = holder(n)?;
        let inside = self.origin(program, n).map(|(name, _)| name.to_owned());
        let (mut seen, mut queue) = (BTreeSet::from([first]), VecDeque::from([first]));
        while let Some(callee) = queue.pop_front() {
            for (site, statement) in program.statements.iter().enumerate() {
                let Statement::Invoke(call) = statement else { continue };
                let calls = program.libfunc(call.libfunc).is_some_and(|op| {
                    op.args.iter().any(|a| matches!(a, GenericArg::UserFunc(id) if *id == callee))
                });
                if !calls {
                    continue;
                }
                if let Some(place) = self.direct(program, site) {
                    return Some(Place { inside, ..place });
                }
                if let Some(caller) = holder(site).filter(|id| seen.insert(*id)) {
                    queue.push_back(caller);
                }
            }
        }
        inside.map(|name| Place { inside: Some(name), ..Place::default() })
    }
}

/// Align a lowered block with its statements. Sierra can start a block with an extra
/// `branch_align`. A place is given only if every operation of the block has the same name.
fn offset(
    program: &SierraProgram,
    block: &Value,
    range: std::ops::Range<usize>,
    n: usize,
) -> Option<usize> {
    let rows = block["statements"].as_array()?;
    let same = |skip: usize| {
        rows.iter().enumerate().all(|(k, row)| {
            let site = range.start + skip + k;
            site < range.end && operation(program, site) == row["op"]["name"].as_str()
        })
    };
    let skip = if same(0) {
        0
    } else if operation(program, range.start) == Some("branch_align") && same(1) {
        1
    } else {
        return None;
    };
    let k = n.checked_sub(range.start + skip)?;
    let span = rows.get(k).map_or(&block["end"]["span"], |row| &row["span"]);
    let (start, stop) = (index(&span[0])?, index(&span[1])?);
    (start < stop).then_some(start)
}

/// The numbers after the word `statement` in a refusal.
pub(super) fn numbers(reason: &str) -> impl Iterator<Item = usize> {
    reason
        .split("statement ")
        .skip(1)
        .filter_map(|rest| rest.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok())
}

/// Where a file declares a function, if the name occurs in one declaration only.
pub(super) fn declaration(text: &str, function: &str) -> Option<usize> {
    let short = function.split("::<").next()?.rsplit("::").next()?;
    let mut sites = text.match_indices("fn ").filter(|(n, _)| {
        text[n + 3..].strip_prefix(short).is_some_and(|rest| rest.starts_with(['(', '<', ' ']))
    });
    let (offset, _) = sites.next()?;
    sites.next().is_none().then_some(offset)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_count_characters() {
        assert_eq!(position("ab\ncd", 0), Some((1, 1)));
        assert_eq!(position("ab\ncd", 4), Some((2, 2)));
        assert_eq!(position("\u{e9}\u{e9}x", 4), Some((1, 3)));
        assert_eq!(position("\u{e9}", 1), None);
        assert_eq!(position("ab", 9), None);
    }

    #[test]
    fn the_longest_module_wins() {
        let file = |name: &str, module: &str| File {
            name: name.into(),
            module: module.into(),
            text: String::new(),
            mounts: Vec::new(),
        };
        let map = Map {
            files: vec![file("lib.cairo", "a"), file("b.cairo", "a::b"), file("bc.cairo", "a::bc")],
            lowered: None,
        };
        let name = |f: &str| map.file(f).map(|x| x.name.as_str());
        assert_eq!(name("a::b::f"), Some("b.cairo"));
        assert_eq!(name("a::bc::f"), Some("bc.cairo"));
        assert_eq!(name("a::f"), Some("lib.cairo"));
        assert_eq!(name("other::f"), None);
    }

    #[test]
    fn statement_numbers() {
        let all = |text| numbers(text).collect::<Vec<_>>();
        assert_eq!(all("A: statement 12: no rule / B: statement 0: no"), [12, 0]);
        assert_eq!(all("OBL-SRC-SCOPE: no statement"), [0; 0]);
        assert_eq!(all("a statement x"), [0; 0]);
    }

    #[test]
    fn declarations_are_unique() {
        assert_eq!(declaration("fn ab() {}\nfn a() {}", "m::a"), Some(11));
        assert_eq!(declaration("fn a<T>() {}", "m::a::<felt252>"), Some(0));
        assert_eq!(declaration("fn a() {} mod x { fn a() {} }", "m::a"), None);
    }
}
