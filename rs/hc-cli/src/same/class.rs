//! What `hc same` knows about one contract class: its entry points, their names, and the source
//! line of a statement.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::callbacks::{delegating, outgoing};
use super::conditions::{self, Condition};
use super::low_gas;
use crate::calls::Calls;
use crate::lines::short;
use crate::names::{false_name, from_debug, interface, normal, plain};
use crate::problem::{Code, Problem};
use crate::{identity, process};

/// Annotation that Scarb writes with the setting in `crate::places`.
const PLACES: &str = "/sierra_program_debug_info/annotations/github.com~1software-mansion~1cairo-coverage/statements_code_locations";
const KINDS: [(&str, &str); 3] =
    [("CONSTRUCTOR", "constructor"), ("EXTERNAL", "external"), ("L1_HANDLER", "l1_handler")];
/// Decoding a class takes seconds. A longer run is a fault.
const PATIENCE: Duration = Duration::from_secs(600);

/// Kind and selector, by which entry points of two classes belong together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Key {
    pub(super) kind: &'static str,
    pub(super) selector: String,
}

#[derive(Debug)]
pub(super) struct Class {
    pub(super) path: PathBuf,
    /// The decoded Sierra program.
    pub(super) sierra: PathBuf,
    /// Function by entry point.
    pub(super) entries: BTreeMap<Key, usize>,
    pub(super) abi: Value,
    pub(super) has_places: bool,
    /// Source files that the class names.
    pub(super) sources: BTreeSet<PathBuf>,
    /// The class hash and the digest of the file.
    pub(super) identity: Value,
    names: BTreeMap<String, String>,
    /// Functions that can run code of another contract.
    outgoing: BTreeSet<usize>,
    /// Functions that can go on after a failed withdrawal of gas.
    lenient: BTreeSet<usize>,
    /// Functions that can make a library call.
    delegating: BTreeSet<usize>,
    /// First statement and name of each function, in the order of the statements.
    functions: Vec<(usize, String)>,
    /// Name by position.
    by_position: Vec<String>,
    places: BTreeMap<usize, Place>,
    /// The directory in which the paths of these places start, if they are below it.
    here: Option<PathBuf>,
    /// Statements that compare values or match on one.
    choices: BTreeSet<usize>,
}

impl Class {
    /// Reads a class file, and decodes its program into the new directory `scratch`.
    pub(super) fn read(path: &Path, scratch: &Path) -> Result<Self> {
        let (bytes, class) = crate::class::load(path)?;
        let abi = crate::class::abi(&class);
        // The other program must read the same bytes, even if a build changes the file now.
        let copy = scratch.with_extension("class.json");
        std::fs::write(&copy, &bytes)?;
        let run = process::bounded(
            Command::new(crate::oracle()).arg("class-inputs").arg(&copy).arg("-o").arg(scratch),
            PATIENCE,
        )
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
        if !run.status.success() {
            bail!("{}: {}", path.display(), String::from_utf8_lossy(&run.stderr).trim());
        }
        accepted(path, &copy, &scratch.with_extension("casm"))?;
        let identity = identity::class(path, &bytes)?;
        let sierra = scratch.join("input.sierra.json");
        let program = hc_sierra::parse_json(&std::fs::read(&sierra)?)
            .map_err(|e| anyhow::anyhow!("{}: {e}", path.display()))?;

        let labels: BTreeMap<u64, &str> = class
            .pointer("/sierra_program_debug_info/user_func_names")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|row| Some((row[0].as_u64()?, row[1].as_str()?)))
            .collect();
        let by_position: Vec<String> = program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| labels.get(&f.id.0).map_or_else(|| nameless(i), |n| plain(n)))
            .collect();
        let mut functions: Vec<_> =
            program.functions.iter().map(|f| f.entry).zip(by_position.iter().cloned()).collect();
        functions.sort();

        let mut entries = BTreeMap::new();
        for (tag, kind) in KINDS {
            for point in class["entry_points_by_type"][tag].as_array().into_iter().flatten() {
                let (Some(text), Some(index)) =
                    (point["selector"].as_str(), point["function_idx"].as_u64())
                else {
                    bail!("{} has an entry point of an unknown form", path.display());
                };
                let index = usize::try_from(index)?;
                if index >= by_position.len() {
                    bail!("{} has an entry point without a function", path.display());
                }
                entries.insert(Key { kind, selector: normal(text) }, index);
            }
        }
        let names = interface(&abi);
        let calls = Calls::of(&program);
        let lists = || class.pointer(PLACES).and_then(Value::as_object).into_iter().flatten();
        let here = std::env::current_dir().and_then(|dir| dir.canonicalize()).ok();
        let line = |list| innermost(list, here.as_deref());
        let places: BTreeMap<usize, Place> =
            lists().filter_map(|(at, list)| Some((at.parse().ok()?, line(list)?))).collect();
        let entries_of = lists().flat_map(|(_, list)| list.as_array().into_iter().flatten());
        let sources = entries_of.filter_map(|entry| written(entry[0].as_str()?)).collect();
        Ok(Self {
            path: path.to_owned(),
            sierra,
            entries,
            abi,
            has_places: !places.is_empty(),
            sources,
            identity,
            names,
            outgoing: outgoing(&calls),
            delegating: delegating(&calls),
            lenient: low_gas::lenient(&calls),
            functions,
            by_position,
            places,
            here,
            choices: conditions::choices(&program),
        })
    }

    /// What the debug information calls the functions.
    pub(super) fn functions(&self) -> impl Iterator<Item = &str> {
        self.by_position.iter().map(String::as_str)
    }

    /// Whether an entry point can run code of another contract.
    pub(super) fn calls_out(&self, key: &Key) -> bool {
        self.entries.get(key).is_some_and(|function| self.outgoing.contains(function))
    }

    /// Whether an entry point can do something else in place of a panic when little gas is left.
    pub(super) fn is_lenient(&self, key: &Key) -> bool {
        self.entries.get(key).is_some_and(|function| self.lenient.contains(function))
    }

    /// Whether an entry point can make a library call. Null if the class does not have it.
    pub(super) fn delegates(&self, key: &Key) -> Option<bool> {
        self.entries.get(key).map(|function| self.delegating.contains(function))
    }

    /// The name whose hash is the selector, from the ABI or the debug information.
    pub(super) fn name(&self, key: &Key) -> Option<String> {
        self.names
            .get(&key.selector)
            .cloned()
            .or_else(|| from_debug(self.label(key)?, &key.selector))
    }

    /// What the debug information calls the function of an entry point.
    fn label(&self, key: &Key) -> Option<&str> {
        let index = *self.entries.get(key)?;
        self.by_position.get(index).map(String::as_str).filter(|name| **name != nameless(index))
    }

    /// The name that the debug information claims for an entry point, if its hash is not the selector.
    pub(super) fn false_name(&self, key: &Key) -> Option<String> {
        false_name(self.label(key)?, &key.selector)
    }

    /// Names in the ABI that no entry point has. A caller that uses them fails.
    pub(super) fn absent(&self) -> Vec<&str> {
        let there = |selector: &String| self.entries.keys().any(|key| key.selector == *selector);
        self.names
            .iter()
            .filter(|(selector, _)| !there(selector))
            .map(|(_, name)| &**name)
            .collect()
    }

    /// Selectors of entry points that the ABI leaves out.
    pub(super) fn unlisted(&self) -> Vec<&str> {
        let keys = self.entries.keys().filter(|key| !self.names.contains_key(&key.selector));
        keys.map(|key| key.selector.as_str()).collect()
    }

    /// The lines of the user that have some of these statements and none of `without`.
    pub(super) fn lines(&self, statements: &[usize], without: &[usize]) -> Vec<Value> {
        let lines = |statements: &[usize]| -> BTreeSet<(&str, u64)> {
            let places = statements.iter().filter_map(|n| self.places.get(n));
            places.filter(|p| !p.generated).map(|p| (p.file.as_str(), p.line)).collect()
        };
        let (some, without) = (lines(statements), lines(without));
        some.difference(&without)
            .map(|(file, line)| json!({ "file": file, "line": line }))
            .collect()
    }

    /// A source file as it was when the class was built. `None` if it is not here or was changed after that.
    fn source(&self, path: &Path) -> Option<String> {
        let time = |path: &Path| path.metadata().and_then(|meta| meta.modified()).ok();
        (time(path)? <= time(&self.path)?).then(|| std::fs::read_to_string(path).ok())?
    }

    /// The conditions in the source among these statements with a branch, each with its text. `None` if a
    /// source is not known, because then a text could be a wrong one.
    pub(super) fn conditions(&self, branches: &[usize]) -> Option<BTreeSet<Condition>> {
        let mut texts: BTreeMap<&str, String> = BTreeMap::new();
        let mut found = BTreeSet::new();
        let places = branches.iter().filter(|at| self.choices.contains(at));
        for place in places.filter_map(|at| self.places.get(at)).filter(|place| !place.generated) {
            let file = place.file.as_str();
            if !texts.contains_key(file) {
                let named =
                    |path: &&PathBuf| short(&path.to_string_lossy(), self.here.as_deref()) == file;
                texts.insert(file, self.source(self.sources.iter().find(named)?)?);
            }
            let at = usize::try_from(place.line).ok()?.checked_sub(1)?;
            let text = texts.get(file)?.lines().nth(at)?.trim().to_owned();
            if conditions::written(&text) {
                found.insert(Condition { file: file.to_owned(), line: place.line, text });
            }
        }
        Some(found)
    }

    /// Whether a source file of this class has a line with this text. `None` if one is not known.
    pub(super) fn has_line(&self, text: &str) -> Option<bool> {
        if self.sources.is_empty() {
            return None;
        }
        self.sources.iter().try_fold(false, |found, path| {
            Some(self.source(path)?.lines().any(|line| line.trim() == text) || found)
        })
    }

    /// The end of a path for the report: its function, and the closest line of the user. `path` has the
    /// last statement first. Code of the library or of a macro has no line that a reader could look at,
    /// so the line is that of the last statement before it that has one.
    pub(super) fn place(&self, path: &[usize]) -> Option<Value> {
        let statement = *path.first()?;
        let at = self.functions.partition_point(|(entry, _)| *entry <= statement);
        let function = at.checked_sub(1).map(|i| &self.functions[i]);
        let first = function.map_or(0, |(entry, _)| *entry);
        let own = |n: &usize| self.places.get(n).filter(|place| !place.generated).map(|p| (*n, p));
        let near = || self.places.range(first..=statement).next_back().map(|(n, p)| (*n, p));
        let place = path.iter().find_map(own).or_else(near);
        Some(json!({
            "statement": statement,
            "function": function.map(|(_, name)| name),
            "file": place.map(|(_, place)| &place.file),
            "line": place.map(|(_, place)| place.line),
            "line_statement": place.map(|(n, _)| n),
        }))
    }
}

/// The official compiler accepts the class. A proof is about the program as it was read. Without this
/// check a program with a type error, which nobody can deploy, could be called the same.
fn accepted(path: &Path, class: &Path, casm: &Path) -> Result<()> {
    let mut command = Command::new(crate::oracle());
    command.arg("class-casm").arg(class).arg("-o").arg(casm);
    let run =
        process::bounded(&mut command, PATIENCE).context("cannot run hc-oracle (set HC_ORACLE)")?;
    if run.status.success() {
        return Ok(std::fs::remove_file(casm)?);
    }
    let error = String::from_utf8_lossy(&run.stderr);
    let error = error.trim().trim_start_matches("Error: ").trim_end_matches('.');
    let reason = format!("the official compiler refuses {}: {error}", path.display());
    let next = "build the class again. A class that does not compile cannot be deployed, so nothing was compared";
    Err(Problem::new(Code::Refused, reason, next).into())
}

/// The name of a function that the class does not name.
fn nameless(position: usize) -> String {
    format!("function {position}")
}

/// A line of the source.
#[derive(Debug, PartialEq, Eq)]
struct Place {
    file: String,
    line: u64,
    /// Code that a macro or an attribute made. Its line is that of the attribute.
    generated: bool,
}

/// The file of a place. Code from a macro has the path of its file, and the macro in brackets. The core
/// library is left out.
fn written(path: &str) -> Option<PathBuf> {
    let path = path.split('[').next()?;
    let library = ["/registry/std/", "/corelib/src/"].iter().any(|part| path.contains(part));
    (!library).then(|| PathBuf::from(path))
}

/// The innermost place outside the core library, if possible in code that somebody wrote. The compiler
/// lists the places from the inside out.
fn innermost(list: &Value, here: Option<&Path>) -> Option<Place> {
    let mut places = list.as_array()?.iter().filter_map(|entry| {
        let file = short(written(entry[0].as_str()?)?.to_str()?, here);
        let line = entry.pointer("/1/start/line")?.as_u64()? + 1;
        Some(Place { file, line, generated: entry[2] == true })
    });
    let first = places.next()?;
    if first.generated {
        places.find(|place| !place.generated).or(Some(first))
    } else {
        Some(first)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn places_skip_the_core_library() {
        let list = json!([
            ["/c/registry/std/v2.22.0/core/src/array.cairo", { "start": { "line": 9 } }],
            ["/c/registry/src/index/token-1.0.0/src/lib.cairo[storage]", { "start": { "line": 4 } }],
            ["/w/src/lib.cairo", { "start": { "line": 1 } }]
        ]);
        let line = |file: &str, line, generated| Some(Place { file: file.into(), line, generated });
        assert_eq!(innermost(&list, None), line("token-1.0.0/src/lib.cairo", 5, false));
        // The code of an attribute has a place of its own only if nobody wrote the code around it.
        let wrapper = json!(["/w/src/lib.cairo", { "start": { "line": 1 } }, true]);
        let written = json!(["/w/src/lib.cairo", { "start": { "line": 6 } }, false]);
        assert_eq!(innermost(&json!([wrapper]), None), line("w/src/lib.cairo", 2, true));
        assert_eq!(innermost(&json!([wrapper, written]), None), line("w/src/lib.cairo", 7, false));
    }
}
