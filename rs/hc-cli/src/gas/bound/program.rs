//! One contract class as `hc bound` reads it: the Sierra program, the solved gas amounts, the
//! prices of one Starknet version, and which functions are recursive.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_sierra::{FunctionId, LibfuncId, LongId, SierraProgram, Statement, next_statement};
use serde_json::Value;

use super::super::class::{Class, Role, Unsupported, library_place};
use super::super::prices::{Prices, Syscall, syscall_name};
use super::super::source::{NOWHERE, Sources};
use crate::names::from_debug;
use crate::{class, identity, process, scratch::Scratch};

/// The files that `hc-check` reads.
pub(super) const SIERRA: &str = "class/input.sierra.json";
pub(super) const COSTS: &str = "costs.json";

/// Whether the price of a system call depends on its arguments or on another contract. `count` has to
/// count something for these, and for no others.
pub(super) fn varies(name: &str, price: Syscall) -> bool {
    let known = ["EmitEvent", "Keccak", "CallContract", "LibraryCall", "Deploy", "MetaTxV0"];
    price.per_felt != 0 || known.contains(&name)
}

pub(super) struct Function {
    pub(super) entry: usize,
    pub(super) name: Option<String>,
    /// A name that stays when lines move or the body changes. See [`steady`].
    pub(super) steady: Option<String>,
    /// Its place in the core library, if it has neither a name nor another place.
    library: Option<String>,
    /// The function can call itself, maybe through others. A loop is such a function.
    pub(super) recursive: bool,
    /// Functions that call each other have the same group.
    pub(super) group: usize,
    /// Reachable statements. A statement comes after all that lead to it.
    pub(super) order: Vec<usize>,
}

pub(super) struct Entry {
    pub(super) kind: String,
    pub(super) selector: String,
    pub(super) name: Option<String>,
    pub(super) statement: usize,
}

pub(super) struct Program {
    pub(super) work: Scratch,
    pub(super) digest: String,
    pub(super) class: Class,
    pub(super) sierra: SierraProgram,
    pub(super) sources: RefCell<Sources>,
    pub(super) prices: Prices,
    pub(super) functions: Vec<Function>,
    /// Index into `functions` by the first statement.
    pub(super) by_entry: HashMap<usize, usize>,
    pub(super) entries: Vec<Entry>,
    libfuncs: HashMap<LibfuncId, usize>,
}

fn tool(command: &mut Command) -> Result<()> {
    let output = process::output(command).context("cannot run hc-oracle (set HC_ORACLE)")?;
    if !output.status.success() {
        let text = String::from_utf8_lossy(&output.stderr);
        let reason = text.trim().trim_start_matches("Error: ").to_owned();
        return Err(Unsupported(format!("the class cannot be read: {reason}")).into());
    }
    Ok(())
}

impl Program {
    pub(super) fn read(path: &Path, prices: Prices) -> Result<Self> {
        let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let json = class::parse(path, &bytes)?;
        // The checks must read the same bytes, even if a build changes the file now.
        let work = Scratch::new(&std::env::temp_dir())?;
        let copy = work.path("input.contract_class.json");
        fs::write(&copy, &bytes)?;
        let root = path.canonicalize()?;
        let package = root.ancestors().skip(1).find(|dir| dir.join("Scarb.toml").is_file());
        let mut sources =
            Sources::new(package.or(root.parent()).context("missing directory")?.to_path_buf());
        let (mut class, rows) = Class::load(&copy, &json, &mut sources)?;
        class.hash = identity::hash(&copy, &bytes)?;
        sources.find_attributes();
        // A withdrawal multiplies the solved counts by the prices of the network.
        for (token, price) in class.tokens.iter().zip(&mut class.prices) {
            if let Some(&network) = prices.builtins.get(token) {
                *price = network;
            }
        }
        let oracle = crate::oracle();
        tool(
            Command::new(&oracle).arg("class-inputs").arg(&copy).arg("-o").arg(work.path("class")),
        )?;
        let mut costs = Command::new(&oracle);
        costs.arg("gas-costs").arg(work.path(SIERRA)).arg("--entry-costs");
        tool(costs.arg(work.path("class/input.entries.json")).arg("-o").arg(work.path(COSTS)))?;
        let sierra = hc_sierra::parse_json(&fs::read(work.path(SIERRA))?)
            .context("invalid Sierra from hc-oracle")?;
        ensure!(
            sierra.statements.len() == class.statements.len(),
            "hc-oracle gave two different programs for this class"
        );
        let names = names(&json);
        let digest = hc_core::sha256_hex(&bytes);
        let by_id: HashMap<FunctionId, usize> =
            sierra.functions.iter().enumerate().map(|(i, f)| (f.id, i)).collect();
        let mut functions = Vec::new();
        for f in &sierra.functions {
            let name = names.get(&f.id.0).cloned();
            let order = order(&sierra, f.entry)?;
            // The first line of the function is that of the statements that belong to its whole body.
            let places = order.iter().filter(|_| name.is_none());
            let first = places.filter_map(|&at| library_place(&json, at)).min_by_key(|at| at.1);
            functions.push(Function {
                entry: f.entry,
                name,
                steady: None,
                library: first.map(|(file, line)| format!("{file}:{line}")),
                recursive: false,
                group: 0,
                order,
            });
        }
        let by_entry: HashMap<usize, usize> =
            functions.iter().enumerate().map(|(i, f)| (f.entry, i)).collect();
        ensure!(by_id.len() == by_entry.len(), "two functions start at the same statement");
        let libfuncs = sierra.libfuncs.iter().enumerate().map(|(i, d)| (d.id, i)).collect();
        let entries = rows
            .into_iter()
            .map(|row| Entry {
                // Nothing checks the debug information, but the selector is a hash of the name.
                name: row.name.or_else(|| {
                    let label = functions[*by_entry.get(&row.statement)?].name.as_deref()?;
                    from_debug(label, &row.selector)
                }),
                kind: row.kind.to_lowercase(),
                selector: row.selector,
                statement: row.statement,
            })
            .collect();
        let mut program = Self {
            work,
            digest,
            class,
            sierra,
            sources: RefCell::new(sources),
            prices,
            functions,
            by_entry,
            entries,
            libfuncs,
        };
        program.group();
        program.name();
        Ok(program)
    }

    pub(super) fn long(&self, id: LibfuncId) -> &LongId {
        &self.sierra.libfuncs[self.libfuncs[&id]].long
    }

    /// The function that a statement calls.
    pub(super) fn callee(&self, statement: usize) -> Option<usize> {
        match self.class.statements[statement].role {
            Role::Call(entry) => self.by_entry.get(&entry).copied(),
            _ => None,
        }
    }

    /// A function and everything that it can call.
    pub(super) fn reached(&self, function: usize) -> BTreeSet<usize> {
        let (mut open, mut seen) = (vec![function], BTreeSet::new());
        while let Some(index) = open.pop() {
            if seen.insert(index) {
                open.extend(self.functions[index].order.iter().filter_map(|&at| self.callee(at)));
            }
        }
        seen
    }

    /// Whether a call of a function can reach something that `count` has to count: a repetition, or a
    /// system call whose price depends on its arguments or on another contract.
    pub(super) fn counts(&self, function: usize) -> Result<bool> {
        let (mut open, mut seen) = (vec![function], vec![false; self.functions.len()]);
        while let Some(index) = open.pop() {
            if std::mem::replace(&mut seen[index], true) {
                continue;
            }
            let f = &self.functions[index];
            if f.recursive {
                return Ok(true);
            }
            for &at in &f.order {
                match self.syscall(at)? {
                    Some((name, price)) if varies(name, price) => return Ok(true),
                    _ => open.extend(self.callee(at)),
                }
            }
        }
        Ok(false)
    }

    /// The price of the system call at a statement.
    pub(super) fn syscall(&self, statement: usize) -> Result<Option<(&'static str, Syscall)>> {
        let operation = self.class.operation(statement);
        if !operation.ends_with("_syscall") {
            return Ok(None);
        }
        let name = syscall_name(operation)
            .ok_or_else(|| Unsupported(format!("operation {operation} is not known")))?;
        Ok(Some((name, self.prices.syscall(name)?)))
    }

    /// How a report names a statement: its source line, or the function if there is no line.
    pub(super) fn place(&self, statement: usize) -> String {
        let chain = self.class.statements[statement].chain;
        let sources = self.sources.borrow();
        if let Some(at) = sources.shown(chain) {
            let place = sources.chain(chain)[at];
            return format!("{}:{}", sources.files[place.file as usize].name, place.line);
        }
        let function = self
            .functions
            .iter()
            .filter(|f| f.entry <= statement)
            .max_by_key(|f| f.entry)
            .filter(|f| f.order.contains(&statement));
        match function {
            Some(f) => {
                let name = f.name.as_ref().or(f.library.as_ref()).cloned();
                name.unwrap_or_else(|| format!("function-{}", f.entry))
            }
            None => format!("statement-{statement}"),
        }
    }

    /// A name for a statement that does not change when lines move: its function, and how many
    /// operations of this kind come before it there. Functions without a name have none.
    pub(super) fn steady(&self, statement: usize) -> Option<String> {
        let function = self.functions.iter().filter(|f| f.entry <= statement);
        let function = function.max_by_key(|f| f.entry)?;
        let kind = |at: usize| match self.class.statements[at].role {
            Role::Call(_) => "",
            _ => self.class.operation(at),
        };
        let wanted = kind(statement);
        let number = (function.entry..=statement).filter(|&at| kind(at) == wanted).count();
        Some(format!("{}#{number}", function.steady.as_deref()?))
    }

    /// Whether the class has names of its functions.
    pub(super) fn has_names(&self) -> bool {
        self.functions.iter().any(|f| f.name.is_some())
    }

    /// The lines from which other functions call this one or a function of its group. A caller without
    /// a line of the project is followed to its own callers.
    pub(super) fn called_from(&self, function: usize) -> Vec<String> {
        let sources = self.sources.borrow();
        let (mut open, mut seen) = (vec![function], BTreeSet::from([function]));
        let mut found = BTreeSet::new();
        while let Some(index) = open.pop() {
            for (caller, f) in self.functions.iter().enumerate() {
                for &at in f.order.iter().filter(|&&at| self.callee(at) == Some(index)) {
                    let chain = self.class.statements[at].chain;
                    if f.group != self.functions[index].group
                        && let Some(shown) = sources.shown(chain)
                    {
                        let place = sources.chain(chain)[shown];
                        let file = &sources.files[place.file as usize].name;
                        found.insert((file.clone(), place.line));
                    } else if seen.insert(caller) {
                        open.push(caller);
                    }
                }
            }
        }
        found.into_iter().map(|(file, line)| format!("{file}:{line}")).collect()
    }

    /// Gives the functions their steady names.
    fn name(&mut self) {
        let mut parts: BTreeMap<(String, bool), BTreeSet<(usize, usize)>> = BTreeMap::new();
        for f in &self.functions {
            if let Some((of, range)) = f.name.as_deref().and_then(part) {
                parts.entry((of.to_owned(), f.recursive)).or_default().insert(range);
            }
        }
        for f in &mut self.functions {
            let Some(name) = &f.name else { continue };
            f.steady = Some(match part(name) {
                Some((of, range)) => {
                    let all = &parts[&(of.to_owned(), f.recursive)];
                    let number = all.iter().take_while(|other| **other != range).count() + 1;
                    let kind = if f.recursive { "loop" } else { "part" };
                    format!("{}.{kind}{number}", steady(of))
                }
                None => steady(name),
            });
        }
    }

    pub(super) fn has_places(&self) -> bool {
        self.class.statements.iter().any(|row| row.chain != NOWHERE)
    }

    /// Tarjan's algorithm. The groups are the strongly connected parts of the call graph.
    fn group(&mut self) {
        let calls: Vec<Vec<usize>> = self
            .functions
            .iter()
            .map(|f| f.order.iter().filter_map(|&i| self.callee(i)).collect())
            .collect();
        let mut search = Search { calls: &calls, ..Search::default() };
        search.index = vec![None; calls.len()];
        search.group = vec![None; calls.len()];
        for node in 0..calls.len() {
            if search.index[node].is_none() {
                search.visit(node);
            }
        }
        let mut size: BTreeMap<usize, usize> = BTreeMap::new();
        for group in search.group.iter().flatten() {
            *size.entry(*group).or_default() += 1;
        }
        for (node, group) in search.group.iter().enumerate() {
            let group = group.unwrap_or(0);
            self.functions[node].group = group;
            self.functions[node].recursive = size[&group] > 1 || calls[node].contains(&node);
        }
    }
}

#[derive(Default)]
struct Search<'a> {
    calls: &'a [Vec<usize>],
    index: Vec<Option<usize>>,
    group: Vec<Option<usize>>,
    stack: Vec<usize>,
    count: usize,
    groups: usize,
}

impl Search<'_> {
    fn visit(&mut self, node: usize) -> usize {
        let own = self.count;
        self.index[node] = Some(own);
        self.count += 1;
        self.stack.push(node);
        let mut low = own;
        for &next in &self.calls[node] {
            match (self.index[next], self.group[next]) {
                (None, _) => low = low.min(self.visit(next)),
                (Some(index), None) => low = low.min(index),
                _ => {}
            }
        }
        if low == own {
            while let Some(member) = self.stack.pop() {
                self.group[member] = Some(self.groups);
                if member == node {
                    break;
                }
            }
            self.groups += 1;
        }
        low
    }
}

/// The name of a function without what an edit elsewhere can change. The compiler writes
/// `a::f::{loop#0}` for the first loop of `f`, and more braces for a specialized copy.
fn steady(name: &str) -> String {
    let (path, inner) = name.split_once("::{").unwrap_or((name, ""));
    let mut out = path.to_owned();
    for part in inner.split("::{") {
        if let Some((kind, number)) = part.split('}').next().and_then(|part| part.split_once('#'))
            && let Ok(number) = number.parse::<usize>()
        {
            out = format!("{out}.{kind}{}", number + 1);
        }
    }
    out
}

/// Compilers before 2.19 call a loop `f[150-989]`, after its place in the text of `f`. An edit of the loop
/// changes that, so its steady name counts the loops of `f` in their order.
fn part(name: &str) -> Option<(&str, (usize, usize))> {
    let (of, range) = name.strip_suffix(']')?.rsplit_once('[')?;
    let (start, end) = range.split_once('-')?;
    Some((of, (start.parse().ok()?, end.parse().ok()?)))
}

/// Function names from the debug information, which a class can leave out. Nothing checks them.
fn names(class: &Value) -> HashMap<u64, String> {
    let rows = class["sierra_program_debug_info"]["user_func_names"].as_array();
    rows.into_iter()
        .flatten()
        .filter_map(|row| {
            let name = row[1].as_str()?;
            Some((row[0].as_u64()?, name.split("::<").next().unwrap_or(name).to_owned()))
        })
        .collect()
}

pub(super) fn targets(statement: &Statement, at: usize) -> Vec<usize> {
    match statement {
        Statement::Return(_) => Vec::new(),
        Statement::Invoke(call) => {
            call.branches.iter().map(|branch| next_statement(at, branch.target)).collect()
        }
    }
}

/// The statements of a function in an order that follows the control flow.
fn order(sierra: &SierraProgram, entry: usize) -> Result<Vec<usize>> {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        Open,
        Done,
    }
    let mut marks: HashMap<usize, Mark> = HashMap::new();
    let (mut out, mut todo) = (Vec::new(), vec![(entry, false)]);
    while let Some((at, ready)) = todo.pop() {
        if ready {
            marks.insert(at, Mark::Done);
            out.push(at);
            continue;
        }
        match marks.get(&at) {
            Some(Mark::Done) => continue,
            Some(Mark::Open) => {
                return Err(
                    Unsupported(format!("statement {at} is in a loop without a call")).into()
                );
            }
            None => {}
        }
        marks.insert(at, Mark::Open);
        todo.push((at, true));
        let Some(statement) = sierra.statements.get(at) else {
            bail!("statement {at} does not exist")
        };
        for next in targets(statement, at) {
            if marks.get(&next) != Some(&Mark::Done) {
                todo.push((next, false));
            }
        }
    }
    out.reverse();
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_steady_name_has_no_position() {
        assert_eq!(steady("a::B::f"), "a::B::f");
        assert_eq!(steady("a::f::{loop#0}"), "a::f.loop1");
        assert_eq!(steady("a::f::{loop#1}::{closure#0}"), "a::f.loop2.closure1");
        assert_eq!(part("a::f[150-989]"), Some(("a::f", (150, 989))));
        assert_eq!(part("a::f"), None);
        assert_eq!(steady("a::f::{loop#0}{NotSpecialized, { 0, 0 }, }"), "a::f.loop1");
    }
}
