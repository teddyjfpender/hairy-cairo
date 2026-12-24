//! Values that several functions read in one measured call.
//!
//! The rules of `flow` look at one function at a time. Here the traces say that two functions of
//! one call read the same storage variable, or both ask for the execution info. Whether the value
//! can change in between is not known, so there is no edit.

use std::collections::{BTreeMap, BTreeSet};

use super::cost::{Costs, PerCall, Range, Rule};
use super::effects::{GETTERS, Library, Scope};
use super::suggest::Skipped;
use super::tree::{Node, Tree, View};
use crate::gas::project::Project;

/// A read in the source, with its gas in each call.
struct Site {
    function: usize,
    name: String,
    line: usize,
    /// The keys of the maps on the path, as the function spells them.
    keys: Vec<String>,
    range: Range,
    gas: PerCall,
}

/// The start of each storage path in the report.
const STATE: &str = "self";

/// A storage path with `[..]` for each key, and the keys. A variable that holds a path stands for it.
fn place(tree: &Tree, scope: &Scope, node: Node) -> Option<(String, Vec<String>)> {
    match tree.view(node) {
        View::Name if scope.is_state(tree.text(node)) => Some((STATE.to_owned(), Vec::new())),
        View::Name => place(tree, scope, scope.path(tree.text(node))?),
        View::Field { object, name } => {
            let (path, keys) = place(tree, scope, object)?;
            Some((format!("{path}.{}", tree.text(name)), keys))
        }
        View::Method { object, call } => {
            let found = place(tree, scope, object)?;
            match (tree.callee(call).as_slice(), tree.args(call).as_slice()) {
                (["entry" | "at"], &[(false, key)]) => Some(entry(tree, found, key)),
                (["as_path" | "as_ptr" | "deref"], []) => Some(found),
                _ => None,
            }
        }
        _ if tree.is(node, "ExprParenthesized") => place(tree, scope, tree.children(node)[1]),
        _ => None,
    }
}

fn entry(tree: &Tree, (path, mut keys): (String, Vec<String>), key: Node) -> (String, Vec<String>) {
    keys.push(tree.tokens(key));
    (format!("{path}[..]"), keys)
}

/// What an expression reads. The entries of a map have one name, because two functions can have
/// different names for one key.
fn target(
    tree: &Tree,
    library: &Library,
    function: usize,
    node: Node,
) -> Option<(String, Vec<String>)> {
    match tree.view(node) {
        View::Method { object, call } if tree.callee(call) == ["read"] => {
            let found = place(tree, &library.functions[function].scope, object)?;
            let found = match tree.args(call).as_slice() {
                [] => found,
                &[(false, key)] => entry(tree, found, key),
                _ => return None,
            };
            (found.0 != STATE).then_some(found)
        }
        View::Call { call } => {
            let name = *tree.callee(call).last()?;
            (GETTERS.contains(&name) && tree.args(call).is_empty())
                .then(|| ("the execution info".to_owned(), Vec::new()))
        }
        _ => None,
    }
}

/// The best saving of one call if each value were read once and given to the other functions.
pub(super) fn repeated(
    costs: &Costs,
    project: &Project,
    library: &Library,
    trees: &[Tree],
    editable: &[bool],
) -> Vec<(Skipped, i64)> {
    // Variables of two files can have one name. The execution info is the same everywhere.
    let mut sites = BTreeMap::<(Option<usize>, String), Vec<_>>::new();
    for (at, function) in library.functions.iter().enumerate() {
        let tree = &trees[function.file];
        if !editable[function.file] {
            continue;
        }
        for node in tree.inside(function.body) {
            let Some((what, keys)) = target(tree, library, at, node) else { continue };
            let range = tree.range(node);
            let gas = costs.saving(project, function.file, trees, &Rule::All(vec![range]));
            if gas.values().any(|&gas| gas > 0) {
                let (name, line) = (function.name.clone(), tree.line_of(node));
                let file = what.starts_with(STATE).then_some(function.file);
                let site = Site { function: at, name, line, keys, range, gas };
                sites.entry((file, what)).or_default().push((function.file, site));
            }
        }
    }
    sites.into_iter().filter_map(|((_, what), sites)| best(costs, what, &sites)).collect()
}

fn best(costs: &Costs, what: String, sites: &[(usize, Site)]) -> Option<(Skipped, i64)> {
    let calls: BTreeSet<usize> = sites
        .iter()
        .flat_map(|(_, site)| site.gas.keys())
        .copied()
        .filter(|call| !costs.failed.contains(call))
        .collect();
    let in_call = |call: usize| {
        // The dearest read of each function. `flow` finds the others.
        let mut most: BTreeMap<usize, (i64, &(usize, Site))> = BTreeMap::new();
        for site in sites {
            let gas = site.1.gas.get(&call).copied().unwrap_or(0);
            let entry = most.entry(site.1.function).or_insert((0, site));
            if gas > entry.0 {
                *entry = (gas, site);
            }
        }
        most.retain(|_, (gas, _)| *gas > 0);
        let gas = most.values().map(|(gas, _)| gas);
        let saving = gas.clone().sum::<i64>() - gas.max().copied().unwrap_or(0);
        (saving, most.into_values().map(|(_, site)| site).collect::<Vec<_>>())
    };
    let (gas, sites) = calls.into_iter().map(in_call).max_by_key(|&(saving, _)| saving)?;
    let &&(file, ref first) = sites.first()?;
    let places: Vec<String> = sites
        .iter()
        .map(|(_, site)| match site.keys.as_slice() {
            [] => format!("`{}` (line {})", site.name, site.line),
            keys => format!("`{}` (line {}, key `{}`)", site.name, site.line, keys.join("` and `")),
        })
        .collect();
    let reason = format!(
        "one call reads this in {}. {}, read it once and pass it on",
        places.join(", "),
        if !first.keys.is_empty() {
            "If the key is the same and the value cannot change in between"
        } else if what.starts_with(STATE) {
            "If it cannot change in between"
        } else {
            "It is the same in the whole call, so if the functions can take it"
        }
    );
    let skipped = Skipped { file, line: first.line, ranges: vec![first.range], what, reason };
    (sites.len() > 1).then_some((skipped, gas))
}
