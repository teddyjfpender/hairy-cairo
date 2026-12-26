//! Storage variables of the type `u256`, which take two slots.
//!
//! A `u128` takes one slot. Whether every value fits is for the developer to know, so there is no
//! edit, only the gas of the second slot in the measured calls.

use std::collections::{BTreeMap, BTreeSet};

use super::cost::{Costs, PerCall, Range, Rule, Share};
use super::effects::Library;
use super::suggest::Skipped;
use super::tree::{Node, Tree, View};
use super::types::Types;
use crate::gas::project::Project;
use crate::gas::report::number;

/// The variable that an expression reads or writes as a whole, if its type is `u256`.
fn target(
    library: &Library,
    types: &Types,
    tree: &Tree,
    function: usize,
    node: Node,
) -> Option<String> {
    let View::Method { object, call } = tree.view(node) else { return None };
    // The entry of a map is a part of the path, or an argument of its own.
    match (tree.callee(call).as_slice(), tree.args(call).len()) {
        (["read"], 0 | 1) | (["write"], 1 | 2) => {}
        _ => return None,
    }
    let cell = library.functions[function].scope.cell(tree, object)?;
    let ty = types.stored(&cell.names)?;
    (ty.rsplit("::").next() == Some("u256")).then(|| cell.names.join("."))
}

/// For each file, its variables and what the second slots cost the call that pays most for them.
pub(super) fn values(
    costs: &Costs,
    project: &Project,
    library: &Library,
    types: &Types,
    trees: &[Tree],
    wanted: impl Fn(usize, Node) -> bool,
) -> Vec<(Skipped, i64)> {
    let mut found = BTreeMap::<usize, BTreeMap<String, Vec<(usize, Range)>>>::new();
    for (at, function) in library.functions.iter().enumerate() {
        let tree = &trees[function.file];
        if !wanted(function.file, function.node) {
            continue;
        }
        for node in tree.inside(function.body) {
            let Some(name) = target(library, types, tree, at, node) else { continue };
            let place = (tree.line_of(node), tree.range(node));
            found.entry(function.file).or_default().entry(name).or_default().push(place);
        }
    }
    let row = |(file, variables): (usize, BTreeMap<String, Vec<(usize, Range)>>)| {
        let saving = |places: &Vec<(usize, Range)>| {
            let places = places
                .iter()
                .map(|&(_, place)| Share { place, less: 1, later: Vec::new() })
                .collect();
            costs.saving(project, file, trees, &Rule::Part { places, all: 2 })
        };
        let gas: BTreeMap<&String, PerCall> =
            variables.iter().map(|(name, places)| (name, saving(places))).collect();
        let calls: BTreeSet<usize> = gas.values().flat_map(PerCall::keys).copied().collect();
        let of = |call: usize| gas.values().filter_map(|gas| gas.get(&call)).sum::<i64>();
        let good = calls.into_iter().filter(|call| !costs.failed.contains(call));
        // The last of equal ones is the first call.
        let call = good.rev().max_by_key(|&call| of(call))?;
        let mut parts: Vec<(i64, &String)> = gas
            .iter()
            .filter_map(|(&name, gas)| Some((*gas.get(&call)?, name)))
            .filter(|&(gas, _)| gas > 0)
            .collect();
        parts.sort_by_key(|&(gas, _)| std::cmp::Reverse(gas));
        let first = variables[parts.first()?.1].iter().min()?;
        let names: Vec<String> = parts.iter().map(|(_, name)| format!("`{name}`")).collect();
        let each: Vec<String> =
            parts.iter().map(|(gas, name)| format!("{} for `{name}`", number(*gas))).collect();
        let skipped = Skipped {
            file,
            line: first.0,
            ranges: vec![first.1],
            what: names.join(", "),
            reason: format!(
                "a `u256` takes two storage slots and a `u128` one. The second slots cost one call \
                 an estimated {}. If no value can reach 2^128, store a `u128`. A larger one then panics \
                 or needs a check, and the storage layout changes, so it is only for a new contract",
                each.join(", ")
            ),
        };
        Some((skipped, of(call)))
    };
    found.into_iter().filter_map(row).collect()
}
