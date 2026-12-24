//! Which functions changed, by the names in the debug data.
//!
//! An entry point shows only its first difference. This list shows all functions that a reviewer has
//! to read, and to which package they belong. The names come from the class, so nobody checked them.

use std::collections::{BTreeMap, HashSet};

use anyhow::Result;
use serde_json::{Value, json};

use super::class::Class;
use super::pairs::{Difference, Found, Kind, Pairs};
use super::program::{last, plain};

/// The package at the start of a path.
fn package(name: &str) -> &str {
    name.split("::").next().unwrap_or(name)
}

/// The first difference between the bodies of two functions, or a call that goes somewhere else.
fn difference(pairs: &mut Pairs<'_>, old: usize, new: usize) -> Result<Option<Difference>> {
    let body = pairs.body(old, new)?;
    if body.difference.is_some() {
        return Ok(body.difference.clone());
    }
    for (statements, (a, b)) in &body.calls {
        let (from, to) = (pairs.old.name(*a), pairs.new.name(*b));
        // Another name for the same code is no change.
        if from != to && !pairs.answer(*a, *b)?.is_same() {
            let texts = (last(&from), last(&to));
            return Ok(Some(Difference { kind: Kind::Call, statements: *statements, texts }));
        }
    }
    Ok(None)
}

/// How many entry points of a class lead to each function.
fn users(class: &Class) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    let entries: HashSet<usize> = class.entries.values().copied().collect();
    for entry in entries {
        for function in class.program.reach(entry) {
            *out.entry(function).or_default() += 1;
        }
    }
    out
}

/// The answer is null if a class has no names.
pub(super) fn compare(old: &Class, new: &Class, pairs: &mut Pairs<'_>) -> Result<Value> {
    let (olds, news) = (old.program.common_names(), new.program.common_names());
    if olds.is_empty() || news.is_empty() {
        return Ok(Value::Null);
    }
    let (before, after) = (users(old), users(new));
    let count = |users: &BTreeMap<usize, usize>, at: usize| users.get(&at).copied().unwrap_or(0);
    let mut changed = vec![];
    for (name, a) in &olds {
        let Some(b) = news.get(name) else { continue };
        let Some(found) = difference(pairs, *a, *b)? else { continue };
        changed.push(json!({
            "name": plain(name), "package": package(name), "what": found.kind.word(),
            "entry_points": count(&after, *b),
            "old": side(old, *a, found.statements.0, &found.texts.0),
            "new": side(new, *b, found.statements.1, &found.texts.1),
        }));
    }
    let only = |mine: &BTreeMap<String, usize>,
                other: &BTreeMap<String, usize>,
                users: &BTreeMap<usize, usize>| {
        let mine = mine.iter().filter(|(name, _)| !other.contains_key(*name));
        let rows = mine.map(|(name, at)| {
            json!({ "name": plain(name), "package": package(name), "entry_points": count(users, *at) })
        });
        sorted(rows.collect())
    };
    Ok(json!({
        "basis": crate::report::Basis::Compared.word(),
        "common": olds.keys().filter(|name| news.contains_key(*name)).count(),
        "changed": sorted(changed),
        "only_old": only(&olds, &news, &before), "only_new": only(&news, &olds, &after),
    }))
}

/// One side of a difference.
pub(super) fn side(class: &Class, function: usize, statement: usize, text: &str) -> Value {
    let mut place = class.place(function, statement);
    place["text"] = json!(text);
    place
}

/// A difference for the report, with the calls that lead to it.
pub(super) fn found(old: &Class, new: &Class, found: &Found) -> Value {
    let (difference, path) = (&found.difference, &found.path);
    let end = path.last().map_or((0, 0), |(functions, _)| *functions);
    let calls: Vec<Value> = path[..path.len().saturating_sub(1)]
        .iter()
        .map(|(functions, statements)| new.place(functions.1, statements.1))
        .collect();
    json!({
        "what": difference.kind.word(),
        "old": side(old, end.0, difference.statements.0, &difference.texts.0),
        "new": side(new, end.1, difference.statements.1, &difference.texts.1),
        "calls": calls,
    })
}

/// The functions with the most entry points first.
fn sorted(mut rows: Vec<Value>) -> Vec<Value> {
    rows.sort_by_cached_key(|row| {
        let users = row["entry_points"].as_u64().unwrap_or(0);
        (std::cmp::Reverse(users), row["name"].as_str().unwrap_or_default().to_owned())
    });
    rows
}
