//! Which cells of storage belong to which variable, and which of them an entry point uses.
//!
//! An address is the hash of a name, and then a hash of that with each key or name of a member. Two addresses are the
//! same only if all these steps are, so the steps are compared and not the hashes.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;
use serde_json::Value;

use super::layout::{KeyPart, Kind, Part, Variable, WIDTH};
use super::slots::{KEY, LENGTH, Slot};
use crate::names;

pub(super) fn felt(text: &str) -> Option<BigUint> {
    BigUint::parse_bytes(text.strip_prefix("0x")?.as_bytes(), 16)
}

/// One step of an address after its root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Step {
    /// The name of a member, or a constant key.
    Is(BigUint),
    /// Any number in these bounds. Without them, any felt.
    Within(Option<(BigUint, BigUint)>),
    /// A key that code of its own hashes, as one or more steps.
    Loose(String),
    /// Nobody knows what comes here, or whether anything does.
    Rest,
}

impl Step {
    fn of_key(key: &KeyPart) -> Self {
        match &key.part {
            // A negative number is a large felt, so it has no simple bounds.
            Part::Value(number) => {
                Self::Within(number.low.parse().ok().zip(number.high.parse().ok()))
            }
            Part::Custom(code) => Self::Loose(format!("{code:?}")),
            Part::Unknown { .. } => Self::Rest,
        }
    }

    /// A key as `hc facts` shows it. What is not clearly a constant can be anything.
    fn shown(key: &str) -> Self {
        let name = key.strip_prefix("selector!(\"").and_then(|rest| rest.strip_suffix("\")"));
        let name = name.filter(|name| name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'));
        let number = || match key.strip_prefix("0x") {
            Some(_) => felt(key),
            None if key.chars().all(|c| c.is_ascii_digit()) => key.parse().ok(),
            None => None,
        };
        name.and_then(|name| felt(&names::selector(name)))
            .or_else(number)
            .map_or(Self::Within(None), Self::Is)
    }
}

/// Whether two paths can be one address. With `sure`, a key of `a` that can be anything is not the name of a member.
fn meets(a: &[Step], b: &[Step], sure: bool) -> bool {
    let holds = |bounds: &Option<(BigUint, BigUint)>, n: &BigUint| {
        bounds.as_ref().is_none_or(|(low, high)| low <= n && n <= high)
    };
    let next = || meets(&a[1..], &b[1..], sure);
    match (a.first(), b.first()) {
        (Some(Step::Rest), _) | (_, Some(Step::Rest)) | (None, None) => true,
        (None, _) | (_, None) => false,
        (Some(Step::Loose(x)), Some(Step::Loose(y))) if x == y => next(),
        (Some(Step::Loose(_)), _) | (_, Some(Step::Loose(_))) => true,
        (Some(Step::Is(x)), Some(Step::Is(y))) => x == y && next(),
        (Some(Step::Is(n)), Some(Step::Within(bounds))) => holds(bounds, n) && next(),
        (Some(Step::Within(bounds)), Some(Step::Is(n))) => !sure && holds(bounds, n) && next(),
        (Some(Step::Within(_)), Some(Step::Within(_))) => next(),
    }
}

/// The steps to a slot. The length of a `Vec` is in the cell where a plain variable has its value.
pub(super) fn path(slot: &Slot) -> Vec<Step> {
    let mut keys = slot.keys.iter();
    let mut out = vec![];
    for part in cell(slot).iter().skip(1) {
        out.push(match part.strip_prefix('.') {
            Some(name) => felt(&names::selector(name)).map_or(Step::Rest, Step::Is),
            None if part == KEY => keys.next().map_or(Step::Rest, Step::of_key),
            None => Step::Rest,
        });
    }
    if matches!(slot.value.kind, Kind::Unknown { .. }) {
        out.push(Step::Rest);
    }
    out
}

/// How the address of a slot is made, without the word that only says what is in the cell.
fn cell(slot: &Slot) -> &[String] {
    match slot.chain.split_last() {
        Some((last, rest)) if last == LENGTH => rest,
        _ => &slot.chain,
    }
}

/// Whether two slots under one root can share a cell.
pub(super) fn clash(a: &Slot, b: &Slot) -> bool {
    meets(&path(a), &path(b), false)
}

/// A place in storage that an entry point reads or writes.
pub(super) struct Access {
    pub(super) root: BigUint,
    path: Vec<Step>,
    /// The cells after the address, apart from the parts of a text. `None`: any.
    cells: Option<BTreeSet<u64>>,
}

impl Access {
    /// `None` if the entry point computes the address.
    pub(super) fn read(place: &Value) -> Option<Self> {
        let keys = place["keys"].as_array().into_iter().flatten();
        let cells = place["own_cells"].as_array();
        Some(Self {
            root: felt(place["address"].as_str()?)?,
            path: keys.map(|key| key.as_str().map_or(Step::Rest, Step::shown)).collect(),
            cells: cells.map(|cells| cells.iter().filter_map(Value::as_u64).collect()),
        })
    }

    /// The place of the address after that of a variable at `root`, if a value there can have it.
    fn after(&self, root: &BigUint) -> Option<u64> {
        if self.root < *root {
            return None;
        }
        let first = u64::try_from(&self.root - root).ok().filter(|first| *first < WIDTH.into())?;
        // The hash of a cell inside of a value is no address of a variable.
        (first == 0 || self.path.is_empty()).then_some(first)
    }
}

/// How the variables of a version explain an access.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum Owner {
    Nobody,
    /// The access goes to this cell, and the value has only so many.
    Beyond(u64, u64),
    /// The entry point computes the cell.
    Somewhere,
    /// Code of the type stores the value, so nobody knows how many cells it has.
    Unsized,
    Variable,
}

/// The slots of one version by the addresses of their variables.
pub(super) struct Space(BTreeMap<BigUint, Vec<Slot>>);

/// Cells that the old version has in no variable, from one place after an address to another.
pub(super) struct Grown<'a> {
    pub(super) slot: &'a Slot,
    root: &'a BigUint,
    path: Vec<Step>,
    from: u64,
    to: Option<u64>,
}

impl Space {
    pub(super) fn new(variables: &[Variable]) -> Self {
        let mut out: BTreeMap<BigUint, Vec<Slot>> = BTreeMap::new();
        for variable in variables {
            // The address comes from hc-oracle. Without it, each use of the variable is one that nobody knows.
            if let Some(root) = felt(&variable.address) {
                out.entry(root).or_default().extend(Slot::all(variable));
            }
        }
        Self(out)
    }

    /// All that is known about the storage, apart from places in the source.
    pub(super) fn print(&self) -> String {
        self.0.values().flatten().map(Slot::print).collect::<Vec<_>>().join("\n")
    }

    /// Whether an address is the one of a variable, or one of the cells after it.
    pub(super) fn is_near(&self, address: &BigUint) -> bool {
        let near = self.0.range(..=address).next_back();
        near.is_some_and(|(root, _)| address - root < BigUint::from(WIDTH))
    }

    /// Whether the variables explain an access.
    pub(super) fn owner(&self, access: &Access) -> Owner {
        let near = self.0.range(..=&access.root).next_back();
        let Some((root, slots)) = near else { return Owner::Nobody };
        let Some(first) = access.after(root) else { return Owner::Nobody };
        let fits: Vec<&Slot> =
            slots.iter().filter(|slot| meets(&access.path, &path(slot), true)).collect();
        if fits.is_empty() {
            return Owner::Nobody;
        }
        let Some(size) = fits.iter().map(|slot| size(slot)).try_fold(0, |a, b| Some(a.max(b?)))
        else {
            // The type can be the same, and another value can be in the next cell.
            return Owner::Unsized;
        };
        let Some(cells) = &access.cells else { return Owner::Somewhere };
        match cells.last().map(|last| last + first) {
            Some(last) if last >= size && first > 0 => Owner::Nobody,
            Some(last) if last >= size => Owner::Beyond(last, size),
            _ => Owner::Variable,
        }
    }

    /// The cells of this version that no variable of the old one has.
    pub(super) fn grown<'a>(&'a self, old: &Self) -> Vec<Grown<'a>> {
        let mut out = vec![];
        for (root, slots) in &self.0 {
            for slot in slots {
                let before: Vec<_> = old.0.get(root).into_iter().flatten().collect();
                let before: Vec<_> =
                    before.into_iter().filter(|one| cell(one) == cell(slot)).collect();
                let now = slot.value.cells();
                if before.iter().any(|one| one.value.cells() == now) {
                    continue;
                }
                // Cells of a type with code of its own count as none, so more is new and not less.
                let least = |one: &&Slot| one.value.cells().map_or(0, |cells| cells.count.into());
                let from = before.iter().map(least).max().unwrap_or(0);
                let to = size(slot);
                if to.is_none_or(|to| to > from) {
                    out.push(Grown { slot, root, path: path(slot), from, to });
                }
            }
        }
        out
    }
}

fn size(slot: &Slot) -> Option<u64> {
    slot.value.cells().and_then(|cells| cells.known()).map(u64::from)
}

impl Grown<'_> {
    /// No variable of the old version is here at all.
    pub(super) fn is_new(&self) -> bool {
        self.from == 0
    }

    /// Whether its address is a hash of the one of the variable with a key or a name.
    pub(super) fn is_inside(&self) -> bool {
        !self.path.is_empty()
    }

    /// Whether an access can be to one of these cells.
    pub(super) fn meets(&self, access: &Access) -> bool {
        let inside = |n: u64| n >= self.from && self.to.is_none_or(|to| n < to);
        access.after(self.root).is_some_and(|first| {
            access.cells.as_ref().is_none_or(|cells| cells.iter().any(|n| inside(n + first)))
                && meets(&access.path, &self.path, false)
        })
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn number(high: &str) -> Value {
        json!({ "kind": "value", "family": "integer", "low": "0", "high": high })
    }

    fn pair() -> Value {
        json!({ "kind": "struct", "named": true, "members": [
            { "name": "a", "layout": number("255") }, { "name": "b", "layout": number("255") }] })
    }

    fn space(layouts: &[(&str, Value)]) -> Space {
        let rows = layouts.iter().map(|(address, layout)| {
            let row = json!({ "field": "v", "name": "v", "address": address, "place": null, "layout": layout });
            serde_json::from_value(row).expect("a variable")
        });
        Space::new(&rows.collect::<Vec<_>>())
    }

    fn map(value: &Value) -> Value {
        json!({ "kind": "map", "value": value, "key": { "type": "u8", "parts": [
            { "name": "", "kind": "value", "family": "integer", "low": "0", "high": "255" }] } })
    }

    fn access(address: &str, keys: &[&str], cells: &Value) -> Access {
        let place = json!({ "address": address, "keys": keys, "own_cells": cells });
        Access::read(&place).expect("an address")
    }

    #[test]
    fn an_access_needs_a_variable_with_this_cell() {
        let all = space(&[("0x1000", pair()), ("0x2000", map(&pair()))]);
        let owner =
            |address, keys: &[&str], cells: Value| all.owner(&access(address, keys, &cells));
        assert_eq!(owner("0x1000", &[], json!([0, 1])), Owner::Variable);
        assert_eq!(owner("0x1001", &[], json!([0])), Owner::Variable);
        assert_eq!(owner("0x1000", &[], json!([2])), Owner::Beyond(2, 2));
        assert_eq!(owner("0x1002", &[], json!([0])), Owner::Nobody);
        assert_eq!(owner("0x1000", &[], Value::Null), Owner::Somewhere);
        assert_eq!(owner("0xfff", &[], json!([0])), Owner::Nobody);
        // The root of a map has no value, and an entry has no entries.
        assert_eq!(owner("0x2000", &[], json!([0])), Owner::Nobody);
        assert_eq!(owner("0x2000", &["who"], json!([1])), Owner::Variable);
        assert_eq!(owner("0x2000", &["3"], json!([2])), Owner::Beyond(2, 2));
        assert_eq!(owner("0x2000", &["3", "4"], json!([0])), Owner::Nobody);
        assert_eq!(owner("0x1000", &["3"], json!([0])), Owner::Nobody);
    }

    #[test]
    fn only_new_cells_can_have_an_old_write() {
        let old = space(&[("0x1000", number("255")), ("0x2000", map(&number("255")))]);
        let new = space(&[("0x1000", pair()), ("0x2000", map(&pair())), ("0x3000", number("1"))]);
        let grown = new.grown(&old);
        let hits = |address, keys: &[&str], cells: Value| {
            let access = access(address, keys, &cells);
            grown.iter().filter(|one| one.meets(&access)).count()
        };
        assert_eq!(grown.len(), 3);
        assert_eq!(hits("0x1000", &[], json!([0])), 0);
        assert_eq!(hits("0x1000", &[], json!([0, 1])), 1);
        assert_eq!(hits("0x1001", &[], json!([0])), 1);
        assert_eq!(hits("0x1000", &[], Value::Null), 1);
        assert_eq!(hits("0x2000", &["3"], json!([1])), 1);
        assert_eq!(hits("0x2000", &["3"], json!([0])), 0);
        assert_eq!(hits("0x2000", &["300"], json!([1])), 0);
        assert_eq!(hits("0x3000", &[], json!([0])), 1);
        assert!(new.grown(&new).is_empty());
        assert_eq!(grown.iter().filter(|one| one.is_inside()).count(), 1);
        let near = |address: u32| new.is_near(&address.into());
        assert!(near(0x3000) && near(0x30ff) && !near(0x3100) && !near(0xfff));
    }

    #[test]
    fn a_key_can_be_the_name_of_a_member() {
        let name = felt(&names::selector("c")).expect("a hash");
        let small = Step::Within(Some((0u8.into(), 255u8.into())));
        assert!(meets(&[Step::Is(name.clone())], &[Step::Within(None)], false));
        assert!(!meets(&[Step::Is(name.clone())], &[small], false));
        assert!(!meets(&[Step::Within(None)], &[Step::Is(name.clone())], true));
        assert!(meets(&[Step::Loose("x".into())], &[Step::Is(name.clone())], false));
        assert!(!meets(&[], &[Step::Loose("x".into())], false));
        let two = |end: Step| [Step::Loose("x".into()), end];
        assert!(!meets(&two(Step::Is(name.clone())), &two(Step::Is(1u8.into())), false));
        assert_eq!(Step::shown("selector!(\"c\")"), Step::Is(name));
        assert_eq!(Step::shown("0x12"), Step::Is(18u8.into()));
        for any in ["who", "'abc'", "1 or 2", "<arguments>", ""] {
            assert!(!matches!(Step::shown(any), Step::Is(_)), "{any}");
        }
    }
}
