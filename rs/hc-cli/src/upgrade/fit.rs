//! Does a value that the old version stored mean the same to the new version?
//!
//! `Same` and `Compatible`: the new version reads every value that the old one can store as this value.
//! `Changed`: it reads some value as another one, or fails. `Unknown`: neither is shown.

use std::collections::BTreeSet;

use num_bigint::BigInt;

use super::layout::{Cells, Code, KeyPart, Kind, Layout, Number, Part, Spare, Variant, WIDTH};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Fit {
    Same,
    Compatible,
    Unknown,
    Changed,
}

impl Fit {
    pub(super) const fn word(self) -> &'static str {
        match self {
            Self::Same => "same",
            Self::Compatible => "compatible",
            Self::Unknown => "unknown",
            Self::Changed => "changed",
        }
    }
}

/// An answer with a reason for each part that is not the same.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Findings(pub(super) Vec<(Fit, String)>);

impl Findings {
    fn one(fit: Fit, why: impl Into<String>) -> Self {
        Self(vec![(fit, why.into())])
    }

    fn add(&mut self, fit: Fit, why: impl Into<String>) {
        self.0.push((fit, why.into()));
    }

    pub(super) fn fit(&self) -> Fit {
        self.0.iter().map(|(fit, _)| *fit).max().unwrap_or(Fit::Same)
    }
}

/// The part of a value that one type decides about.
struct Leaf<'a> {
    names: Vec<Name>,
    at: Cells,
    layout: LeafLayout<'a>,
}

#[derive(Clone, Copy)]
enum LeafLayout<'a> {
    Whole(&'a Layout),
    /// One half of a `u256`.
    Half,
}

/// A step from a value to a part of it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Name {
    text: String,
    /// Only a struct has names. A tuple has places.
    named: bool,
    /// There is no other member, so its name says nothing about the place.
    sole: bool,
}

fn joined(names: &[Name], soles: bool) -> String {
    let names = names.iter().filter(|name| soles || !name.sole);
    names.map(|name| name.text.as_str()).collect::<Vec<_>>().join(".")
}

/// Cut a value into parts until a type decides. `false` if the place of a part is not known.
fn leaves<'a>(layout: &'a Layout, names: &[Name], at: &Cells, out: &mut Vec<Leaf<'a>>) -> bool {
    let Kind::Struct { named, members } = &layout.kind else {
        out.push(Leaf { names: names.to_vec(), at: at.clone(), layout: LeafLayout::Whole(layout) });
        return true;
    };
    let mut at = at.clone();
    let sole = members.len() == 1;
    for (n, member) in members.iter().enumerate() {
        let mut names = names.to_vec();
        names.push(Name { text: member.name.clone(), named: *named, sole });
        if !leaves(&member.layout, &names, &at, out) {
            return false;
        }
        match member.layout.cells() {
            Some(cells) => at = at.plus(&cells),
            None => return n + 1 == members.len(),
        }
    }
    true
}

/// A `u256` against two numbers: cut it into its halves.
fn split(list: &mut Vec<Leaf<'_>>, other: &[Leaf<'_>]) {
    let is_u256 =
        |leaf: &Leaf<'_>| matches!(leaf.layout, LeafLayout::Whole(Layout { kind: Kind::U256, .. }));
    let mut out = vec![];
    for leaf in list.drain(..) {
        let second = leaf.at.plus(&Cells::new(1));
        let whole = other.iter().any(|o| o.at == leaf.at && is_u256(o));
        if !is_u256(&leaf) || whole || !other.iter().any(|o| o.at == second) {
            out.push(leaf);
            continue;
        }
        for (name, at) in [("low", leaf.at), ("high", second)] {
            let mut names = leaf.names.clone();
            names.push(Name { text: name.into(), named: true, sole: false });
            out.push(Leaf { names, at, layout: LeafLayout::Half });
        }
    }
    *list = out;
}

fn half() -> Number {
    let high = (BigInt::from(1) << 128u8) - 1u8;
    Number { family: "integer".into(), low: "0".into(), high: high.to_string() }
}

/// The meaning of cells after the end of the old value.
#[derive(Clone, Copy)]
struct Old<'a> {
    /// The old version has never written a cell from here on.
    end: Option<&'a Cells>,
}

impl Old<'_> {
    /// Whether the old version has left this cell empty. `None` if that is not known.
    fn empty(self, at: &Cells) -> Option<bool> {
        let end = self.end?;
        (end.customs == at.customs).then_some(at.count >= end.count)
    }
}

/// Compare two values at the start of one address.
pub(super) fn stored(old: &Layout, new: &Layout) -> Findings {
    let end = old.cells();
    let mut out = values(old, new, &Cells::default(), Old { end: end.as_ref() }, "");
    if new.is_too_long() && !old.is_too_long() {
        out.add(
            Fit::Changed,
            format!(
                "the new type can have more than {WIDTH} cells, and the code for such a value fails"
            ),
        );
    }
    let (a, b) = (old.spares(), new.spares());
    if a.len() > b.len() || a.iter().zip(&b).any(|(a, b)| !same_spare(a, b)) {
        out.add(
            Fit::Unknown,
            "a type argument that is in no member changed, and only the code around the type knows if its cells have \
             such values",
        );
    }
    // The row of the report has a name for the whole value.
    for (_, text) in &mut out.0 {
        if let Some(rest) = text.strip_prefix("the value: ") {
            *text = rest.to_owned();
        }
    }
    out
}

fn same_spare(old: &Spare, new: &Spare) -> bool {
    let stored = match (&old.layout, &new.layout) {
        (Some(a), Some(b)) => a.is_clear() && b.is_clear() && stored(a, b).fit() == Fit::Same,
        (None, None) => true,
        _ => false,
    };
    stored && !old.shape.is_null() && old.shape == new.shape
}

/// `value` or `value.member`
fn at_path(path: &str, name: &str) -> String {
    match (path.is_empty(), name.is_empty()) {
        (true, true) => "the value".into(),
        (true, false) => name.into(),
        (false, true) => path.into(),
        (false, false) => format!("{path}.{name}"),
    }
}

fn values(old: &Layout, new: &Layout, at: &Cells, end: Old<'_>, path: &str) -> Findings {
    if !matches!(old.kind, Kind::Struct { .. }) && !matches!(new.kind, Kind::Struct { .. }) {
        return leaf(old, new, at, end, path);
    }
    let (mut a, mut b) = (vec![], vec![]);
    if !leaves(old, &[], at, &mut a) || !leaves(new, &[], at, &mut b) {
        return Findings::one(
            Fit::Unknown,
            format!("{}: the place of a member is not known", at_path(path, "")),
        );
    }
    split(&mut a, &b);
    split(&mut b, &a);
    let mut out = Findings::default();
    let names = |list: &[Leaf<'_>]| -> BTreeSet<String> {
        list.iter().map(|leaf| joined(&leaf.names, true)).collect()
    };
    let (olds, news) = (names(&a), names(&b));
    let mut used = BTreeSet::new();
    for one in &a {
        let name = joined(&one.names, true);
        let title = at_path(path, &name);
        // An enum without variants has no cell, so the part after it is at the same place.
        let next = |(position, other): (usize, &Leaf<'_>)| {
            (other.at == one.at && !used.contains(&position)).then_some(position)
        };
        let Some(position) = b.iter().enumerate().find_map(next) else {
            let why = if news.contains(&name) {
                format!("{title} is in another cell now")
            } else {
                format!("{title} is gone, and its cell has no reader")
            };
            out.add(Fit::Changed, why);
            continue;
        };
        used.insert(position);
        let other = &b[position];
        rename(&mut out, one, other, (&olds, &news), path);
        let more = match (one.layout, other.layout) {
            (LeafLayout::Whole(a), LeafLayout::Whole(b)) => leaf(a, b, &one.at, end, &title),
            (LeafLayout::Half, LeafLayout::Half) => Findings::default(),
            (LeafLayout::Half, LeafLayout::Whole(b)) => match &b.kind {
                Kind::Value(b) => number(&half(), b, &title),
                _ => Findings::one(Fit::Changed, format!("{title} was half of a u256")),
            },
            (LeafLayout::Whole(a), LeafLayout::Half) => match &a.kind {
                Kind::Value(a) => number(a, &half(), &title),
                _ => Findings::one(Fit::Changed, format!("{title} is half of a u256 now")),
            },
        };
        out.0.extend(more.0);
    }
    for (_, one) in b.iter().enumerate().filter(|(position, _)| !used.contains(position)) {
        let title = at_path(path, &joined(&one.names, true));
        let empty = match one.layout {
            LeafLayout::Whole(layout) => layout.reads_empty(),
            LeafLayout::Half => Some(true),
        };
        added(&mut out, end.empty(&one.at), empty, &title);
    }
    out
}

/// A new part of a value that can be in storage already.
fn added(out: &mut Findings, clean: Option<bool>, empty: Option<bool>, title: &str) {
    match (clean, empty) {
        (Some(false), _) => out.add(
            Fit::Changed,
            format!("{title} is new and reads a cell that the old version uses for something else"),
        ),
        (_, Some(false)) => out.add(
            Fit::Changed,
            format!(
                "{title} is new, and its type cannot be read from an empty cell. So old values fail"
            ),
        ),
        (None, _) => out.add(Fit::Unknown, format!("{title} is new, and its cell can be in use")),
        (_, None) => out.add(
            Fit::Unknown,
            format!("{title} is new, and it is not known how its type reads an empty cell"),
        ),
        _ => out.add(
            Fit::Compatible,
            format!("{title} is new at the end, and old values have it as 0"),
        ),
    }
}

/// What it means that two parts at the same place have other names.
fn rename(
    out: &mut Findings,
    old: &Leaf<'_>,
    new: &Leaf<'_>,
    (olds, news): (&BTreeSet<String>, &BTreeSet<String>),
    path: &str,
) {
    let full = |leaf: &Leaf<'_>| joined(&leaf.names, true);
    let named = |leaf: &Leaf<'_>| leaf.names.iter().filter(|n| !n.sole).all(|n| n.named);
    let (a, b) = (full(old), full(new));
    if a == b && named(old) == named(new) || joined(&old.names, false) == joined(&new.names, false)
    {
        return;
    }
    let (from, to) = (at_path(path, &a), at_path(path, &b));
    if named(old) != named(new) {
        out.add(Fit::Unknown, format!("{to} is where {from} was, and only one of them has a name"));
    } else if news.contains(&a) || olds.contains(&b) {
        out.add(Fit::Changed, format!("{to} is where {from} was: the order changed"));
    } else {
        out.add(
            Fit::Unknown,
            format!("{to} is where {from} was. A new name is fine, another meaning is not"),
        );
    }
}

fn bounds(number: &Number) -> Option<(BigInt, BigInt)> {
    Some((number.low.parse().ok()?, number.high.parse().ok()?))
}

/// Two numbers in one cell.
fn number(old: &Number, new: &Number, title: &str) -> Findings {
    if old == new {
        return Findings::default();
    }
    if new.family == "felt" {
        return Findings::one(
            Fit::Compatible,
            format!("{title}: the new type has all old numbers"),
        );
    }
    let inside = match (bounds(old), bounds(new)) {
        (Some(a), Some(b)) => b.0 <= a.0 && a.1 <= b.1,
        // The old type is a felt, and the new one is smaller.
        _ => false,
    };
    if !inside {
        let why = format!("{title}: the new type does not have all numbers of the old one");
        return Findings::one(Fit::Changed, why);
    }
    let family = (old.family.as_str(), new.family.as_str());
    match family {
        (a, b) if a == b => {
            Findings::one(Fit::Compatible, format!("{title}: the new type has all old numbers"))
        }
        ("bool", "integer") => {
            Findings::one(Fit::Compatible, format!("{title}: false reads as 0 and true as 1"))
        }
        (a, b) => Findings::one(Fit::Unknown, format!("{title}: this was {a}, and is {b} now")),
    }
}

/// The fingerprints of code of the user.
fn codes(old: &Code, new: &Code) -> bool {
    old.digest.is_some() && old.digest == new.digest && old.shape == new.shape
}

const UNCLEAR: &str = "the command does not know all of its type or of the code that stores it";

/// Why two packings are not the same.
fn unequal(old: &Code, new: &Code) -> &'static str {
    if old.digest.is_none() || new.digest.is_none() {
        UNCLEAR
    } else if old.shape == new.shape {
        "the code that packs it is not the same"
    } else {
        "the packed type is not the same"
    }
}

fn leaf(old: &Layout, new: &Layout, at: &Cells, end: Old<'_>, path: &str) -> Findings {
    let title = &at_path(path, "");
    let changed = |why: &str| Findings::one(Fit::Changed, format!("{title}: {why}"));
    let unknown = |why: &str| Findings::one(Fit::Unknown, format!("{title}: {why}"));
    match (&old.kind, &new.kind) {
        (Kind::Unknown { reason }, _) | (_, Kind::Unknown { reason }) => unknown(reason),
        (Kind::Value(a), Kind::Value(b)) => number(a, b, title),
        (Kind::U256, Kind::U256) | (Kind::ByteArray, Kind::ByteArray) => Findings::default(),
        (Kind::NonZero { of: a }, Kind::NonZero { of: b }) => values(a, b, at, end, path),
        (Kind::NonZero { of }, _) => {
            let mut out = values(of, new, at, end, path);
            out.add(Fit::Compatible, format!("{title}: the new type can be zero too"));
            out
        }
        (_, Kind::NonZero { .. }) => changed("the new type cannot be zero, and an old value can"),
        (Kind::Value(a), Kind::U256) => {
            if number(a, &half(), title).fit() == Fit::Changed {
                return changed("the new type does not have all numbers of the old one");
            }
            if a.family != "integer" {
                return unknown(&format!("this was {}, and is integer now", a.family));
            }
            match end.empty(&at.plus(&Cells::new(1))) {
                Some(true) => Findings::one(
                    Fit::Compatible,
                    format!("{title}: the upper half is a new cell, and old values have it as 0"),
                ),
                Some(false) => changed("the upper half is a cell that the old version uses"),
                None => unknown("the upper half can be a cell in use"),
            }
        }
        (Kind::U256, Kind::Value(_)) => changed("only the lower half is read now"),
        (Kind::Enum { variants: a }, Kind::Enum { variants: b }) => variants(a, b, at, end, path),
        (Kind::Packed { packed: a, code: x }, Kind::Packed { packed: b, code: y }) => {
            let below = values(a, b, at, end, path);
            if below.fit() == Fit::Changed {
                return below;
            }
            if codes(x, y) && below.fit() == Fit::Same {
                return Findings::default();
            }
            unknown(unequal(x, y))
        }
        (Kind::Packed { .. }, _) | (_, Kind::Packed { .. }) => {
            let word = if matches!(new.kind, Kind::Packed { .. }) { "is" } else { "was" };
            let known = |layout: &Layout| layout.cells().and_then(|cells| cells.known());
            match (known(old), known(new)) {
                (Some(a), Some(b)) if b < a => changed(&format!(
                    "it {word} packed, and the new version reads {b} of {a} cells"
                )),
                _ => unknown(&format!("it {word} packed, and the other version does not pack it")),
            }
        }
        (Kind::Custom(a), Kind::Custom(b)) => {
            // An address in the value can lead to more cells, and any code of the package can use them.
            let leads = a.shape.to_string().contains("::storage_access::Storage");
            let package = a.package.is_some() && a.package == b.package;
            if codes(a, b) && (package || !leads) {
                Findings::default()
            } else if codes(a, b) {
                unknown("it has a storage address, and other code of its package changed")
            } else if a.digest.is_none() || b.digest.is_none() {
                unknown(UNCLEAR)
            } else {
                unknown(&format!(
                    "its own code in {} reads and writes it, and that changed",
                    b.name
                ))
            }
        }
        (Kind::Custom(code), _) | (_, Kind::Custom(code)) => {
            unknown(&format!("its own code in {} reads and writes it in one version", code.name))
        }
        (Kind::Value(a), Kind::Enum { variants }) => {
            let numbers: BTreeSet<BigInt> = variants.iter().map(|v| v.number.into()).collect();
            let all = bounds(a).is_some_and(|(low, high)| {
                &high - &low < BigInt::from(256)
                    && num_iter(&low, &high).all(|n| numbers.contains(&n))
            });
            if all {
                unknown("it was a number, and is an enum now")
            } else {
                changed("it was a number, and the enum has no variant for some of them")
            }
        }
        (Kind::Enum { variants }, Kind::Value(b)) => {
            let empty = |v: &Variant| v.layout.cells().is_some_and(|c| c == Cells::default());
            let fits = |v: &Variant| {
                bounds(b)
                    .is_none_or(|(low, high)| low <= v.number.into() && high >= v.number.into())
            };
            if variants.iter().all(|v| empty(v) && fits(v)) {
                unknown("it was an enum, and is a number now")
            } else {
                changed("it was an enum, and the number has not all of it")
            }
        }
        _ => changed(&format!("{} is stored in another way than {}", new.title(), old.title())),
    }
}

fn num_iter(low: &BigInt, high: &BigInt) -> impl Iterator<Item = BigInt> {
    let (mut at, high) = (low.clone(), high.clone());
    std::iter::from_fn(move || {
        (at <= high).then(|| {
            let now = at.clone();
            at += 1;
            now
        })
    })
}

fn variants(old: &[Variant], new: &[Variant], at: &Cells, end: Old<'_>, path: &str) -> Findings {
    let mut out = Findings::default();
    let title = at_path(path, "");
    let next = at.plus(&Cells::new(1));
    for one in old {
        let name = &one.name;
        let same = new.iter().find(|other| other.name == *name);
        let here = new.iter().find(|other| other.number == one.number);
        let other = match (same, here) {
            (Some(other), _) if other.number == one.number => other,
            (Some(other), here) => {
                let read = here.map_or("an error".to_owned(), |here| here.name.clone());
                out.add(
                    Fit::Changed,
                    format!(
                        "{title}: a stored {name} reads as {read}, because its number was {} and is {} now",
                        one.number, other.number
                    ),
                );
                continue;
            }
            (None, None) => {
                out.add(
                    Fit::Changed,
                    format!("{title}: a stored {name} fails, the variant is gone"),
                );
                continue;
            }
            (None, Some(other)) if old.iter().any(|v| v.name == other.name) => {
                out.add(Fit::Changed, format!("{title}: a stored {name} reads as {}", other.name));
                continue;
            }
            (None, Some(other)) => {
                out.add(
                    Fit::Unknown,
                    format!(
                        "{title}: {} has the number of {name}. A new name is fine, another meaning is not",
                        other.name
                    ),
                );
                other
            }
        };
        out.0.extend(values(&one.layout, &other.layout, &next, end, &at_path(path, name)).0);
    }
    let known = |v: &&Variant| !old.iter().any(|one| one.name == v.name || one.number == v.number);
    let names: Vec<&str> = new.iter().filter(known).map(|v| v.name.as_str()).collect();
    if !names.is_empty() {
        out.add(Fit::Compatible, format!("{title}: new variants {}", names.join(", ")));
    }
    out
}

/// Compare the numbers that the keys of a map add to an address.
pub(super) fn keys(old: &[KeyPart], new: &[KeyPart]) -> Findings {
    let mut out = Findings::default();
    let names = |list: &[KeyPart]| -> Vec<String> { list.iter().map(|k| k.name.clone()).collect() };
    let (olds, news) = (names(old), names(new));
    for (a, b) in old.iter().zip(new) {
        let title =
            if b.name.is_empty() { "the key".to_owned() } else { format!("the key {}", b.name) };
        if a.name != b.name && old.len() > 1 {
            if a.name.is_empty() || b.name.is_empty() {
                out.add(Fit::Unknown, format!("{title}: only one version has a name for it"));
            } else if news.contains(&a.name) || olds.contains(&b.name) {
                out.add(
                    Fit::Changed,
                    format!("{title} is where {} was: the order changed", a.name),
                );
            } else {
                out.add(Fit::Unknown, format!("{title} is where {} was", a.name));
            }
        }
        match (&a.part, &b.part) {
            (Part::Unknown { reason }, _) | (_, Part::Unknown { reason }) => {
                out.add(Fit::Unknown, format!("{title}: {reason}"));
            }
            (Part::Value(a), Part::Value(b)) => {
                let found = number(a, b, &title);
                if found.fit() == Fit::Changed {
                    out.add(
                        Fit::Changed,
                        format!("{title}: the new type does not have all old keys"),
                    );
                } else {
                    out.0.extend(found.0);
                }
            }
            (Part::Custom(a), Part::Custom(b)) if codes(a, b) => {}
            (Part::Custom(code), _) | (_, Part::Custom(code)) => {
                out.add(Fit::Unknown, format!("{title}: its own code {} hashes it", code.name));
            }
        }
    }
    out
}
