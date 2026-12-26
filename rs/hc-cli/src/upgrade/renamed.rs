//! Names of variables that changed places.
//!
//! With `#[rename]`, a variable can have the address of another one. The types at the address fit, and the value
//! belongs to another name. Only the names in the source show it.

use std::collections::{BTreeMap, BTreeSet};

use super::fit::Fit;

/// The name of a variable, or of a member of a storage node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Name {
    /// The steps of the address around it. None for a variable.
    inside: Vec<String>,
    /// The steps of its own address.
    at: Vec<String>,
    /// Such as `fee`, or `vault.fee` in a component.
    field: String,
}

impl Name {
    pub(super) fn new(inside: &[String], at: &[String], field: &str) -> Self {
        Self { inside: inside.to_vec(), at: at.to_vec(), field: field.to_owned() }
    }

    /// The last part. A variable that moves into a component keeps it.
    fn last(&self) -> &str {
        self.field.rsplit('.').next().unwrap_or(&self.field)
    }
}

/// The addresses of a name next to each other, by the steps around it.
type Places<'a> = BTreeMap<(&'a [String], &'a str), BTreeSet<&'a [String]>>;

/// The names of one version.
#[derive(Default)]
pub(super) struct Names<'a> {
    full: Places<'a>,
    last: Places<'a>,
    /// All addresses, whatever the name is.
    known: BTreeSet<&'a [String]>,
}

impl<'a> Names<'a> {
    pub(super) fn new(all: impl Iterator<Item = &'a Name>) -> Self {
        let mut out = Self::default();
        for name in all {
            out.full.entry((&name.inside, &name.field)).or_default().insert(&name.at);
            out.last.entry((&name.inside, name.last())).or_default().insert(&name.at);
            out.known.insert(&name.at);
        }
        out
    }
}

/// What is strange about the names at one address, where the old version has `a` and the new one `b`.
///
/// A new name alone is fine. But if the new name had another address before, or the old name has another one now, the
/// value can be the one of another variable.
fn strange(a: &Name, b: &Name, [old, new]: [&Names<'_>; 2]) -> Option<(Fit, String)> {
    let mut worst = None;
    let forms = [
        (&old.full, &new.full, a.field.as_str(), b.field.as_str()),
        (&old.last, &new.last, a.last(), b.last()),
    ];
    for (olds, news, from, to) in forms {
        if from == to {
            continue;
        }
        let of = |places: &Places<'_>, name: &str| -> BTreeSet<Vec<String>> {
            let found = places.get(&(a.inside.as_slice(), name)).into_iter().flatten();
            found.filter(|at| **at != a.at.as_slice()).map(|at| at.to_vec()).collect()
        };
        let mut add = |fit: Fit, why: String| {
            if worst.as_ref().is_none_or(|(known, _)| *known < fit) {
                worst = Some((fit, why));
            }
        };
        let (before, still) = (of(olds, to), of(news, to));
        if before.iter().any(|at| !still.contains(at)) {
            let why = format!("{to} is where {from} was, and {to} had another address before");
            add(Fit::Changed, why);
        } else if !before.is_empty() {
            let why = format!("{to} is where {from} was, and the old version has a {to} elsewhere");
            add(Fit::Unknown, why);
        }
        let (now, was) = (of(news, from), of(olds, from));
        let moved = |at: &&Vec<String>| !was.contains(*at);
        if now.iter().filter(moved).any(|at| old.known.contains(at.as_slice())) {
            let why = format!(
                "{to} is where {from} was, and {from} has the address of another variable now"
            );
            add(Fit::Changed, why);
        } else if !now.is_empty() {
            let why = format!(
                "{to} is where {from} was, and the new version has a {from} elsewhere. Which one has the old value?"
            );
            add(Fit::Unknown, why);
        }
    }
    worst
}

/// All that is strange about the names on the way to one address in both versions.
pub(super) fn exchanged(old: &[Name], new: &[Name], names: [&Names<'_>; 2]) -> Vec<(Fit, String)> {
    let mut out = vec![];
    for a in old {
        let here = new.iter().filter(|b| a.inside == b.inside && a.at == b.at);
        out.extend(here.filter_map(|b| strange(a, b, names)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The answer for each address that both versions have. A name is `field=address`, or `field=node.address`.
    fn answers(old: &[&str], new: &[&str]) -> Vec<Option<Fit>> {
        let side = |list: &[&str]| -> Vec<Name> {
            let one = |text: &&str| {
                let (field, at) = text.split_once('=').expect("a name");
                let at: Vec<String> = at.split('.').map(str::to_owned).collect();
                Name::new(&at[..at.len() - 1], &at, field)
            };
            list.iter().map(one).collect()
        };
        let (old, new) = (side(old), side(new));
        let names = [&Names::new(old.iter()), &Names::new(new.iter())];
        let both = old.iter().filter(|a| new.iter().any(|b| a.at == b.at));
        both.map(|a| {
            exchanged(std::slice::from_ref(a), &new, names).into_iter().map(|(fit, _)| fit).max()
        })
        .collect()
    }

    #[test]
    fn a_name_at_the_address_of_another_one_is_strange() {
        let (changed, unknown) = (Some(Fit::Changed), Some(Fit::Unknown));
        assert_eq!(answers(&["a=a", "b=b"], &["a=a", "b=b"]), [None, None]);
        // Only a new name, or a new place in the source.
        assert_eq!(answers(&["a=a", "b=b"], &["fee=a", "x.b=b"]), [None, None]);
        assert_eq!(answers(&["one.a=a"], &["two.a=a", "two.b=b"]), [None]);
        assert_eq!(answers(&["a=a", "b=b"], &["b=a", "a=b"]), [changed, changed]);
        assert_eq!(answers(&["a=a", "b=b"], &["c=a", "a=b"]), [changed, changed]);
        assert_eq!(answers(&["a=a", "b=b"], &["a=b"]), [changed]);
        assert_eq!(answers(&["a=a"], &["old=a", "a=a2"]), [unknown]);
        assert_eq!(answers(&["one.v=v", "two.v=w"], &["two.v=v", "one.v=w"]), [changed, changed]);
        assert_eq!(answers(&["a=a", "one.b=x"], &["b=a", "one.b=x"]), [unknown, None]);
        assert_eq!(answers(&["a=n.a", "b=n.b"], &["b=n.a", "a=n.b"]), [changed, changed]);
        // A member of another node has nothing to do with it.
        assert_eq!(answers(&["a=n.a", "b=m.b"], &["b=n.a", "b=m.b"]), [None, None]);
    }
}
