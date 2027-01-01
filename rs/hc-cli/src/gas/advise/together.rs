//! One patch for all suggestions that go together.
//!
//! Each suggestion has a patch for the source as it is. After one of them, the lines around another
//! can differ, so the patches do not apply one after the other. Here their edits are put into one.
//!
//! The rules look at each place alone, so two edits that are right alone can be wrong together. Where a
//! build is possible, a set that does not build or breaks a test is made smaller until it is good.

use std::collections::BTreeMap;

use anyhow::Result;

use super::Advice;
use super::cost::{PerCall, Range};
use super::measure::{Outcome, Tried};
use super::patch;
use super::suggest::{Edit, Safety, Suggestion};

/// What the source says, by the number of the file.
#[derive(Clone, Copy)]
pub(super) struct Source<'a> {
    /// Does the file have this name?
    pub(super) used: &'a dyn Fn(usize, &str) -> bool,
    pub(super) text: &'a dyn Fn(usize, Range) -> &'a str,
}

pub(super) struct Together {
    /// Numbers of the suggestions in the patch.
    pub(super) numbers: Vec<usize>,
    /// The other suggestions, and why they are not in it.
    pub(super) left_out: Vec<(usize, String)>,
    pub(super) edits: Vec<Edit>,
    pub(super) saving: PerCall,
    pub(super) measured: Option<Outcome>,
    /// The compiler accepted the source with this patch.
    pub(super) builds: bool,
    /// The new variables so far, with their file and function.
    names: Vec<(usize, String, String)>,
}

/// The variables that an edit declares: `let x = ...`, `let mut x: T = ...` or `let (x, y) = ...`.
fn declared(edit: &Edit) -> impl Iterator<Item = &str> {
    let pattern = edit.text.strip_prefix("let ").and_then(|text| text.split(['=', ':']).next());
    pattern.unwrap_or_default().split(|c| !is_part(c)).filter(|name| !matches!(*name, "" | "mut"))
}

fn is_part(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The variables that a text declares with `let`.
fn variables(text: &str) -> impl Iterator<Item = &str> {
    let declares = |(at, _): &(usize, &str)| !text[..*at].ends_with(is_part);
    text.match_indices("let ").filter(declares).filter_map(|(at, word)| {
        let rest = text[at + word.len()..].trim_start();
        let rest = rest.strip_prefix("mut ").unwrap_or(rest).trim_start();
        rest.split(|c: char| !is_part(c)).next().filter(|name| !name.is_empty())
    })
}

/// Does a text use a variable? A member or a path can end with the same word.
fn mentions(text: &str, name: &str) -> bool {
    text.match_indices(name).any(|(at, _)| {
        let (before, after) = (&text[..at], &text[at + name.len()..]);
        !before.ends_with(is_part)
            && !after.starts_with(is_part)
            && !before.ends_with('.')
            && !before.ends_with("::")
    })
}

/// A variable that the edits of `one` take away and that the new text of `two` needs.
fn taken<'a>(one: &Suggestion, two: &Suggestion, source: &Source<'a>) -> Option<&'a str> {
    if (one.file, &one.function) != (two.file, &two.function) {
        return None;
    }
    let gone = one.edits.iter().flat_map(|edit| {
        let old = variables((source.text)(edit.file, edit.range));
        old.filter(|name| !variables(&edit.text).any(|new| new == *name))
    });
    let mut gone = gone.filter(|name| two.edits.iter().any(|edit| mentions(&edit.text, name)));
    gone.next()
}

/// Why two suggestions cannot be in one patch.
fn clash(number: usize, first: &Suggestion, one: &Suggestion, source: &Source) -> Option<String> {
    if patch::overlap(&first.edits, &one.edits) {
        return Some(format!("changes the same text as {number}"));
    }
    if let Some(name) = taken(one, first, source) {
        return Some(format!("removes the variable `{name}` that {number} uses"));
    }
    let name = taken(first, one, source)?;
    Some(format!("uses the variable `{name}` that {number} removes"))
}

/// Add the members of a group for which `good` holds with all that are in already. It asks for the whole
/// group first, so a group without a bad member costs one question.
fn grow(
    kept: &mut Vec<usize>,
    bad: &mut Vec<(usize, String)>,
    group: &[usize],
    good: &mut impl FnMut(&[usize]) -> Result<Option<String>>,
) -> Result<()> {
    let mut all = [kept.as_slice(), group].concat();
    all.sort_unstable();
    let Some(why) = good(&all)? else {
        *kept = all;
        return Ok(());
    };
    if let &[one] = group {
        bad.push((one, format!("{why} together with the others")));
        return Ok(());
    }
    let (first, second) = group.split_at(group.len() / 2);
    grow(kept, bad, first, good)?;
    grow(kept, bad, second, good)
}

/// Replace a name where it is a whole word.
fn rename(text: &str, old: &str, new: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(is_part) {
        let (other, word) = rest.split_at(start);
        let end = word.find(|c| !is_part(c)).unwrap_or(word.len());
        out.push_str(other);
        out.push_str(if &word[..end] == old { new } else { &word[..end] });
        rest = &word[end..];
    }
    out + rest
}

impl Together {
    /// Take the suggestions in their order, the best first. A patch that breaks stored data is a decision
    /// of its own, so it is never part of this one. `refused` has others that must not be in it.
    fn of(good: &[Advice], source: &Source, refused: &BTreeMap<usize, String>) -> Self {
        let mut out = Self {
            numbers: Vec::new(),
            left_out: Vec::new(),
            edits: Vec::new(),
            saving: PerCall::new(),
            measured: None,
            builds: false,
            names: Vec::new(),
        };
        for (at, advice) in good.iter().enumerate() {
            let one = &advice.suggestion;
            let why = if one.safety == Safety::Review {
                Some("review the arithmetic separately or measure with hc explore".to_owned())
            } else if one.safety == Safety::Layout {
                Some("breaks stored data".to_owned())
            } else if let Some(why) = refused.get(&(at + 1)) {
                Some(why.clone())
            } else {
                let mut taken = out.numbers.iter();
                taken.find_map(|&number| clash(number, &good[number - 1].suggestion, one, source))
            };
            if let Some(why) = why {
                out.left_out.push((at + 1, why));
                continue;
            }
            out.numbers.push(at + 1);
            out.add(one, source.used);
            for (&call, gas) in &advice.saving {
                *out.saving.entry(call).or_default() += gas;
            }
        }
        out
    }

    /// The largest set that goes together. `attempt` tries a patch, if that is possible.
    pub(super) fn new(
        good: &[Advice],
        source: &Source,
        mut attempt: Option<impl FnMut(&[Edit]) -> Result<Tried>>,
    ) -> Result<Option<Self>> {
        let mut refused = BTreeMap::new();
        for (at, advice) in good.iter().enumerate() {
            if let Some(why) = advice.measured.as_ref().and_then(Outcome::fault) {
                refused.insert(at + 1, why);
            }
        }
        let out = Self::of(good, source, &refused);
        if out.numbers.len() < 2 {
            return Ok(None);
        }
        let Some(attempt) = &mut attempt else { return Ok(Some(out)) };
        // Only what was tried can be in the answer, so a suggestion that clashed with a bad one stays out.
        let only = |numbers: &[usize]| {
            let others = (1..=good.len()).filter(|number| !numbers.contains(number));
            let others = others.map(|number| (number, String::new())).collect();
            Self::of(good, source, &others)
        };
        let (mut kept, mut bad, mut last) = (Vec::new(), out.left_out, None);
        grow(&mut kept, &mut bad, &out.numbers, &mut |numbers| {
            Ok(match attempt(&only(numbers).edits)? {
                Tried::Good(outcome) => {
                    last = outcome;
                    None
                }
                Tried::Bad(why) => Some(why),
            })
        })?;
        bad.sort();
        let out = Self { left_out: bad, builds: true, measured: last, ..only(&kept) };
        Ok((out.numbers.len() > 1).then_some(out))
    }

    /// Each suggestion declares names that are free in the source as it is, so two of them can take the
    /// same one. The later one gets another here. No text from the source has the name, because it is new.
    fn add(&mut self, one: &Suggestion, used: &dyn Fn(usize, &str) -> bool) {
        let mut edits = one.edits.clone();
        let new: Vec<&Edit> = one.edits.iter().filter(|edit| !self.edits.contains(edit)).collect();
        for (edit, name) in new.into_iter().flat_map(|edit| declared(edit).map(move |n| (edit, n)))
        {
            let place = |name: &str| (edit.file, one.function.clone(), name.to_owned());
            let mut free = name.to_owned();
            let mut count = 1;
            while self.names.contains(&place(&free)) || count > 1 && used(edit.file, &free) {
                count += 1;
                free = format!("{name}{count}");
            }
            for edit in &mut edits {
                edit.text = rename(&edit.text, name, &free);
            }
            self.names.push(place(&free));
        }
        self.edits.extend(edits);
    }
}

#[cfg(test)]
mod tests {
    use super::super::cost::Rule;
    use super::*;

    fn advice(function: &str, range: (usize, usize), text: &str, safety: Safety) -> Advice {
        let edits = vec![Edit { file: 0, range, text: text.into() }];
        let suggestion = Suggestion {
            kind: "repeated-read",
            file: 0,
            line: 1,
            function: function.into(),
            title: String::new(),
            reason: String::new(),
            assumes: String::new(),
            safety,
            rule: Rule::All(Vec::new()),
            edits,
        };
        let saving = PerCall::from([(0, 10)]);
        Advice { suggestion, saving, measured: None, overlaps: Vec::new() }
    }

    /// Without a build.
    fn plain(
        good: &[Advice],
        used: &dyn Fn(usize, &str) -> bool,
        text: &'static str,
    ) -> Option<Together> {
        let text = |_: usize, (from, to): Range| text.get(from..to).unwrap_or_default();
        let source = Source { used, text: &text };
        let none = None::<fn(&[Edit]) -> Result<Tried>>;
        Together::new(good, &source, none).expect("nothing is tried")
    }

    #[test]
    fn an_edit_that_needs_a_removed_variable_is_left_out() {
        let text =
            "let order = self.orders.read(id); f(order.a); let mut new = self.orders.read(id);";
        let at = |part: &str| text.find(part).map(|from| (from, from + part.len())).expect(part);
        let last = text.rfind("self").map(|from| (from, from + 20)).expect("self");
        let uses = advice("f", last, "order", Safety::SameValue);
        let member = advice("f", last, "self.order", Safety::SameValue);
        let removes = advice(
            "f",
            at("let order = self.orders.read(id);"),
            "let order_a = self.orders.entry(id).a.read();",
            Safety::SameValue,
        );
        let mut two = [uses, removes];
        assert!(plain(&two, &|_, _| false, text).is_none());
        two.reverse();
        assert!(plain(&two, &|_, _| false, text).is_none());
        // A member with the same name is something else, and so is a variable of another function.
        two[1] = member;
        assert!(plain(&two, &|_, _| false, text).is_some());
        two[1] = advice("g", last, "order", Safety::SameValue);
        assert!(plain(&two, &|_, _| false, text).is_some());
    }

    #[test]
    fn a_set_that_does_not_build_gets_smaller() -> Result<()> {
        let good: Vec<Advice> = (0..6)
            .map(|at| advice("f", (at * 10, at * 10), &at.to_string(), Safety::GasOnly))
            .collect();
        let source = Source { used: &|_, _| false, text: &|_, _| "" };
        let mut tries = 0;
        let mut attempt = |edits: &[Edit]| {
            tries += 1;
            let has = |text: &str| edits.iter().any(|edit| edit.text == text);
            let bad = has("4") || (has("1") && has("2"));
            Ok(if bad { Tried::Bad("does not build".into()) } else { Tried::Good(None) })
        };
        let found = Together::new(&good, &source, Some(&mut attempt))?.expect("four are left");
        assert_eq!((found.numbers, found.builds), (vec![1, 2, 4, 6], true));
        let why = "does not build together with the others".to_owned();
        assert_eq!(found.left_out, [(3, why.clone()), (5, why)]);
        assert!(tries < 12, "{tries}");
        let none = |_: &[Edit]| Ok(Tried::Bad("tests fail".into()));
        assert!(Together::new(&good, &source, Some(none))?.is_none());
        Ok(())
    }

    #[test]
    fn only_suggestions_that_go_together_are_in_one_patch() {
        let good = [
            advice("f", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
            advice("g", (90, 99), "struct", Safety::Layout),
            advice("g", (0, 5), "x", Safety::GasOnly),
            advice("g", (40, 40), "y", Safety::GasOnly),
        ];
        let found = plain(&good, &|_, _| false, "").expect("two suggestions");
        assert_eq!(found.numbers, [1, 4]);
        assert_eq!(found.saving[&0], 20);
        let why: Vec<(usize, &str)> =
            found.left_out.iter().map(|(number, why)| (*number, why.as_str())).collect();
        assert_eq!(why, [(2, "breaks stored data"), (3, "changes the same text as 1")]);
        assert!(plain(&good[..2], &|_, _| false, "").is_none());
    }

    #[test]
    fn each_name_of_a_pattern_is_new() {
        let text = "let (quotient, remainder) = f(a, 10);\n";
        let mut good = [
            advice("f", (0, 0), text, Safety::SameValue),
            advice("f", (20, 20), text, Safety::SameValue),
        ];
        for (at, range) in [(0, (40, 45)), (1, (60, 65))] {
            let text = "remainder".into();
            good[at].suggestion.edits.push(Edit { file: 0, range, text });
        }
        let texts = |good: &[Advice]| -> Vec<String> {
            let found = plain(good, &|_, _| false, "").expect("two suggestions");
            found.edits.into_iter().map(|edit| edit.text).collect()
        };
        let other = "let (quotient2, remainder2) = f(a, 10);\n";
        assert_eq!(texts(&good), [text, "remainder", other, "remainder2"]);
        // `mut` is no name.
        let good = [("a", 0), ("b", 20)].map(|(name, at)| {
            let text = format!("let mut {name} = self.{name}.read();");
            advice("f", (at, at), &text, Safety::SameValue)
        });
        assert_eq!(texts(&good), ["let mut a = self.a.read();", "let mut b = self.b.read();"]);
    }

    #[test]
    fn two_suggestions_never_declare_one_name() {
        let good = [
            advice("f", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
            advice("f", (20, 20), "let total = f(subtotal, total);\n", Safety::SameValue),
            advice("g", (40, 40), "let total = self.b;\n", Safety::SameValue),
            advice("g", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
        ];
        let found = plain(&good, &|_, name| name == "total2", "").expect("four suggestions");
        let texts: Vec<&str> = found.edits.iter().map(|edit| edit.text.as_str()).collect();
        let expected = [
            "let total = self.a.total.read();\n",
            "let total3 = f(subtotal, total3);\n",
            "let total = self.b;\n",
            // An equal edit is the same declaration.
            "let total = self.a.total.read();\n",
        ];
        assert_eq!(texts, expected);
    }
}
