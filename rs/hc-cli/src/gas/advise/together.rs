//! One patch for all suggestions that go together.
//!
//! Each suggestion has a patch for the source as it is. After one of them, the lines around another
//! can differ, so the patches do not apply one after the other. Here their edits are put into one.

use super::Advice;
use super::cost::PerCall;
use super::measure::Outcome;
use super::patch;
use super::suggest::{Edit, Safety, Suggestion};

pub(super) struct Together {
    /// Numbers of the suggestions in the patch.
    pub(super) numbers: Vec<usize>,
    /// The other suggestions, and why they are not in it.
    pub(super) left_out: Vec<(usize, String)>,
    pub(super) edits: Vec<Edit>,
    pub(super) saving: PerCall,
    pub(super) measured: Option<Outcome>,
    /// The new variables so far, with their file and function.
    names: Vec<(usize, String, String)>,
}

/// The variables that an edit declares: `let x = ...`, `let x: T = ...` or `let (x, y) = ...`.
fn declared(edit: &Edit) -> impl Iterator<Item = &str> {
    let pattern = edit.text.strip_prefix("let ").and_then(|text| text.split(['=', ':']).next());
    pattern.unwrap_or_default().split(|c| !is_part(c)).filter(|name| !name.is_empty())
}

fn is_part(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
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
    /// of its own, so it is never part of this one. `used` tells whether a file has a name.
    pub(super) fn new(good: &[Advice], used: impl Fn(usize, &str) -> bool) -> Option<Self> {
        let mut out = Self {
            numbers: Vec::new(),
            left_out: Vec::new(),
            edits: Vec::new(),
            saving: PerCall::new(),
            measured: None,
            names: Vec::new(),
        };
        for (at, advice) in good.iter().enumerate() {
            let one = &advice.suggestion;
            let clash =
                |&&number: &&usize| patch::overlap(&good[number - 1].suggestion.edits, &one.edits);
            let why = if one.safety == Safety::Layout {
                Some("breaks stored data".to_owned())
            } else {
                out.numbers
                    .iter()
                    .find(clash)
                    .map(|other| format!("changes the same text as {other}"))
            };
            if let Some(why) = why {
                out.left_out.push((at + 1, why));
                continue;
            }
            out.numbers.push(at + 1);
            out.add(one, &used);
            for (&call, gas) in &advice.saving {
                *out.saving.entry(call).or_default() += gas;
            }
        }
        (out.numbers.len() > 1).then_some(out)
    }

    /// Each suggestion declares names that are free in the source as it is, so two of them can take the
    /// same one. The later one gets another here. No text from the source has the name, because it is new.
    fn add(&mut self, one: &Suggestion, used: &impl Fn(usize, &str) -> bool) {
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

    #[test]
    fn only_suggestions_that_go_together_are_in_one_patch() {
        let good = [
            advice("f", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
            advice("g", (90, 99), "struct", Safety::Layout),
            advice("g", (0, 5), "x", Safety::GasOnly),
            advice("g", (40, 40), "y", Safety::GasOnly),
        ];
        let found = Together::new(&good, |_, _| false).expect("two suggestions");
        assert_eq!(found.numbers, [1, 4]);
        assert_eq!(found.saving[&0], 20);
        let why: Vec<(usize, &str)> =
            found.left_out.iter().map(|(number, why)| (*number, why.as_str())).collect();
        assert_eq!(why, [(2, "breaks stored data"), (3, "changes the same text as 1")]);
        assert!(Together::new(&good[..2], |_, _| false).is_none());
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
        let found = Together::new(&good, |_, _| false).expect("two suggestions");
        let texts: Vec<&str> = found.edits.iter().map(|edit| edit.text.as_str()).collect();
        let other = "let (quotient2, remainder2) = f(a, 10);\n";
        assert_eq!(texts, [text, "remainder", other, "remainder2"]);
    }

    #[test]
    fn two_suggestions_never_declare_one_name() {
        let good = [
            advice("f", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
            advice("f", (20, 20), "let total = f(subtotal, total);\n", Safety::SameValue),
            advice("g", (40, 40), "let total = self.b;\n", Safety::SameValue),
            advice("g", (0, 0), "let total = self.a.total.read();\n", Safety::SameValue),
        ];
        let found = Together::new(&good, |_, name| name == "total2").expect("four suggestions");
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
