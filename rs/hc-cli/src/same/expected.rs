//! Changes that the author of a new version means to make.
//!
//! A pull request that changes behaviour on purpose must not turn the check off. So a file names the
//! entry points that may change, and the exit code tells about all others. The answers of the
//! report stay as they are.

use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

/// The answers that a line can name.
const ANSWERS: [&str; 3] = ["different", "not decided", "no counterpart"];

/// One line: `Contract.entry_point`, or `Contract` for a class that only one version has.
#[derive(Debug, PartialEq, Eq)]
struct Line {
    number: usize,
    text: String,
    class: String,
    entry: Option<String>,
    /// Accept only this answer.
    only: Option<&'static str>,
}

/// The lines of the file.
#[derive(Debug)]
pub(super) struct Expected {
    file: String,
    lines: Vec<Line>,
}

/// An entry point or a class that is not the same.
#[derive(Clone)]
struct Change<'a> {
    class: &'a str,
    entry: Option<&'a Value>,
    result: &'a str,
}

fn line(number: usize, text: &str) -> Result<Option<Line>> {
    let text = text.split('#').next().unwrap_or_default().trim();
    if text.is_empty() {
        return Ok(None);
    }
    let (name, answer) = match text.split_once('=') {
        Some((name, answer)) => (name.trim(), Some(answer.trim())),
        None => (text, None),
    };
    let only = answer.map(|answer| {
        ANSWERS.into_iter().find(|known| *known == answer).with_context(|| {
            format!(
                "`{answer}` is no answer. Write {}, or nothing for all of them",
                ANSWERS.join(", ")
            )
        })
    });
    let (class, entry) = match name.split_once('.') {
        Some((class, entry)) => (class, Some(entry)),
        None => (name, None),
    };
    let word =
        |name: &str| !name.is_empty() && !name.contains(|c: char| c.is_whitespace() || c == '.');
    ensure!(
        word(class) && entry.is_none_or(word),
        "`{name}` is no name. Write Contract.entry_point, or Contract for a class that only one version has"
    );
    Ok(Some(Line {
        number,
        text: text.to_owned(),
        class: class.to_owned(),
        entry: entry.map(str::to_owned),
        only: only.transpose()?,
    }))
}

impl Line {
    /// The file name of a class starts with the package: `app_Vault`.
    fn is_class(&self, name: &str) -> bool {
        name == self.class
            || name.strip_suffix(self.class.as_str()).is_some_and(|package| package.ends_with('_'))
    }

    /// The class that this line means. A full name comes before the end of another one.
    fn class_in<'a>(&self, classes: &[&'a str]) -> Result<Option<&'a str>> {
        let fits: Vec<&str> = classes.iter().copied().filter(|name| self.is_class(name)).collect();
        if let Some(full) = fits.iter().find(|name| **name == self.class) {
            return Ok(Some(full));
        }
        ensure!(
            fits.len() < 2,
            "`{}` can be {}. Write the full name",
            self.class,
            fits.join(" or ")
        );
        Ok(fits.first().copied())
    }

    /// Does this line, which means `class`, expect the change?
    fn accepts(&self, class: Option<&str>, change: &Change<'_>) -> bool {
        class == Some(change.class)
            && self.only.is_none_or(|only| only == change.result)
            && match (&self.entry, change.entry) {
                (None, None) => true,
                (Some(name), Some(row)) => row["name"] == **name || row["selector"] == **name,
                _ => false,
            }
    }
}

impl Expected {
    pub(super) fn read(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let lines = text.lines().enumerate().filter_map(|(at, text)| {
            let place = || format!("{}:{}", path.display(), at + 1);
            line(at + 1, text).with_context(place).transpose()
        });
        Ok(Self { file: path.display().to_string(), lines: lines.collect::<Result<_>>()? })
    }

    /// Compare the list with the answers. If the report has only some entry points, `all` is false, and
    /// a line for another one is not called unused.
    pub(super) fn judge(&self, classes: &[Value], all: bool) -> Result<Value> {
        let names: Vec<&str> = classes.iter().filter_map(|class| class["name"].as_str()).collect();
        let means = self.lines.iter().map(|line| {
            line.class_in(&names).with_context(|| format!("{}:{}", self.file, line.number))
        });
        let means = means.collect::<Result<Vec<_>>>()?;
        let mut used = vec![false; self.lines.len()];
        let (mut accepted, mut unexpected) = (Vec::new(), Vec::new());
        for change in changes(classes) {
            let mut row = json!({
                "class": change.class, "result": change.result,
                "name": change.entry.map(|row| &row["name"]),
                "kind": change.entry.map(|row| &row["kind"]),
                "selector": change.entry.map(|row| &row["selector"]),
            });
            let lines: Vec<usize> = (0..self.lines.len())
                .filter(|&at| self.lines[at].accepts(means[at], &change))
                .collect();
            if let Some(&first) = lines.first() {
                row["line"] = json!(self.lines[first].number);
                accepted.push(row);
            } else {
                unexpected.push(row);
            }
            for at in lines {
                used[at] = true;
            }
        }
        let unused = self.lines.iter().zip(used).filter(|(_, used)| all && !used);
        let unused: Vec<Value> =
            unused.map(|(line, _)| json!({ "line": line.number, "text": line.text })).collect();
        Ok(json!({
            "file": self.file, "accepted": accepted, "unexpected": unexpected, "unused": unused,
        }))
    }
}

/// Everything that is not the same, also an answer that this list does not know. A class that only one
/// version has counts once.
fn changes(classes: &[Value]) -> Vec<Change<'_>> {
    let mut found = Vec::new();
    for class in classes {
        let name = class["name"].as_str().unwrap_or_default();
        if class["result"] == "no counterpart" {
            found.push(Change { class: name, entry: None, result: "no counterpart" });
            continue;
        }
        if super::is_empty(class) {
            found.push(Change { class: name, entry: None, result: "not decided" });
        }
        for row in class["entry_points"].as_array().into_iter().flatten() {
            if row["result"] != "same" {
                let result = row["result"].as_str().unwrap_or("no answer");
                found.push(Change { class: name, entry: Some(row), result });
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::{Expected, line};
    use serde_json::{Value, json};

    fn list(text: &str) -> Expected {
        let lines = text.lines().enumerate().filter_map(|(at, text)| line(at + 1, text).unwrap());
        Expected { file: "list".into(), lines: lines.collect() }
    }

    fn classes() -> Vec<Value> {
        let row =
            |name: &str, result: &str| json!({ "name": name, "selector": "0x1", "result": result });
        vec![
            json!({ "name": "app_Vault", "result": "different", "entry_points": [
                row("pay", "different"), row("sum", "not decided"), row("limit", "same")] }),
            json!({ "name": "app_Old", "result": "no counterpart", "entry_points": [] }),
        ]
    }

    fn names(judged: &Value, key: &str) -> Vec<String> {
        let rows = judged[key].as_array().unwrap().iter();
        rows.map(|row| row["name"].as_str().or(row["class"].as_str()).unwrap().to_owned()).collect()
    }

    #[test]
    fn a_line_accepts_what_it_names_and_nothing_else() {
        let judged =
            list("# why\nVault.pay\nVault.sum = different # not this\nOld").judge(&classes(), true);
        let judged = judged.unwrap();
        assert_eq!(names(&judged, "accepted"), ["pay", "app_Old"]);
        assert_eq!(names(&judged, "unexpected"), ["sum"]);
        assert_eq!(judged["unused"], json!([{ "line": 3, "text": "Vault.sum = different" }]));
        let judged =
            list("app_Vault.sum = not decided\nault.pay\nVault").judge(&classes(), true).unwrap();
        assert_eq!(names(&judged, "accepted"), ["sum"]);
        assert_eq!(names(&judged, "unexpected"), ["pay", "app_Old"]);
    }

    #[test]
    fn a_line_that_says_nothing_clear_is_refused() {
        for text in ["Vault.pay = same", "Vault.", "a.b.c", ".pay", "Vault pay", "= different"] {
            assert!(line(1, text).is_err(), "{text}");
        }
        let two = [json!({ "name": "a_Vault" }), json!({ "name": "b_Vault" })];
        assert!(list("Vault.pay").judge(&two, true).is_err());
        assert!(list("a_Vault.pay").judge(&two, true).is_ok());
    }

    #[test]
    fn a_full_name_does_not_cover_a_class_with_the_same_end() {
        let class = |name: &str| {
            json!({ "name": name, "result": "different", "entry_points": [
                { "name": "pay", "selector": "0x1", "kind": "external", "result": "different" }] })
        };
        let judged = list("Vault.pay").judge(&[class("Vault"), class("app_Vault")], true).unwrap();
        assert_eq!(judged["accepted"][0]["class"], "Vault");
        assert_eq!(judged["unexpected"][0]["class"], "app_Vault");
    }

    #[test]
    fn an_answer_that_nobody_knows_is_not_expected() {
        let class = json!({ "name": "Vault", "result": "?", "entry_points": [
            { "name": "pay", "selector": "0x1", "kind": "external", "result": "?" }] });
        let judged = list("Vault.sum").judge(std::slice::from_ref(&class), false).unwrap();
        assert_eq!(judged["unexpected"][0]["result"], "?");
        assert_eq!(judged["unused"], json!([]));
        assert_eq!(list("Vault.sum").judge(&[class], true).unwrap()["unused"][0]["line"], 1);
    }
}
