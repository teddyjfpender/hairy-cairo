//! The edits between two versions of a source file, from the tokens of the pinned parser.
//!
//! A change of comments or white space is no edit. A statement that covers several lines is edited
//! as a whole.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;

use crate::{process, scratch::Scratch};

/// First and last line.
pub(super) type Lines = (u32, u32);

#[derive(Debug, Deserialize)]
pub(super) struct Item {
    pub(super) kind: String,
    pub(super) name: String,
    pub(super) lines: Lines,
    /// Where the declaration begins after its attributes.
    pub(super) start: u32,
    /// The struct or enum of a member.
    #[serde(default)]
    pub(super) parent: Option<String>,
    /// The function of a parameter or a local variable.
    pub(super) scope: Option<Lines>,
}

#[derive(Debug, Deserialize)]
pub(super) struct Choice {
    pub(super) head: Lines,
    pub(super) body: Lines,
}

/// One file as `hc-oracle outline` describes it.
#[derive(Debug, Default, Deserialize)]
pub(super) struct Outline {
    /// Tokens of each line.
    pub(super) code: BTreeMap<u32, Vec<String>>,
    /// Identifiers of each line.
    pub(super) names: BTreeMap<u32, Vec<String>>,
    pub(super) items: Vec<Item>,
    pub(super) choices: Vec<Choice>,
    units: Vec<Lines>,
    pub(super) broken: bool,
}

/// Outlines of the files. A file that is gone has an empty one.
pub(super) fn outlines(paths: &[PathBuf]) -> Result<Vec<Outline>> {
    #[derive(Deserialize)]
    struct Document {
        format: String,
        files: Vec<Outline>,
    }
    let present: Vec<&PathBuf> = paths.iter().filter(|path| path.is_file()).collect();
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let (list, output) = (scratch.path("list.json"), scratch.path("outline.json"));
    std::fs::write(&list, serde_json::to_vec(&present)?)?;
    let run = process::output(
        Command::new(crate::oracle()).arg("outline").arg(&list).arg("-o").arg(&output),
    )
    .context("cannot run hc-oracle (set HC_ORACLE)")?;
    if !run.status.success() {
        bail!("hc-oracle outline: {}", String::from_utf8_lossy(&run.stderr).trim());
    }
    let document: Document = serde_json::from_slice(&std::fs::read(output)?)
        .context("reading the output of hc-oracle")?;
    ensure!(document.format == "hc-meta/outline/v1", "unknown format {}", document.format);
    ensure!(document.files.len() == present.len(), "hc-oracle left out a file");
    let mut files = document.files.into_iter();
    Ok(paths
        .iter()
        .map(
            |path| {
                if path.is_file() { files.next().unwrap_or_default() } else { Outline::default() }
            },
        )
        .collect())
}

/// Lines that belong together in an edit. One side is empty after an insertion or a removal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Edit {
    pub(super) old: Vec<u32>,
    pub(super) new: Vec<u32>,
}

/// Two versions of one file.
#[derive(Debug, Default)]
pub(super) struct Change {
    pub(super) edits: Vec<Edit>,
    /// New line of each old line outside of the edits, and the other way round.
    pub(super) moved: BTreeMap<u32, u32>,
    pub(super) back: BTreeMap<u32, u32>,
    /// The edit of each edited line in the old and in the new version.
    old: BTreeMap<u32, usize>,
    new: BTreeMap<u32, usize>,
}

/// Largest table for the comparison of two files. A larger changed region is one edit.
const CELLS: usize = 1 << 26;

/// Pairs of equal rows in a longest common subsequence.
fn common<T: PartialEq>(old: &[T], new: &[T]) -> Vec<(usize, usize)> {
    let start = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    let end = old[start..]
        .iter()
        .rev()
        .zip(new[start..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (a, b) = (&old[start..old.len() - end], &new[start..new.len() - end]);
    let mut pairs: Vec<_> = (0..start).map(|i| (i, i)).collect();
    if a.len().saturating_mul(b.len()) <= CELLS {
        let width = b.len() + 1;
        let mut best = vec![0u32; (a.len() + 1) * width];
        for i in (0..a.len()).rev() {
            for j in (0..b.len()).rev() {
                best[i * width + j] = if a[i] == b[j] {
                    best[(i + 1) * width + j + 1] + 1
                } else {
                    best[(i + 1) * width + j].max(best[i * width + j + 1])
                };
            }
        }
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            if a[i] == b[j] {
                pairs.push((start + i, start + j));
                i += 1;
                j += 1;
            } else if best[(i + 1) * width + j] >= best[i * width + j + 1] {
                i += 1;
            } else {
                j += 1;
            }
        }
    }
    pairs.extend((0..end).rev().map(|i| (old.len() - 1 - i, new.len() - 1 - i)));
    pairs
}

/// Mark the whole unit around every edited line.
fn widen(units: &[Lines], edited: &mut BTreeMap<u32, bool>) {
    for &(first, last) in units {
        if first != last && edited.range(first..=last).any(|(_, &edited)| edited) {
            edited.range_mut(first..=last).for_each(|(_, edited)| *edited = true);
        }
    }
}

/// New names of local variables that only got another name, by the lines of their function.
///
/// The old and the new function are paired by name. The variables that are only in one of them
/// are paired in order, if there are equally many.
fn renamed(old: &Outline, new: &Outline) -> Vec<(Lines, BTreeMap<String, String>)> {
    let functions = |outline: &Outline| {
        let mut count: BTreeMap<String, usize> = BTreeMap::new();
        let mut found = BTreeMap::new();
        for item in outline.items.iter().filter(|item| item.kind == "function") {
            let number = count.entry(item.name.clone()).or_default();
            found.insert((item.name.clone(), *number), item.lines);
            *number += 1;
        }
        found
    };
    let variables = |outline: &Outline, scope: Lines| -> Vec<String> {
        let mut names = Vec::new();
        for item in outline.items.iter().filter(|item| item.scope == Some(scope)) {
            if item.kind == "let" && !names.contains(&item.name) {
                names.push(item.name.clone());
            }
        }
        names
    };
    let after = functions(new);
    let mut found = Vec::new();
    for (key, scope) in functions(old) {
        let Some(&other) = after.get(&key) else { continue };
        let (a, b) = (variables(old, scope), variables(new, other));
        let gone: Vec<&String> = a.iter().filter(|name| !b.contains(name)).collect();
        let came: Vec<&String> = b.iter().filter(|name| !a.contains(name)).collect();
        if gone.len() == came.len() && !gone.is_empty() {
            found.push((scope, gone.into_iter().cloned().zip(came.into_iter().cloned()).collect()));
        }
    }
    found
}

impl Change {
    pub(super) fn between(old: &Outline, new: &Outline) -> Self {
        let a: Vec<(&u32, &Vec<String>)> = old.code.iter().collect();
        let b: Vec<(&u32, &Vec<String>)> = new.code.iter().collect();
        let renamed = renamed(old, new);
        let before: Vec<Vec<&str>> = a
            .iter()
            .map(|(line, tokens)| {
                let scope = renamed.iter().find(|((first, last), _)| (first..=last).contains(line));
                let new = |token| scope.and_then(|(_, names)| names.get(token)).unwrap_or(token);
                tokens.iter().map(|token| new(token).as_str()).collect()
            })
            .collect();
        let after: Vec<Vec<&str>> =
            b.iter().map(|(_, tokens)| tokens.iter().map(String::as_str).collect()).collect();
        let mut moved: BTreeMap<u32, u32> =
            common(&before, &after).into_iter().map(|(i, j)| (*a[i].0, *b[j].0)).collect();
        loop {
            let kept: Vec<u32> = moved.values().copied().collect();
            let mut left: BTreeMap<u32, bool> =
                old.code.keys().map(|line| (*line, !moved.contains_key(line))).collect();
            let mut right: BTreeMap<u32, bool> =
                new.code.keys().map(|line| (*line, kept.binary_search(line).is_err())).collect();
            widen(&old.units, &mut left);
            widen(&new.units, &mut right);
            let before = moved.len();
            moved.retain(|old, new| !left[old] && !right[new]);
            if moved.len() == before {
                break;
            }
        }
        let edits = edits(old, new, &moved);
        let lines = |side: fn(&Edit) -> &Vec<u32>| {
            let rows = edits.iter().enumerate();
            rows.flat_map(|(i, edit)| side(edit).iter().map(move |&line| (line, i))).collect()
        };
        Self {
            back: moved.iter().map(|(&old, &new)| (new, old)).collect(),
            old: lines(|edit| &edit.old),
            new: lines(|edit| &edit.new),
            moved,
            edits,
        }
    }

    /// The first edit in some lines of the old or the new version.
    pub(super) fn first(&self, (first, last): Lines, old: bool) -> Option<usize> {
        let side = if old { &self.old } else { &self.new };
        side.range(first..=last).next().map(|(_, &edit)| edit)
    }
}

/// The regions between lines that did not change.
fn edits(old: &Outline, new: &Outline, moved: &BTreeMap<u32, u32>) -> Vec<Edit> {
    let mut found = Vec::new();
    let mut edit = Edit::default();
    let mut rest = new.code.keys().copied().peekable();
    let ends = old.code.keys().map(|line| (Some(*line), moved.get(line).copied()));
    for (line, to) in ends.chain([(None, None)]) {
        match (line, to) {
            (Some(line), None) => {
                edit.old.push(line);
                continue;
            }
            (_, Some(to)) => {
                while let Some(line) = rest.next_if(|&line| line < to) {
                    edit.new.push(line);
                }
                rest.next();
            }
            (None, None) => edit.new.extend(rest.by_ref()),
        }
        if edit != Edit::default() {
            found.push(std::mem::take(&mut edit));
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn outline(lines: &[&str], units: &[Lines]) -> Outline {
        let code = lines.iter().enumerate().filter(|(_, line)| !line.is_empty());
        let code = code.map(|(i, line)| {
            let tokens = line.split(' ').map(str::to_owned).collect();
            (u32::try_from(i).unwrap_or(0) + 1, tokens)
        });
        Outline { code: code.collect(), units: units.to_vec(), ..Outline::default() }
    }

    #[test]
    fn finds_edits_and_moved_lines() {
        let old = outline(&["a", "", "b", "c", "d"], &[]);
        let new = outline(&["a", "b", "x", "y", "d", "e"], &[]);
        let change = Change::between(&old, &new);
        assert_eq!(change.moved, BTreeMap::from([(1, 1), (3, 2), (5, 5)]));
        assert_eq!(
            change.edits,
            [Edit { old: vec![4], new: vec![3, 4] }, Edit { old: vec![], new: vec![6] }]
        );
    }

    #[test]
    fn an_edit_covers_the_statement() {
        let old = outline(&["a", "call (", "x", ")", "b"], &[(2, 4)]);
        let new = outline(&["a", "call (", "y", ")", "b"], &[(2, 4)]);
        let change = Change::between(&old, &new);
        assert_eq!(change.edits, [Edit { old: vec![2, 3, 4], new: vec![2, 3, 4] }]);
        assert!(Change::between(&old, &old).edits.is_empty());
    }

    #[test]
    fn another_name_for_a_variable_is_no_edit() {
        let item = |kind: &str, name: &str, scope| Item {
            kind: kind.into(),
            name: name.into(),
            lines: (1, 3),
            start: 1,
            parent: None,
            scope,
        };
        let version = |lines: &[&str], name: &str| {
            let items = vec![item("function", "f", None), item("let", name, Some((1, 3)))];
            Outline { items, ..outline(lines, &[]) }
        };
        let old = version(&["fn f", "let i", "g ( i )", "i"], "i");
        let new = version(&["fn f", "let k", "g ( k )", "i"], "k");
        assert!(Change::between(&old, &new).edits.is_empty());
        let new = version(&["fn f", "let k", "h ( k )", "i"], "k");
        assert_eq!(Change::between(&old, &new).edits, [Edit { old: vec![3], new: vec![3] }]);
    }

    #[test]
    fn a_new_file_is_one_edit() {
        let new = outline(&["a", "b"], &[]);
        let change = Change::between(&Outline::default(), &new);
        assert_eq!(change.edits, [Edit { old: vec![], new: vec![1, 2] }]);
    }
}
