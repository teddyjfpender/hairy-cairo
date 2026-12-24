//! The cause of a gas change between two versions of a call.
//!
//! Gas on an edited line belongs to that edit. This follows from the source places that the
//! compiler wrote into the class. An unedited line can change too: an edited condition decides if
//! it runs, or it uses a declaration that was edited. Those causes are estimated, and they say so.

use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;

use anyhow::Result;

use super::edits::{Change, Lines, Outline, outlines};
use super::names::Names;
use super::source::{Place, Sources};
use super::walk::{Gas, Kind};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Basis {
    /// The gas is on the edited lines.
    Edited,
    /// The line did not change, and an edited condition decides about it.
    Condition,
    /// The line did not change, and it uses a name whose declaration was edited.
    Name,
    /// The line did not change. It chooses between branches, and one of them was edited.
    Branches,
    /// The line did not change, and it calls a contract that now costs another amount.
    Called,
    Unknown,
}

impl Basis {
    pub(super) fn text(self) -> &'static str {
        match self {
            Self::Edited => "measured: on the edited lines",
            Self::Condition => "estimated: an edited condition decides about this line",
            Self::Name => "estimated by name: this line uses an edited declaration",
            Self::Branches => "estimated: this line chooses between branches with an edit",
            Self::Called => "measured: the called contract costs another amount",
            Self::Unknown => "unknown",
        }
    }
}

/// An edit: the file, and its number in that file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct EditId {
    pub(super) file: usize,
    pub(super) edit: usize,
}

/// Why some gas changed, and on which line. The line belongs to the new version if it is there.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Cause {
    pub(super) basis: Basis,
    pub(super) edit: Option<EditId>,
    /// The edited declaration, or the entry points of the called contract.
    pub(super) name: Option<String>,
    /// What the line uses, if that is not the edited declaration but depends on it.
    pub(super) uses: Option<String>,
    /// The unedited line that changed.
    pub(super) line: Option<(usize, u32)>,
}

/// A file with its two versions.
#[derive(Debug)]
pub(super) struct Pair {
    pub(super) name: String,
    pub(super) old: Outline,
    pub(super) new: Outline,
    pub(super) change: Change,
}

/// All edits between two projects.
#[derive(Debug)]
pub(super) struct Edits {
    pub(super) files: Vec<Pair>,
    names: Names,
    old: Vec<usize>,
    new: Vec<usize>,
}

/// A frame of a chain in the terms of the new version.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Frame {
    Edit(EditId),
    /// The file and its new line.
    Line(usize, u32),
}

impl Edits {
    pub(super) fn between(old: &Sources, new: &Sources) -> Result<Self> {
        let mut names: Vec<&String> =
            old.files.iter().chain(&new.files).map(|file| &file.name).collect();
        names.sort();
        names.dedup();
        let index: HashMap<&String, usize> =
            names.iter().enumerate().map(|(i, name)| (*name, i)).collect();
        // A file can have no gas in one version, and still be there.
        let paths = |one: &Sources, other: &Sources| -> Vec<PathBuf> {
            names
                .iter()
                .map(|name| match (one.find(name), other.find(name)) {
                    (Some(at), _) => one.files[at as usize].path.clone(),
                    (None, Some(_)) => one.path_of(name),
                    (None, None) => PathBuf::new(),
                })
                .collect()
        };
        let (left, right) = (paths(old, new), paths(new, old));
        let differ: Vec<bool> = left
            .iter()
            .zip(&right)
            .map(|(a, b)| a != b && std::fs::read(a).ok() != std::fs::read(b).ok())
            .collect();
        // An equal file of the project can use a name that was edited. An equal dependency cannot.
        let inside = |sources: &Sources, name: &str| {
            sources.find(name).is_some_and(|at| !sources.files[at as usize].dependency)
        };
        let wanted: Vec<bool> = names
            .iter()
            .zip(&differ)
            .map(|(name, differ)| *differ || inside(old, name) || inside(new, name))
            .collect();
        let chosen = |paths: &[PathBuf]| -> Vec<PathBuf> {
            paths.iter().zip(&wanted).filter(|(_, w)| **w).map(|(path, _)| path.clone()).collect()
        };
        let mut before = outlines(&chosen(&left))?.into_iter();
        let mut after = outlines(&chosen(&right))?.into_iter();
        let mut files = Vec::new();
        for (name, wanted) in names.iter().zip(&wanted) {
            // Without an outline each line maps to itself.
            let (old, new) = if *wanted {
                (before.next().unwrap_or_default(), after.next().unwrap_or_default())
            } else {
                (Outline::default(), Outline::default())
            };
            let change = Change::between(&old, &new);
            files.push(Pair { name: (*name).clone(), old, new, change });
        }
        let place = |sources: &Sources| sources.files.iter().map(|f| index[&f.name]).collect();
        let names = Names::between(&files);
        Ok(Self { names, old: place(old), new: place(new), files })
    }

    pub(super) fn broken(&self) -> Vec<&str> {
        let broken = self.files.iter().filter(|pair| pair.old.broken || pair.new.broken);
        broken.map(|pair| pair.name.as_str()).collect()
    }

    /// The first edit in some lines.
    fn edit_in(&self, file: usize, lines: Lines, old: bool) -> Option<EditId> {
        self.files[file].change.first(lines, old).map(|edit| EditId { file, edit })
    }

    fn frame(&self, place: Place, old: bool) -> Frame {
        let file = if old { self.old[place.file as usize] } else { self.new[place.file as usize] };
        if let Some(edit) = self.edit_in(file, (place.line, place.line), old) {
            return Frame::Edit(edit);
        }
        let moved = &self.files[file].change.moved;
        let line = if old { moved.get(&place.line).copied() } else { None };
        Frame::Line(file, line.unwrap_or(place.line))
    }

    /// Add up the change by cause. The sum is exactly the change of the call.
    pub(super) fn causes(
        &self,
        (old, before): (&Sources, &Gas),
        (new, after): (&Sources, &Gas),
    ) -> BTreeMap<Cause, BTreeMap<Kind, i64>> {
        let mut changes: BTreeMap<(Vec<Frame>, usize, Kind), i64> = BTreeMap::new();
        for (sources, gas, sign, is_old) in [(old, before, -1, true), (new, after, 1, false)] {
            for (&(chain, kind), &amount) in gas {
                let mut frames: Vec<Frame> =
                    sources.chain(chain).iter().map(|&at| self.frame(at, is_old)).collect();
                // The innermost edit takes the gas of all that it calls.
                if let Some(at) = frames.iter().rposition(|f| matches!(f, Frame::Edit(_))) {
                    frames = vec![frames[at]];
                }
                let shown = sources.shown(chain).unwrap_or(0).min(frames.len().saturating_sub(1));
                *changes.entry((frames, shown, kind)).or_default() += sign * amount;
            }
        }
        let mut causes: BTreeMap<Cause, BTreeMap<Kind, i64>> = BTreeMap::new();
        for ((frames, shown, kind), amount) in changes {
            if amount != 0 {
                let cause = self.explain(&frames, shown, kind);
                *causes.entry(cause).or_default().entry(kind).or_default() += amount;
            }
        }
        causes
    }

    fn explain(&self, frames: &[Frame], shown: usize, kind: Kind) -> Cause {
        let line = match frames.get(shown) {
            Some(&Frame::Edit(edit)) => {
                let edit = Some(edit);
                return Cause { basis: Basis::Edited, edit, name: None, uses: None, line: None };
            }
            Some(&Frame::Line(file, line)) => Some((file, line)),
            None => None,
        };
        if kind == Kind::Calls {
            return Cause { basis: Basis::Called, edit: None, name: None, uses: None, line };
        }
        for frame in frames.iter().rev() {
            let &Frame::Line(file, at) = frame else { continue };
            if let Some(edit) = self.condition(file, at) {
                return Cause {
                    basis: Basis::Condition,
                    edit: Some(edit),
                    name: None,
                    uses: None,
                    line,
                };
            }
        }
        for frame in frames.iter().rev() {
            let &Frame::Line(file, at) = frame else { continue };
            if let Some(found) = self.names.find(&self.files, file, at) {
                let (edit, name) = (Some(found.edit), Some(found.name));
                return Cause { basis: Basis::Name, edit, name, uses: found.uses, line };
            }
        }
        // A branch can pay for the edited lines of the other branch on the line of the condition.
        if let Some(edit) = line.and_then(|(file, at)| self.branches(file, at)) {
            return Cause {
                basis: Basis::Branches,
                edit: Some(edit),
                name: None,
                uses: None,
                line,
            };
        }
        Cause { basis: Basis::Unknown, edit: None, name: None, uses: None, line }
    }

    /// The first edit in the branches of a choice that this line makes.
    fn branches(&self, file: usize, line: u32) -> Option<EditId> {
        let choices = &self.files[file].new.choices;
        choices
            .iter()
            .filter(|choice| (choice.head.0..=choice.head.1).contains(&line))
            .find_map(|choice| self.edit_in(file, choice.body, false))
    }

    /// The edited head of the closest choice around a line.
    fn condition(&self, file: usize, line: u32) -> Option<EditId> {
        let pair = &self.files[file];
        let back = pair.change.back.get(&line).copied();
        let sides = [(&pair.new, Some(line), false), (&pair.old, back, true)];
        sides
            .into_iter()
            .filter_map(|(outline, line, old)| Some((outline, line?, old)))
            .flat_map(|(outline, line, old)| {
                let around = outline.choices.iter().filter(move |choice| {
                    (choice.body.0..=choice.body.1).contains(&line)
                        && !(choice.head.0..=choice.head.1).contains(&line)
                });
                around.filter_map(move |choice| {
                    let edit = self.edit_in(file, choice.head, old)?;
                    Some((choice.body.1 - choice.body.0, edit))
                })
            })
            .min()
            .map(|(_, edit)| edit)
    }
}
