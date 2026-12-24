//! Which edited declaration a line uses.
//!
//! The names come from the text, without the type checker of the compiler. Equal names can mean
//! different things: a parameter can have the name of a field, and every contract has a `Storage`.
//! So a name counts only where the text around it fits, and in doubt it does not count.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::cause::{EditId, Pair};
use super::edits::{Item, Lines, Outline};

/// How a declared name is used.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Sort {
    /// A parameter or a variable: `name`.
    Local,
    /// A field or a variant: `.name`, `name:` or `Type::name`.
    Member,
    /// `name(..)`, `.name(..)` or `Trait::name(..)`.
    Function,
    /// A type, a constant, an impl or a trait.
    Other,
}

impl Sort {
    fn of(kind: &str) -> Option<Self> {
        match kind {
            "let" | "param" => Some(Self::Local),
            "member" => Some(Self::Member),
            "function" => Some(Self::Function),
            // An edit in a module says nothing about its other parts.
            "module" => None,
            _ => Some(Self::Other),
        }
    }
}

/// Where a declaration is.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Home {
    file: usize,
    /// The module around it, or the name of the file.
    module: String,
    /// Lines of that module, if it is a part of the file.
    lines: Option<Lines>,
    /// The struct or enum of a member.
    parent: Option<String>,
}

/// A declaration that was edited, or that depends on one.
#[derive(Clone, Debug)]
struct Declared {
    edit: EditId,
    /// Name of the declaration that was edited.
    origin: String,
    sort: Sort,
    home: Home,
    /// Lines of the function around a parameter or a variable.
    scope: Option<Lines>,
    /// The lines here belong to the old version.
    old: bool,
    /// How many declarations lead from this one to the edited one.
    steps: usize,
}

/// A name in the text, with what stands before it.
struct Mention<'a> {
    name: &'a str,
    before: Before<'a>,
    /// A colon follows.
    field: bool,
}

#[derive(PartialEq, Eq)]
enum Before<'a> {
    Dot,
    Path(&'a str),
    Other,
}

/// What the text says about the use of an edited declaration.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Found {
    /// A local name hides all others, then the shortest way counts, and then the same file.
    rank: (bool, usize, bool),
    pub(super) edit: EditId,
    /// The edited declaration.
    pub(super) name: String,
    /// The name on the line, if it is another one.
    pub(super) uses: Option<String>,
}

/// Edited declarations of two versions, with all that depends on them.
#[derive(Debug, Default)]
pub(super) struct Names {
    declared: HashMap<String, Vec<Declared>>,
    /// The places that declare a name.
    homes: HashMap<String, BTreeSet<Address>>,
}

/// Where a name is declared: how it is used, the file, the module and the struct or enum.
type Address = (Sort, usize, String, Option<String>);

fn holds((first, last): Lines, line: Option<u32>) -> bool {
    line.is_some_and(|line| (first..=last).contains(&line))
}

fn mentions(outline: &Outline, line: u32) -> impl Iterator<Item = Mention<'_>> {
    let tokens = outline.code.get(&line).map_or(&[][..], Vec::as_slice);
    let names = outline.names.get(&line).map_or(&[][..], Vec::as_slice);
    tokens.iter().enumerate().filter(|(_, token)| names.contains(token)).map(move |(at, name)| {
        let back = |by: usize| at.checked_sub(by).map(|at| tokens[at].as_str());
        let before = match back(1) {
            Some(".") => Before::Dot,
            Some("::") => Before::Path(back(2).unwrap_or_default()),
            _ => Before::Other,
        };
        let field = tokens.get(at + 1).is_some_and(|next| next == ":");
        Mention { name, before, field }
    })
}

fn home(file: usize, pair: &Pair, outline: &Outline, item: &Item) -> Home {
    let around = |module: &&Item| {
        module.kind == "module" && module.lines.0 <= item.lines.0 && item.lines.1 <= module.lines.1
    };
    let module =
        outline.items.iter().filter(around).min_by_key(|module| module.lines.1 - module.lines.0);
    let name = pair.name.rsplit(['/', ':']).next().unwrap_or(&pair.name);
    Home {
        file,
        module: module.map_or_else(|| name.trim_end_matches(".cairo").into(), |m| m.name.clone()),
        lines: module.map(|module| module.lines),
        parent: item.parent.clone(),
    }
}

/// All declarations of both versions, and whether they belong to the old one.
fn items(files: &[Pair]) -> impl Iterator<Item = (usize, &Pair, &Outline, &Item, bool)> {
    files.iter().enumerate().flat_map(|(file, pair)| {
        [(&pair.old, true), (&pair.new, false)].into_iter().flat_map(move |(outline, old)| {
            outline.items.iter().map(move |item| (file, pair, outline, item, old))
        })
    })
}

impl Names {
    pub(super) fn between(files: &[Pair]) -> Self {
        let mut names = Self::default();
        for (file, pair, outline, item, _) in items(files) {
            if let Some(sort) = Sort::of(&item.kind).filter(|sort| *sort != Sort::Local) {
                // A trait and its implementation have functions of the same name.
                let home = home(file, pair, outline, item);
                let module = if sort == Sort::Function { String::new() } else { home.module };
                let homes = names.homes.entry(item.name.clone()).or_default();
                homes.insert((sort, file, module, home.parent));
            }
        }
        let mut open = Vec::new();
        for (file, pair, outline, item, old) in items(files) {
            let Some(sort) = Sort::of(&item.kind) else { continue };
            // An edit in the body of a function has its own gas. Its attributes and its signature
            // change how the compiler treats every call.
            let lines = match item.kind.as_str() {
                "function" | "impl" | "trait" => (item.lines.0, item.start),
                _ => item.lines,
            };
            if let Some(edit) = pair.change.first(lines, old) {
                let row = Declared {
                    edit: EditId { file, edit },
                    origin: item.name.clone(),
                    sort,
                    home: home(file, pair, outline, item),
                    scope: item.scope,
                    old,
                    steps: 0,
                };
                open.push((item.name.clone(), row));
            }
        }
        names.follow(files, open);
        names
    }

    /// A field of an edited type changes too, and so do the other fields and a variable of the type.
    fn follow(&mut self, files: &[Pair], mut open: Vec<(String, Declared)>) {
        let types = ["struct", "enum", "member", "type", "const"];
        let mut seen: HashSet<(String, Home, bool)> = HashSet::new();
        while !open.is_empty() {
            for (name, row) in std::mem::take(&mut open) {
                let key = (name.clone(), row.home.clone(), row.old);
                if row.scope.is_some() || seen.insert(key) {
                    self.declared.entry(name).or_default().push(row);
                }
            }
            for (file, pair, outline, item, old) in items(files) {
                if !types.contains(&item.kind.as_str()) {
                    continue;
                }
                let home = home(file, pair, outline, item);
                if seen.contains(&(item.name.clone(), home.clone(), old)) {
                    continue;
                }
                let parent = item.parent.as_ref().and_then(|parent| {
                    let rows = self.declared.get(parent)?.iter();
                    let mut rows = rows.filter(|row| {
                        row.old == old
                            && row.sort == Sort::Other
                            && (row.home.file, &row.home.module) == (file, &home.module)
                    });
                    rows.next().map(|row| (row.edit, row.origin.clone(), row.steps))
                });
                if let Some((edit, origin, steps)) =
                    parent.or_else(|| self.used(file, pair, item, old))
                {
                    let sort = Sort::of(&item.kind).unwrap_or(Sort::Other);
                    let row =
                        Declared { edit, origin, sort, home, scope: None, old, steps: steps + 1 };
                    open.push((item.name.clone(), row));
                }
            }
        }
        // Variables come after all types, and one variable does not affect the next one.
        let mut variables = Vec::new();
        for (file, pair, outline, item, old) in items(files) {
            if Sort::of(&item.kind) != Some(Sort::Local) {
                continue;
            }
            if let Some((edit, origin, steps)) = self.used(file, pair, item, old) {
                let home = home(file, pair, outline, item);
                let (sort, scope, steps) = (Sort::Local, item.scope, steps + 1);
                let row = Declared { edit, origin, sort, home, scope, old, steps };
                variables.push((item.name.clone(), row));
            }
        }
        for (name, row) in variables {
            self.declared.entry(name).or_default().push(row);
        }
    }

    /// The edited declaration that the text of another declaration uses.
    fn used(
        &self,
        file: usize,
        pair: &Pair,
        item: &Item,
        old: bool,
    ) -> Option<(EditId, String, usize)> {
        let (outline, other) =
            if old { (&pair.old, &pair.change.moved) } else { (&pair.new, &pair.change.back) };
        let lines = (item.lines.0..=item.lines.1).flat_map(|line| {
            let there = other.get(&line).copied();
            let at = if old { (Some(line), there) } else { (there, Some(line)) };
            mentions(outline, line).map(move |mention| (mention, at))
        });
        lines
            .filter(|(mention, _)| mention.name != item.name)
            .flat_map(|(mention, at)| {
                let rows = self.declared.get(mention.name).into_iter().flatten();
                rows.filter(move |row| row.scope.is_none() && self.means(&mention, row, file, at))
            })
            .min_by_key(|row| (row.edit.file != file, row.steps, row.edit))
            .map(|row| (row.edit, row.origin.clone(), row.steps))
    }

    /// Can this name mean that declaration? `at` has the line in the old and in the new version.
    fn means(
        &self,
        mention: &Mention<'_>,
        row: &Declared,
        file: usize,
        at: (Option<u32>, Option<u32>),
    ) -> bool {
        let line = if row.old { at.0 } else { at.1 };
        let near = row.home.file == file;
        if let Some(scope) = row.scope {
            return near && mention.before == Before::Other && holds(scope, line);
        }
        let homes = || self.homes.get(mention.name).into_iter().flatten();
        let only = homes().filter(|(sort, ..)| *sort == row.sort).count() == 1;
        let close = only || near && row.home.lines.is_none_or(|lines| holds(lines, line));
        match (&mention.before, row.sort) {
            (Before::Path("self" | "super" | "crate" | "Self"), _) => close,
            (Before::Path(from), Sort::Member) => row.home.parent.as_deref() == Some(*from),
            (Before::Path(from), sort) => {
                *from == row.home.module || sort == Sort::Function && only
            }
            (Before::Dot, Sort::Other) => false,
            (Before::Other, Sort::Member) => close && mention.field,
            _ => close,
        }
    }

    /// The edited declaration that a line of the new version uses.
    pub(super) fn find(&self, files: &[Pair], file: usize, line: u32) -> Option<Found> {
        let pair = &files[file];
        let at = (pair.change.back.get(&line).copied(), Some(line));
        let locals = |name: &str| {
            let mut items = pair.new.items.iter();
            items.any(|item| {
                item.name == name && item.scope.is_some_and(|scope| holds(scope, Some(line)))
            })
        };
        let found = mentions(&pair.new, line).flat_map(|mention| {
            let hidden = mention.before == Before::Other && locals(mention.name);
            let rows = self.declared.get(mention.name).into_iter().flatten();
            let rows = rows.filter(|row| !hidden || row.scope.is_some());
            let rows = rows.filter(|row| self.means(&mention, row, file, at));
            rows.map(|row| Found {
                rank: (row.scope.is_none(), row.steps, row.edit.file != file),
                edit: row.edit,
                name: row.origin.clone(),
                uses: (row.origin != mention.name).then(|| mention.name.to_owned()),
            })
            .collect::<Vec<_>>()
        });
        found.min()
    }
}
