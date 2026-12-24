//! Places in source files, and the chains of places that one Sierra statement comes from.
//!
//! The compiler writes the chain into a class if the project asks for it (see [`setting`]). The
//! places of the core library are left out, so its work counts for the line that called it.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

/// The Scarb profile that built a class: `dev` for `target/dev/app.contract_class.json`.
pub(super) fn profile(class: &Path) -> Option<String> {
    let mut parts = class.parent()?.iter().rev();
    let name = parts.next()?.to_str()?;
    (parts.next()? == "target").then(|| name.to_owned())
}

/// The Scarb setting that puts source places into a class.
pub(super) fn setting(class: &Path) -> String {
    let profile = profile(class).unwrap_or_else(|| "dev".into());
    format!("[profile.{profile}.cairo]\nunstable-add-statements-code-locations-debug-info = true")
}

/// A line of a file. The file is an index into [`Sources::files`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Place {
    pub(super) file: u32,
    /// Lines start at 1.
    pub(super) line: u32,
    /// Only `hc advise` asks for it. Otherwise it is empty, so a place is a line.
    pub(super) span: Span,
}

/// The rest of a place: the first column, and the line and column after the last character.
/// Columns start at 0 and count characters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Span {
    pub(super) column: u32,
    pub(super) end: (u32, u32),
}

/// A chain of places, the outermost first. Index into [`Sources::chains`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Chain(pub(super) u32);

/// The chain without a place.
pub(super) const NOWHERE: Chain = Chain(0);

#[derive(Debug)]
pub(super) struct File {
    /// The name in reports. It is the same in two copies of a project.
    pub(super) name: String,
    pub(super) path: PathBuf,
    /// The file belongs to a downloaded package.
    pub(super) dependency: bool,
}

/// All files and chains of one project directory.
#[derive(Debug)]
pub(super) struct Sources {
    root: PathBuf,
    /// Keep the columns of places.
    pub(super) exact: bool,
    pub(super) files: Vec<File>,
    chains: Vec<Vec<Place>>,
    by_path: HashMap<String, Option<u32>>,
    by_name: BTreeMap<String, u32>,
    by_chain: HashMap<Vec<Place>, Chain>,
    joined: HashMap<(Chain, Chain), Chain>,
    attributes: HashSet<Place>,
    /// See [`Self::packages`].
    packages: BTreeSet<PathBuf>,
}

impl Sources {
    /// `root` must be a canonical path, because the compiler writes canonical paths.
    pub(super) fn new(root: PathBuf) -> Self {
        Self {
            root,
            exact: false,
            files: Vec::new(),
            chains: vec![Vec::new()],
            by_path: HashMap::new(),
            by_name: BTreeMap::new(),
            by_chain: HashMap::from([(Vec::new(), NOWHERE)]),
            joined: HashMap::new(),
            attributes: HashSet::new(),
            packages: BTreeSet::new(),
        }
    }

    pub(super) fn chain(&self, chain: Chain) -> &[Place] {
        &self.chains[chain.0 as usize]
    }

    pub(super) fn intern(&mut self, places: Vec<Place>) -> Chain {
        if let Some(&chain) = self.by_chain.get(&places) {
            return chain;
        }
        let chain = Chain(u32::try_from(self.chains.len()).unwrap_or(u32::MAX));
        self.chains.push(places.clone());
        self.by_chain.insert(places, chain);
        chain
    }

    /// `inner` below `outer`. A place appears once, so a recursive call does not grow the chain.
    pub(super) fn join(&mut self, outer: Chain, inner: Chain) -> Chain {
        if outer == NOWHERE || inner == NOWHERE {
            return if outer == NOWHERE { inner } else { outer };
        }
        if let Some(&chain) = self.joined.get(&(outer, inner)) {
            return chain;
        }
        let mut places = self.chain(outer).to_vec();
        for place in self.chain(inner) {
            if !places.contains(place) {
                places.push(*place);
            }
        }
        let chain = self.intern(places);
        self.joined.insert((outer, inner), chain);
        chain
    }

    /// The file at a path that the compiler wrote, or nothing for the core library.
    pub(super) fn file(&mut self, written: &str) -> Option<u32> {
        if let Some(&known) = self.by_path.get(written) {
            return known;
        }
        // Code from a macro has the path of its file, and the macro in brackets.
        let path = written.split('[').next().unwrap_or(written);
        let file = name(&self.root, Path::new(path)).map(|(name, dependency)| {
            *self.by_name.entry(name.clone()).or_insert_with(|| {
                self.files.push(File { name, path: path.into(), dependency });
                u32::try_from(self.files.len() - 1).unwrap_or(u32::MAX)
            })
        });
        self.by_path.insert(written.to_owned(), file);
        file
    }

    pub(super) fn find(&self, name: &str) -> Option<u32> {
        self.by_name.get(name).copied()
    }

    /// Code from a plugin has the place of an attribute, such as the dispatcher of an interface.
    /// Find these places, so that a report can name the line that uses the code.
    pub(super) fn find_attributes(&mut self) {
        let texts: Vec<String> = self
            .files
            .iter()
            .map(|file| std::fs::read_to_string(&file.path).unwrap_or_default())
            .collect();
        let lines: Vec<Vec<&str>> = texts.iter().map(|text| text.lines().collect()).collect();
        self.attributes = self
            .chains
            .iter()
            .flatten()
            .filter(|place| {
                let line = lines[place.file as usize].get(place.line as usize - 1);
                line.is_some_and(|line| line.trim_start().starts_with("#["))
            })
            .copied()
            .collect();
    }

    /// Position of the place that a report names: the innermost one that is not an attribute.
    pub(super) fn shown(&self, chain: Chain) -> Option<usize> {
        let places = self.chain(chain);
        let inner = places.iter().rposition(|place| !self.attributes.contains(place));
        inner.or(places.len().checked_sub(1))
    }

    /// Where a file of the project would be.
    pub(super) fn path_of(&self, name: &str) -> PathBuf {
        self.root.join(name)
    }

    /// The name of a file of the project in reports.
    pub(super) fn name_of(&self, path: &Path) -> String {
        name(&self.root, path).map_or_else(|| path.display().to_string(), |(name, _)| name)
    }

    /// Directories of the packages whose code the calls used, and of the tested package.
    pub(super) fn packages(&self) -> &BTreeSet<PathBuf> {
        &self.packages
    }

    /// Add every source file of the packages that are in use. A file with only declarations has
    /// no gas, and an edit in it can still be a cause.
    pub(super) fn add_packages(&mut self) -> std::io::Result<()> {
        self.packages.insert(self.root.clone());
        for file in self.files.iter().filter(|file| !file.dependency) {
            let package =
                file.path.ancestors().skip(1).find(|dir| dir.join("Scarb.toml").is_file());
            self.packages.extend(package.map(Path::to_path_buf));
        }
        let mut todo: Vec<PathBuf> = self.packages.iter().cloned().collect();
        while let Some(directory) = todo.pop() {
            let mut entries: Vec<_> =
                std::fs::read_dir(&directory)?.collect::<std::io::Result<_>>()?;
            entries.sort_by_key(std::fs::DirEntry::file_name);
            for entry in entries {
                let (path, name) = (entry.path(), entry.file_name());
                let name = name.to_string_lossy();
                // Links are not followed, so this ends.
                if entry.file_type()?.is_dir() {
                    if name != "target" && !name.starts_with('.') {
                        todo.push(path);
                    }
                } else if name.ends_with(".cairo") {
                    self.file(&path.to_string_lossy());
                }
            }
        }
        Ok(())
    }
}

/// The name of a file in reports. The core library has none.
fn name(root: &Path, path: &Path) -> Option<(String, bool)> {
    let parts: Vec<&str> = path
        .components()
        .filter_map(|part| match part {
            Component::Normal(part) => part.to_str(),
            _ => None,
        })
        .collect();
    if let Ok(inside) = path.strip_prefix(root) {
        return Some((inside.display().to_string(), false));
    }
    let after = |marker: &[&str]| {
        let at = parts.windows(marker.len()).position(|window| window == marker)?;
        Some(&parts[at + marker.len()..])
    };
    if after(&["registry", "std"]).is_some() {
        return None;
    }
    // <index>/<package>-<version>/<file>
    if let Some([_, package, rest @ ..]) = after(&["registry", "src"]) {
        let package = package.rsplit_once('-').map_or(*package, |(name, _)| {
            // A version such as 1.0.0-rc.1 has a dash too.
            name.split_once(|c: char| c.is_ascii_digit())
                .and_then(|(name, _)| name.strip_suffix('-'))
                .unwrap_or(name)
        });
        return Some((format!("{package}:{}", rest.join("/")), true));
    }
    // <repository>-<hash>/<revision>/<file>
    if let Some([repository, _, rest @ ..]) = after(&["git", "checkouts"]) {
        let repository = repository.rsplit_once('-').map_or(*repository, |(name, _)| name);
        return Some((format!("{repository}:{}", rest.join("/")), true));
    }
    let shared = root.components().zip(path.components()).take_while(|(a, b)| a == b).count();
    let mut relative = PathBuf::new();
    for _ in shared..root.components().count() {
        relative.push("..");
    }
    relative.extend(path.components().skip(shared));
    Some((relative.display().to_string(), false))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(path: &str) -> Option<String> {
        name(Path::new("/work/app"), Path::new(path)).map(|(name, _)| name)
    }

    #[test]
    fn names_do_not_depend_on_the_directory() {
        assert_eq!(named("/work/app/src/lib.cairo").as_deref(), Some("src/lib.cairo"));
        assert_eq!(named("/work/math/src/lib.cairo").as_deref(), Some("../math/src/lib.cairo"));
        assert_eq!(
            named("/c/registry/src/index-1/token_a-1.0.0-rc.1/src/a.cairo").as_deref(),
            Some("token_a:src/a.cairo")
        );
        assert_eq!(
            named("/c/registry/git/checkouts/math-12ab/77fe/src/a.cairo").as_deref(),
            Some("math:src/a.cairo")
        );
        assert_eq!(named("/c/registry/std/v2.22.0/core/src/array.cairo"), None);
    }

    #[test]
    fn joins_without_repetition() {
        let mut sources = Sources::new("/work/app".into());
        let file = sources.file("/work/app/src/lib.cairo[macro]").expect("a project file");
        let at = |line| Place { file, line, span: Span::default() };
        let outer = sources.intern(vec![at(1), at(2)]);
        let inner = sources.intern(vec![at(2), at(3)]);
        let joined = sources.join(outer, inner);
        assert_eq!(sources.chain(joined), [at(1), at(2), at(3)]);
        assert_eq!(sources.join(NOWHERE, inner), inner);
        assert_eq!(sources.join(outer, NOWHERE), outer);
        assert_eq!(sources.files[0].path, Path::new("/work/app/src/lib.cairo"));
    }
}
