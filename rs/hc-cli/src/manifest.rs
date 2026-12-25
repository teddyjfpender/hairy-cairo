//! What a `Scarb.toml` says about other packages on this disk.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use toml::{Table, Value};

const NAME: &str = "Scarb.toml";

#[derive(Debug)]
pub(crate) struct Manifest {
    directory: PathBuf,
    table: Table,
}

fn table<'a>(table: &'a Table, name: &str) -> Option<&'a Table> {
    table.get(name).and_then(Value::as_table)
}

/// The string at `path` in this value and in all values inside of it.
fn named<'a>(value: &'a Value, found: &mut Vec<&'a str>) {
    match value {
        Value::Table(table) => {
            found.extend(table.get("path").and_then(Value::as_str));
            table.values().for_each(|value| named(value, found));
        }
        Value::Array(list) => list.iter().for_each(|value| named(value, found)),
        _ => {}
    }
}

/// The directories with a package in or below this one.
fn below(directory: &Path) -> Result<Vec<PathBuf>> {
    let (mut found, mut todo) = (Vec::new(), vec![directory.to_path_buf()]);
    while let Some(directory) = todo.pop() {
        for entry in std::fs::read_dir(&directory)? {
            let entry = entry?;
            let name = entry.file_name();
            let hidden = name.as_encoded_bytes().starts_with(b".");
            if entry.file_type()?.is_dir() && !hidden && name != "target" {
                todo.push(entry.path());
            }
        }
        if directory.join(NAME).is_file() {
            found.push(directory);
        }
    }
    Ok(found)
}

impl Manifest {
    fn parse(directory: &Path, text: &str) -> Result<Self> {
        Ok(Self { directory: directory.to_path_buf(), table: text.parse()? })
    }

    /// The manifest in a directory, if there is one.
    pub(crate) fn read(directory: &Path) -> Result<Option<Self>> {
        let path = directory.join(NAME);
        if !path.is_file() {
            return Ok(None);
        }
        let read = || Self::parse(directory, &std::fs::read_to_string(&path)?);
        read().map(Some).with_context(|| format!("reading {}", path.display()))
    }

    /// Every directory that the manifest names with `path`, in any of its tables.
    pub(crate) fn paths(&self) -> Vec<PathBuf> {
        let mut found = Vec::new();
        self.table.get("path").and_then(Value::as_str).into_iter().for_each(|one| found.push(one));
        self.table.values().for_each(|value| named(value, &mut found));
        found.into_iter().map(|path| self.directory.join(path)).collect()
    }

    /// The packages of a workspace. A pattern stands for every package below its fixed part.
    fn members(&self) -> Result<Vec<PathBuf>> {
        let list = table(&self.table, "workspace").and_then(|table| table.get("members"));
        let mut found = Vec::new();
        for member in list.and_then(Value::as_array).into_iter().flatten() {
            let Some(member) = member.as_str() else { continue };
            let is_plain = |part: &&str| !part.contains(['*', '?', '[']);
            let fixed: PathBuf = member.split('/').take_while(is_plain).collect();
            let directory = self.directory.join(fixed);
            if member.split('/').all(|part| is_plain(&part)) {
                found.push(directory);
            } else if directory.is_dir() {
                found.extend(below(&directory)?);
            }
        }
        let real = |path: PathBuf| path.canonicalize().unwrap_or(path);
        Ok(found.into_iter().map(real).collect())
    }

    /// The manifest of the workspace of this package, which can be this one.
    fn workspace(&self) -> Result<Option<Self>> {
        for directory in self.directory.ancestors() {
            let Some(outer) = Self::read(directory)? else { continue };
            if table(&outer.table, "workspace").is_some()
                && (outer.directory == self.directory || outer.members()?.contains(&self.directory))
            {
                return Ok(Some(outer));
            }
        }
        Ok(None)
    }

    /// The packages that Scarb reads from this disk to build this one, and `workspace` for what the
    /// package takes from there.
    fn uses(&self, workspace: Option<&Self>, tests: bool) -> Vec<PathBuf> {
        let mut found = Vec::new();
        let shared = workspace.and_then(|outer| {
            Some((outer, table(table(&outer.table, "workspace")?, "dependencies")?))
        });
        for kind in ["dependencies", "dev-dependencies"].into_iter().take(1 + usize::from(tests)) {
            for (name, one) in table(&self.table, kind).into_iter().flatten() {
                let inherits = one.get("workspace").and_then(Value::as_bool) == Some(true);
                let (from, one) = match shared {
                    Some((outer, shared)) if inherits => (outer, shared.get(name)),
                    _ => (self, Some(one)),
                };
                let path = one.and_then(|one| one.get("path")).and_then(Value::as_str);
                found.extend(path.map(|path| from.directory.join(path)));
            }
        }
        // A patch puts a package from this disk in the place of a downloaded one.
        for outer in [Some(self), workspace].into_iter().flatten() {
            let mut patches = Vec::new();
            if let Some(patch) = outer.table.get("patch") {
                named(patch, &mut patches);
            }
            found.extend(patches.into_iter().map(|path| outer.directory.join(path)));
        }
        found
    }
}

/// Packages of one build, and the workspaces that they belong to.
#[derive(Debug, Default)]
pub(crate) struct Closure {
    pub(crate) packages: BTreeSet<PathBuf>,
    pub(crate) workspaces: BTreeSet<PathBuf>,
}

/// These packages and all that they use by a path. Below `root` are the tested ones, whose tests can
/// use more. If `root` is only a workspace, each of its packages is tested.
pub(crate) fn closure(root: &Path, start: impl Iterator<Item = PathBuf>) -> Result<Closure> {
    let mut out = Closure::default();
    let mut todo: Vec<(PathBuf, bool)> = start.map(|path| (path, true)).collect();
    if let Some(manifest) =
        Manifest::read(root)?.filter(|manifest| !manifest.table.contains_key("package"))
    {
        todo.extend(manifest.members()?.into_iter().map(|path| (path, true)));
    }
    for (path, tests) in &mut todo {
        *tests = path.starts_with(root);
    }
    // A package can come first as a dependency and then as a tested one.
    let mut seen = BTreeSet::new();
    while let Some((directory, tests)) = todo.pop() {
        if !seen.insert((directory.clone(), tests)) {
            continue;
        }
        if let Some(manifest) = Manifest::read(&directory)? {
            let workspace = manifest.workspace()?;
            for path in manifest.uses(workspace.as_ref(), tests) {
                let real = path.canonicalize().ok().filter(|path| path.join(NAME).is_file());
                ensure!(
                    real.is_some(),
                    "{} names the package {}, which is not there",
                    directory.join(NAME).display(),
                    path.display()
                );
                todo.extend(real.map(|path| (path, false)));
            }
            out.workspaces.extend(workspace.map(|workspace| workspace.directory));
        }
        out.packages.insert(directory);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    #[test]
    fn every_form_of_a_path_counts() -> Result<()> {
        let text = r#"
[dependencies]
a = { path = "../a" }
# b = { path = "../b" }
c = { path = '../c' } # path = "../d"
e.path = "../e#1"
f = { version = "1", "path" = "../\u0066" }
source-path = "src/x.cairo"
[dependencies.g]
path = '''../g'''
[[tool.x]]
path = "h"
"#;
        let paths = Manifest::parse(Path::new("/w"), text)?.paths();
        let expected = ["../a", "../c", "../e#1", "../f", "../g", "h"];
        let expected: Vec<PathBuf> =
            expected.iter().map(|path| Path::new("/w").join(path)).collect();
        assert_eq!(paths, expected);
        Ok(())
    }

    #[test]
    fn a_build_uses_all_packages_on_the_way() -> Result<()> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let base = scratch.path("").canonicalize()?;
        let write = |name: &str, text: &str| -> Result<()> {
            std::fs::create_dir_all(base.join(name))?;
            Ok(std::fs::write(base.join(name).join(NAME), text)?)
        };
        write(
            "work",
            "[workspace]\nmembers = ['crates/*']\n[workspace.dependencies]\nb = { path = '../b' }\nz.path = '../z'\n",
        )?;
        write(
            "work/crates/a",
            "[package]\n[dependencies]\nb.workspace = true\n[dev-dependencies]\nd = { path = '../../../d' }\n",
        )?;
        write("work/other", "[package]\n[dependencies]\nz = { path = '../../z' }\n")?;
        write(
            "b",
            "[package]\n[dependencies]\nc = { path = '../c' }\n[dev-dependencies]\nz = { path = '../z' }\n",
        )?;
        // The two use each other.
        write("c", "[package]\n[dependencies]\nb = { path = '../b' }\n")?;
        for name in ["d", "z"] {
            write(name, "[package]\n")?;
        }
        let used = |root: &str| -> Result<(Vec<String>, usize)> {
            let root = base.join(root);
            let found = closure(&root, std::iter::once(root.clone()))?;
            let name = |path: &PathBuf| path.strip_prefix(&base).map(|p| p.display().to_string());
            let names = found.packages.iter().map(name).collect::<Result<_, _>>()?;
            Ok((names, found.workspaces.len()))
        };
        let names = |list: &[&str]| list.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert_eq!(used("work/crates/a")?, (names(&["b", "c", "d", "work/crates/a"]), 1));
        assert_eq!(used("work")?, (names(&["b", "c", "d", "work", "work/crates/a"]), 1));
        assert_eq!(used("work/other")?, (names(&["work/other", "z"]), 0));
        std::fs::remove_dir_all(base.join("c"))?;
        let error = used("work").expect_err("a package is gone").to_string();
        assert!(error.contains("which is not there"), "{error}");
        Ok(())
    }
}
