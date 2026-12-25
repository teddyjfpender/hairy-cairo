//! Find the files of a program from its text alone.
//!
//! The front end also says which files it read. That list decides nothing: it must fit this one.

use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result};

use super::place::File;
use super::unit::display;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Token<'a> {
    Word(&'a str),
    /// The contents of a string in single or double quotes.
    Text(&'a str),
    Sign(char),
}

fn tokens(text: &str) -> Vec<Token<'_>> {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let (mut rest, mut found) = (text, Vec::new());
    while let Some(c) = rest.chars().next() {
        let size = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if c == '"' || c == '\'' {
            // After a backslash the next character belongs to the string.
            let mut escaped = false;
            let end = rest.char_indices().skip(1).find(|&(_, x)| {
                let last = x == c && !escaped;
                escaped = x == '\\' && !escaped;
                last
            });
            let end = end.map_or(rest.len(), |(n, _)| n);
            found.push(Token::Text(&rest[1..end]));
            rest.len().min(end + 1)
        } else if word(c) {
            let end = rest.find(|x| !word(x)).unwrap_or(rest.len());
            found.push(Token::Word(&rest[..end]));
            end
        } else {
            if !c.is_whitespace() {
                found.push(Token::Sign(c));
            }
            c.len_utf8()
        };
        rest = &rest[size..];
    }
    found
}

/// A line `mod NAME;`, with the modules around it and the text in `#[path("...")]`.
struct Declared<'a> {
    around: Vec<&'a str>,
    name: &'a str,
    path: Option<&'a str>,
}

fn declared(text: &str) -> Vec<Declared<'_>> {
    use Token::{Sign, Text, Word};
    let all = tokens(text);
    let (mut rest, mut found) = (all.as_slice(), Vec::new());
    // The open braces, with the name if a brace belongs to a module.
    let mut open: Vec<Option<&str>> = Vec::new();
    let mut path = None;
    while let Some(first) = rest.first() {
        let size = match rest {
            [Sign('#'), Sign('['), Word("path"), Sign('('), Text(text), ..] => {
                path = Some(*text);
                5
            }
            [Word("mod"), Word(name), Sign(';'), ..] => {
                let around = open.iter().flatten().copied().collect();
                found.push(Declared { around, name, path: path.take() });
                3
            }
            [Word("mod"), Word(name), Sign('{'), ..] => {
                open.push(Some(name));
                path = None;
                3
            }
            _ => {
                match first {
                    Sign('{') => open.push(None),
                    Sign('}') => drop(open.pop()),
                    _ => {}
                }
                if matches!(first, Sign(';' | '{' | '}')) {
                    path = None;
                }
                1
            }
        };
        rest = &rest[size..];
    }
    found
}

/// Follow a path without asking the disk, because a directory in it need not exist.
fn follow(base: &Path, path: &str) -> PathBuf {
    let mut full = base.to_path_buf();
    for part in Path::new(path).components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => drop(full.pop()),
            _ => full.push(part),
        }
    }
    full
}

/// Whether the text has an attribute that starts with this path, such as `#[executable]`.
pub(super) fn attribute(text: &str, path: &str) -> bool {
    let wanted = [&[Token::Sign('#'), Token::Sign('[')], tokens(path).as_slice()].concat();
    tokens(text).windows(wanted.len()).any(|w| w == wanted)
}

/// A directory on the disk, and the same one below the first file of the crate, as the module system
/// names it.
#[derive(Clone)]
struct Dir {
    disk: PathBuf,
    mount: PathBuf,
}

impl Dir {
    fn push(&mut self, name: &str) {
        self.disk.push(name);
        self.mount.push(name);
    }
}

/// A file with its place in the tree. The files of its modules are in `dir`. A path in an attribute
/// starts at `base`.
struct Node {
    path: PathBuf,
    mount: PathBuf,
    module: String,
    base: Dir,
    dir: Dir,
    parents: Vec<PathBuf>,
}

/// Read the first file of a crate and every file that its `mod` lines reach, also one that an
/// attribute such as `#[cfg(test)]` switches off. The front end reports a file that is missing.
pub(super) fn read(krate: &str, main: &Path, typed: &Path) -> Result<Vec<(PathBuf, File)>> {
    let disk = main.parent().context("missing directory")?.to_path_buf();
    let dir = Dir { disk, mount: PathBuf::new() };
    let mut open = vec![Node {
        path: main.to_path_buf(),
        mount: PathBuf::from("lib.cairo"),
        module: krate.to_owned(),
        base: dir.clone(),
        dir,
        parents: Vec::new(),
    }];
    let mut files: Vec<(PathBuf, File)> = Vec::new();
    while let Some(node) = open.pop() {
        let text = std::fs::read_to_string(&node.path)
            .with_context(|| format!("reading {}", node.path.display()))?;
        let mut parents = node.parents;
        parents.push(node.path.clone());
        for item in declared(&text) {
            let (mut module, mut base, mut dir) =
                (node.module.clone(), node.base.clone(), node.dir.clone());
            for name in item.around {
                module = format!("{module}::{name}");
                base.clone_from(&dir);
                dir.push(name);
            }
            let (path, mount) = item.path.map_or_else(
                || {
                    let file = format!("{}.cairo", item.name);
                    (dir.disk.join(&file), dir.mount.join(file))
                },
                |path| (follow(&base.disk, path), base.mount.join(path)),
            );
            let Ok(path) = path.canonicalize() else { continue };
            // A module inside itself is an error of the program.
            if !parents.contains(&path) {
                let module = format!("{module}::{}", item.name);
                let mut below = dir.clone();
                below.push(item.name);
                let parents = parents.clone();
                open.push(Node { path, mount, module, base: dir, dir: below, parents });
            }
        }
        if let Some((_, known)) = files.iter_mut().find(|(path, _)| *path == node.path) {
            known.mounts.push(node.mount);
        } else {
            let name = display(&node.path, typed);
            let mounts = vec![node.mount];
            files.push((node.path, File { name, module: node.module, text, mounts }));
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    #[test]
    fn only_a_declaration_counts() {
        let names = |text| {
            let row = |d: Declared<'_>| (d.around.join("/"), d.name.to_owned());
            declared(text).into_iter().map(row).collect::<Vec<_>>()
        };
        let one = |around: &str, name: &str| vec![(around.to_owned(), name.to_owned())];
        for text in [
            "",
            "// mod a;",
            "fn f() { let _ = \"mod a;\"; let _ = 'mod a;'; }",
            "fn f() { let _ = \"\\\" mod a;\"; }",
            "mod a { fn g() {} }",
            "fn mod_a() {} // \" \n // ' mod a;",
            "use x::mode;",
        ] {
            assert_eq!(names(text), [], "{text}");
        }
        assert_eq!(names("pub mod a ;"), one("", "a"));
        assert_eq!(names("#[cfg(test)]\npub(crate) mod // \"\n a;"), one("", "a"));
        assert_eq!(names("mod x { fn f() { { } } mod y { mod a; } }"), one("x/y", "a"));
        assert_eq!(names("mod x { } trait T { } mod a;"), one("", "a"));
        assert_eq!(names("fn f() { let _ = \"\\\\\"; } mod a;"), one("", "a"));
    }

    #[test]
    fn an_attribute_belongs_to_the_next_declaration() {
        let paths =
            |text| declared(text).iter().map(|d| d.path.map(str::to_owned)).collect::<Vec<_>>();
        assert_eq!(paths("#[path(\"z.cairo\")] pub mod a; mod b;"), [Some("z.cairo".into()), None]);
        assert_eq!(paths("#[path(\"z.cairo\")] mod a {} mod b;"), [None]);
    }

    #[test]
    fn attributes() {
        let executable = |text| attribute(text, "executable");
        assert!(executable("#[ executable ]\nfn main() {}"));
        assert!(executable("#[executable(x)] fn main() {}"));
        for path in ["starknet", "starknet::contract"] {
            assert!(attribute("#[starknet::contract] mod c {}", path));
        }
        assert!(!attribute("#[starknet::interface] trait T<X> {}", "starknet::contract"));
        for text in
            ["// #[executable]", "fn f() { let _ = \"#[executable]\"; }", "fn executable() {}"]
        {
            assert!(!executable(text), "{text}");
        }
    }

    #[test]
    fn files_and_module_names() {
        let work = Scratch::new(&std::env::temp_dir()).expect("a directory");
        let root = work.path("").canonicalize().expect("a path");
        let write = |name: &str, text: &str| {
            let path = root.join(name);
            std::fs::create_dir_all(path.parent().expect("a parent")).expect("a directory");
            std::fs::write(path, text).expect("a file");
        };
        write("lib.cairo", "mod b;\nmod i { mod c; #[path(\"o/z.cairo\")] mod d; }\nmod gone;\n");
        write(
            "b.cairo",
            "mod e; #[path(\"./i/../o/y.cairo\")] mod f; #[path(\"lib.cairo\")] mod g;",
        );
        for name in ["b/e.cairo", "i/c.cairo", "o/y.cairo", "o/z.cairo", "stray.cairo"] {
            write(name, "");
        }
        let main = root.join("lib.cairo");
        let files = read("p", &main, &root).expect("a program");
        let row = |(path, file): &(PathBuf, File)| {
            let name = path.strip_prefix(&root).expect("a file of the program").display();
            let mounts: Vec<_> =
                file.mounts.iter().map(|path| path.display().to_string()).collect();
            format!("{name} {} {}", file.module, mounts.join(" "))
        };
        let mut rows: Vec<String> = files.iter().map(row).collect();
        rows.sort();
        assert_eq!(
            rows,
            [
                "b.cairo p::b b.cairo",
                "b/e.cairo p::b::e b/e.cairo",
                "i/c.cairo p::i::c i/c.cairo",
                "lib.cairo p lib.cairo",
                "o/y.cairo p::b::f ./i/../o/y.cairo",
                "o/z.cairo p::i::d o/z.cairo",
            ]
        );
    }
}
