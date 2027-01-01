//! Syntax trees of the source files, from the parser of the official compiler.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;

use anyhow::{Context, Result, ensure};
use serde::Deserialize;

use crate::{process, scratch::Scratch};

const FORMAT: &str = "hc-meta/syntax/v1";

/// Index of a node in its tree.
pub(super) type Node = usize;

/// `[kind, start, end, children]` in preorder.
type Row = (usize, usize, usize, usize);

#[derive(Debug, Deserialize)]
struct Output {
    format: String,
    kinds: Vec<String>,
    files: Vec<Parsed>,
}

#[derive(Debug, Deserialize)]
struct Parsed {
    broken: bool,
    nodes: Vec<Row>,
}

#[derive(Debug)]
struct Item {
    kind: usize,
    start: usize,
    end: usize,
    parent: Option<Node>,
    children: Vec<Node>,
}

#[derive(Debug)]
pub(super) struct Tree {
    pub(super) text: String,
    pub(super) broken: bool,
    kinds: Rc<Vec<String>>,
    items: Vec<Item>,
    starts: Vec<usize>,
    ascii: bool,
}

/// What an expression does at its top.
#[derive(Clone, Debug)]
pub(super) enum View {
    /// `object.name(args)`
    Method {
        object: Node,
        call: Node,
    },
    /// `object.name`
    Field {
        object: Node,
        name: Node,
    },
    /// `path(args)`
    Call {
        call: Node,
    },
    /// A path with one part.
    Name,
    Other,
}

impl Tree {
    fn new(text: String, parsed: Parsed, kinds: &Rc<Vec<String>>) -> Result<Self> {
        let mut items: Vec<Item> = Vec::with_capacity(parsed.nodes.len());
        let mut open: Vec<(Node, usize)> = Vec::new();
        for (at, (kind, start, end, children)) in parsed.nodes.into_iter().enumerate() {
            ensure!(kind < kinds.len(), "a node has no kind");
            ensure!(text.get(start..end).is_some(), "a node is outside of its file");
            let parent = open.last().map(|&(node, _)| node);
            if let Some((node, left)) = open.last_mut() {
                items[*node].children.push(at);
                *left -= 1;
            }
            while open.last().is_some_and(|&(_, left)| left == 0) {
                open.pop();
            }
            if children > 0 {
                open.push((at, children));
            }
            items.push(Item { kind, start, end, parent, children: Vec::new() });
        }
        ensure!(open.is_empty(), "a syntax tree is incomplete");
        let mut starts = vec![0];
        starts.extend(text.match_indices('\n').map(|(at, _)| at + 1));
        Ok(Self {
            ascii: text.is_ascii(),
            text,
            broken: parsed.broken,
            kinds: Rc::clone(kinds),
            items,
            starts,
        })
    }

    pub(super) fn len(&self) -> usize {
        self.items.len()
    }

    pub(super) fn kind(&self, node: Node) -> &str {
        &self.kinds[self.items[node].kind]
    }

    pub(super) fn is(&self, node: Node, kind: &str) -> bool {
        self.kind(node) == kind
    }

    pub(super) fn range(&self, node: Node) -> (usize, usize) {
        (self.items[node].start, self.items[node].end)
    }

    pub(super) fn text(&self, node: Node) -> &str {
        let (start, end) = self.range(node);
        &self.text[start..end]
    }

    pub(super) fn children(&self, node: Node) -> &[Node] {
        &self.items[node].children
    }

    pub(super) fn parent(&self, node: Node) -> Option<Node> {
        self.items[node].parent
    }

    /// The nodes around a node, the closest first.
    pub(super) fn around(&self, node: Node) -> impl Iterator<Item = Node> + '_ {
        std::iter::successors(self.parent(node), |&node| self.parent(node))
    }

    pub(super) fn child(&self, node: Node, kind: &str) -> Option<Node> {
        self.children(node).iter().copied().find(|&child| self.is(child, kind))
    }

    /// The node and all that it contains, in the order of the text.
    pub(super) fn inside(&self, node: Node) -> impl Iterator<Item = Node> + '_ {
        let end = self.items[node].end;
        (node..self.len()).take_while(move |&at| at == node || self.items[at].start < end)
    }

    fn is_leaf(&self, node: Node) -> bool {
        self.children(node).is_empty()
    }

    /// The text without white space and comments. Two equal texts are the same tokens.
    pub(super) fn tokens(&self, node: Node) -> String {
        let mut out = String::new();
        for leaf in self.inside(node).filter(|&n| self.is_leaf(n)) {
            if out.ends_with(|c: char| c.is_alphanumeric() || c == '_')
                && self.text(leaf).starts_with(|c: char| c.is_alphanumeric() || c == '_')
            {
                out.push(' ');
            }
            out.push_str(self.text(leaf));
        }
        out
    }

    /// All identifiers in a node.
    pub(super) fn identifiers(&self, node: Node) -> impl Iterator<Item = &str> + '_ {
        self.inside(node).filter(|&n| self.is(n, "TerminalIdentifier")).map(|n| self.text(n))
    }

    /// The line of an offset. Lines start at 1.
    pub(super) fn line(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }

    pub(super) fn line_of(&self, node: Node) -> usize {
        self.line(self.items[node].start)
    }

    /// The offset of a line, and of a column in characters.
    pub(super) fn offset(&self, line: usize, column: usize) -> Option<usize> {
        let start = *self.starts.get(line.checked_sub(1)?)?;
        // A generated permutation may occupy a single very long line. Avoid
        // walking its prefix again for every statement and candidate.
        if self.ascii {
            return (column <= self.text.len() - start).then(|| start + column);
        }
        let rest = &self.text[start..];
        rest.char_indices()
            .map(|(at, _)| at)
            .chain([rest.len()])
            .nth(column)
            .map(|column| start + column)
    }

    /// The white space before the first character of the line that a node starts on.
    pub(super) fn indent(&self, node: Node) -> &str {
        let start = self.starts[self.line_of(node) - 1];
        let line = &self.text[start..];
        &line[..line.len() - line.trim_start_matches([' ', '\t']).len()]
    }

    pub(super) fn view(&self, node: Node) -> View {
        match (self.kind(node), self.children(node)) {
            ("ExprBinary", &[object, dot, right]) if self.is(dot, "TerminalDot") => {
                match self.kind(right) {
                    "ExprFunctionCall" => View::Method { object, call: right },
                    "ExprPath" => View::Field { object, name: right },
                    _ => View::Other,
                }
            }
            ("ExprFunctionCall", _) => View::Call { call: node },
            ("ExprPath", _) if self.segments(node).len() == 1 => View::Name,
            _ => View::Other,
        }
    }

    /// The names of a path, without generic arguments.
    pub(super) fn segments(&self, path: Node) -> Vec<&str> {
        let inner = self.child(path, "ExprPathInner").unwrap_or(path);
        self.children(inner)
            .iter()
            .filter_map(|&segment| self.child(segment, "TerminalIdentifier"))
            .map(|name| self.text(name))
            .collect()
    }

    /// The path of a call.
    pub(super) fn callee(&self, call: Node) -> Vec<&str> {
        self.child(call, "ExprPath").map(|path| self.segments(path)).unwrap_or_default()
    }

    /// The arguments of a call: is it a `ref`, and the value.
    pub(super) fn args(&self, call: Node) -> Vec<(bool, Node)> {
        let list = self.child(call, "ArgListParenthesized");
        let Some(list) = list.and_then(|list| self.child(list, "ArgList")) else {
            return Vec::new();
        };
        let args = self.children(list).iter().copied().filter(|&arg| self.is(arg, "Arg"));
        args.filter_map(|arg| {
            let by_ref = self.child(arg, "ModifierList").is_some();
            let clause = *self.children(arg).last()?;
            Some((by_ref, *self.children(clause).last()?))
        })
        .collect()
    }

    /// The variable at the start of `a.b.c`.
    pub(super) fn root(&self, mut node: Node) -> Option<&str> {
        loop {
            node = match (self.view(node), self.kind(node)) {
                (View::Method { object, .. } | View::Field { object, .. }, _) => object,
                (View::Name, _) => return Some(self.text(node)),
                (_, "ExprParenthesized" | "ExprUnary") => *self.children(node).get(1)?,
                (_, "ExprIndexed") => *self.children(node).first()?,
                _ => return None,
            };
        }
    }

    /// The names that a pattern binds. In a path only the variant can come first.
    pub(super) fn bound(&self, pattern: Node) -> Vec<&str> {
        let mut names = Vec::new();
        for node in self.inside(pattern) {
            let name = match self.kind(node) {
                "PatternIdentifier" | "PatternStructParamWithExpr" => {
                    self.child(node, "TerminalIdentifier")
                }
                "ExprPath" if self.segments(node).len() == 1 => Some(node),
                _ => None,
            };
            names.extend(name.map(|name| self.text(name)));
        }
        names
    }
}

impl Tree {
    /// Every variable that is declared inside of a node, once for each declaration.
    pub(super) fn declared(&self, node: Node) -> Vec<&str> {
        let mut names = Vec::new();
        for at in self.inside(node) {
            let children = self.children(at);
            let pattern = match self.kind(at) {
                "StatementLet" => {
                    let word = children.iter().position(|&child| self.is(child, "TerminalLet"));
                    word.and_then(|word| children.get(word + 1).copied())
                }
                "ExprFor" => children.get(1).copied(),
                "PatternListOr" => Some(at),
                "Param" => self.child(at, "TerminalIdentifier"),
                _ => None,
            };
            match pattern {
                Some(name) if self.is(name, "TerminalIdentifier") => names.push(self.text(name)),
                Some(pattern) => names.extend(self.bound(pattern)),
                None => {}
            }
        }
        names
    }
}

/// Parse the files with `hc-oracle`.
pub(super) fn parse(paths: &[PathBuf]) -> Result<Vec<Tree>> {
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let (list, output) = (scratch.path("files.json"), scratch.path("syntax.json"));
    std::fs::write(&list, serde_json::to_vec(paths)?)?;
    let mut command = Command::new(crate::oracle());
    command.arg("syntax").arg(&list).arg("-o").arg(&output);
    let run = process::output(&mut command).context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        run.status.success(),
        "hc-oracle cannot read the source files: {}",
        String::from_utf8_lossy(&run.stderr).trim()
    );
    read(&output, paths)
}

/// A function in a source file.
pub(in crate::gas) struct Function {
    pub(in crate::gas) name: String,
    /// The first and the last line, with the attributes.
    pub(in crate::gas) lines: (usize, usize),
}

/// The functions with a body in each file. The inner one of two comes later.
pub(in crate::gas) fn functions(paths: &[PathBuf]) -> Result<Vec<Vec<Function>>> {
    let of = |tree: &Tree| {
        let found = (0..tree.len()).filter(|&node| tree.is(node, "FunctionWithBody"));
        let read = |node| {
            let name =
                tree.child(tree.child(node, "FunctionDeclaration")?, "TerminalIdentifier")?;
            let end = tree.line(tree.range(node).1);
            Some(Function { name: tree.text(name).into(), lines: (tree.line_of(node), end) })
        };
        found.filter_map(read).collect()
    };
    Ok(parse(paths)?.iter().map(of).collect())
}

fn read(output: &Path, paths: &[PathBuf]) -> Result<Vec<Tree>> {
    let output: Output =
        serde_json::from_slice(&std::fs::read(output)?).context("reading the syntax trees")?;
    ensure!(
        output.format == FORMAT && output.files.len() == paths.len(),
        "hc-oracle wrote {} and not {FORMAT}. Build both programs together",
        output.format
    );
    let kinds = Rc::new(output.kinds);
    let files = paths.iter().zip(output.files);
    files
        .map(|(path, parsed)| {
            let text = std::fs::read_to_string(path)?;
            Tree::new(text, parsed, &kinds).with_context(|| format!("reading {}", path.display()))
        })
        .collect()
}
