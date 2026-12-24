//! The shape of Cairo source files (`hc-meta/outline/v1`), for `hc gas diff`.
//!
//! The tree comes from the pinned upstream parser. Line numbers start at 1. A comment or a change
//! of white space does not change `code`, the tokens of each line.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context, Result};
use cairo_lang_parser::utils::SimpleParserDatabase;
use cairo_lang_syntax::node::SyntaxNode;
use cairo_lang_syntax::node::kind::SyntaxKind as K;
use serde::Serialize;
use serde_json::{Value, json};

/// Format tag of [`outlines`].
pub const OUTLINE_FORMAT: &str = "hc-meta/outline/v1";

/// First and last line.
type Lines = (usize, usize);

/// A declaration. `parent` is the struct or enum of a member.
#[derive(Debug, Serialize)]
struct Item {
    kind: &'static str,
    name: String,
    /// The declaration with its attributes.
    lines: Lines,
    /// Where the declaration begins after its attributes.
    start: usize,
    parent: Option<String>,
    /// The function that contains this parameter or local variable.
    scope: Option<Lines>,
}

/// A condition, a loop head or the scrutinee of a match, and the lines that it decides about.
#[derive(Debug, Serialize)]
struct Choice {
    head: Lines,
    body: Lines,
}

#[derive(Debug, Default, Serialize)]
struct Outline {
    /// Tokens of each line that has any.
    code: BTreeMap<usize, Vec<String>>,
    /// Identifiers of each line.
    names: BTreeMap<usize, Vec<String>>,
    items: Vec<Item>,
    choices: Vec<Choice>,
    /// Statements without an inner block, and other pieces that change as one.
    units: Vec<Lines>,
    /// The parser reported an error, so parts can be missing.
    broken: bool,
}

struct Walk<'a> {
    db: &'a SimpleParserDatabase,
    starts: Vec<usize>,
    out: Outline,
}

#[derive(Clone, Default)]
struct Place {
    parent: Option<String>,
    scope: Option<Lines>,
}

impl<'a> Walk<'a> {
    fn line(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }

    fn lines(&self, node: SyntaxNode<'a>) -> Lines {
        let span = node.span_without_trivia(self.db);
        let (start, end) = (span.start.as_u32() as usize, span.end.as_u32() as usize);
        (self.line(start), self.line(end.saturating_sub(1).max(start)))
    }

    fn child(&self, node: SyntaxNode<'a>, kind: K) -> Option<SyntaxNode<'a>> {
        node.get_children(self.db).iter().copied().find(|child| child.kind(self.db) == kind)
    }

    /// The first identifier among the children, or inside a declaration or a pattern.
    fn name(&self, node: SyntaxNode<'a>) -> Option<String> {
        for child in node.get_children(self.db) {
            match child.kind(self.db) {
                K::TerminalIdentifier => {
                    return Some(child.get_text_without_trivia(self.db).long(self.db).to_string());
                }
                K::FunctionDeclaration | K::PatternIdentifier => return self.name(*child),
                _ => {}
            }
        }
        None
    }

    /// The variables that a `let` binds. A type in a pattern begins with a capital letter.
    fn variables(&mut self, node: SyntaxNode<'a>, at: &Place) {
        let children = node.get_children(self.db);
        let Some(at_let) = children.iter().position(|c| c.kind(self.db) == K::TerminalLet) else {
            return;
        };
        let names: Vec<String> = children[at_let + 1]
            .descendants(self.db)
            .filter(|n| n.kind(self.db) == K::TerminalIdentifier)
            .map(|n| n.get_text_without_trivia(self.db).long(self.db).to_string())
            .filter(|name| name.starts_with(|c: char| c.is_ascii_lowercase()))
            .collect();
        let lines = self.lines(node);
        for name in names {
            let (parent, scope) = (None, at.scope);
            self.out.items.push(Item { kind: "let", name, lines, start: lines.0, parent, scope });
        }
    }

    fn item(&mut self, kind: &'static str, node: SyntaxNode<'a>, at: &Place) {
        let Some(name) = self.name(node) else { return };
        let lines = self.lines(node);
        // The attributes come first, and an empty list has no place of its own.
        let start = node
            .get_children(self.db)
            .iter()
            .find(|child| {
                let span = child.span_without_trivia(self.db);
                child.kind(self.db) != K::AttributeList && span.start != span.end
            })
            .map_or(lines.0, |child| self.lines(*child).0);
        self.out.items.push(Item {
            kind,
            name,
            lines,
            start,
            parent: at.parent.clone(),
            scope: at.scope,
        });
    }

    fn has_block(&self, node: SyntaxNode<'a>) -> bool {
        node.descendants(self.db).any(|n| n.kind(self.db) == K::ExprBlock)
    }

    fn choice(&mut self, node: SyntaxNode<'a>) {
        let children = node.get_children(self.db);
        let body = children
            .iter()
            .position(|child| matches!(child.kind(self.db), K::ExprBlock | K::MatchArms));
        let Some(body) = body else { return };
        let head = (self.lines(node).0, self.lines(children[body - 1]).1);
        // An else belongs to the choice: the condition decides about it too.
        let last = self.lines(children[children.len() - 1]).1.max(self.lines(node).1);
        self.out.choices.push(Choice { head, body: (self.lines(children[body]).0, last) });
        self.out.units.push(head);
    }

    fn token(&mut self, node: SyntaxNode<'a>) {
        let text = node.get_text_without_trivia(self.db).long(self.db).to_string();
        if text.is_empty() {
            return;
        }
        let line = self.lines(node).0;
        if node.kind(self.db) == K::TerminalIdentifier {
            self.out.names.entry(line).or_default().push(text.clone());
        }
        self.out.code.entry(line).or_default().push(text);
    }

    fn visit(&mut self, node: SyntaxNode<'a>, at: &Place) {
        let kind = node.kind(self.db);
        if kind.is_terminal() {
            self.token(node);
            return;
        }
        let mut inner = at.clone();
        match kind {
            K::FunctionWithBody | K::TraitItemFunction => {
                self.item("function", node, at);
                inner.scope = Some(self.lines(node));
                if let Some(signature) = self.child(node, K::FunctionDeclaration) {
                    let lines = self.lines(signature);
                    self.out.units.push(lines);
                }
            }
            K::ItemStruct | K::ItemEnum => {
                self.item(if kind == K::ItemStruct { "struct" } else { "enum" }, node, at);
                inner.parent = self.name(node);
            }
            K::Member | K::Variant => {
                self.item("member", node, at);
                let lines = self.lines(node);
                self.out.units.push(lines);
            }
            K::ItemConstant => self.item("const", node, at),
            K::ItemTypeAlias => self.item("type", node, at),
            K::ItemImpl => self.item("impl", node, at),
            K::ItemTrait => self.item("trait", node, at),
            K::ItemModule => self.item("module", node, at),
            K::Param => self.item("param", node, at),
            K::StatementLet => self.variables(node, at),
            K::ExprIf | K::ExprWhile | K::ExprFor | K::ExprMatch => self.choice(node),
            _ => {}
        }
        if matches!(
            kind,
            K::StatementLet
                | K::StatementExpr
                | K::StatementReturn
                | K::StatementBreak
                | K::ItemConstant
                | K::ItemTypeAlias
                | K::Attribute
        ) && !self.has_block(node)
        {
            let lines = self.lines(node);
            self.out.units.push(lines);
        }
        for child in node.get_children(self.db) {
            self.visit(*child, &inner);
        }
    }
}

fn outline(source: &str) -> Outline {
    let db = SimpleParserDatabase::default();
    let (root, diagnostics) = db.parse_virtual_with_diagnostics(source);
    let mut starts = vec![0];
    starts.extend(source.match_indices('\n').map(|(at, _)| at + 1));
    let mut walk = Walk { db: &db, starts, out: Outline::default() };
    walk.visit(root, &Place::default());
    let mut out = walk.out;
    out.broken = diagnostics.check_error_free().is_err();
    out
}

/// The outlines of the files, in the order of `paths`.
pub fn outlines(paths: &[PathBuf]) -> Result<Value> {
    let files = paths
        .iter()
        .map(|path| {
            let source = std::fs::read_to_string(path)
                .with_context(|| format!("reading {}", path.display()))?;
            Ok(outline(&source))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(json!({ "format": OUTLINE_FORMAT, "files": files }))
}

#[cfg(test)]
mod tests {
    use super::outline;

    const SOURCE: &str = "// note
#[inline(never)]
fn pay(x: u32) -> u32 {
    let fee =
        x / 100; // one percent
    if fee > 3 {
        fee
    } else {
        0
    }
}
struct Pool {
    #[key]
    owner: felt252,
}
";

    #[test]
    fn finds_functions_statements_and_choices() {
        let out = outline(SOURCE);
        assert!(!out.broken);
        let items: Vec<_> =
            out.items.iter().map(|i| (i.kind, i.name.as_str(), i.lines, i.start)).collect();
        assert_eq!(
            items,
            [
                ("function", "pay", (2, 11), 3),
                ("param", "x", (3, 3), 3),
                ("let", "fee", (4, 5), 4),
                ("struct", "Pool", (12, 15), 12),
                ("member", "owner", (13, 14), 14),
            ]
        );
        assert_eq!(out.items[1].scope, Some((2, 11)));
        assert_eq!(out.items[2].scope, Some((2, 11)));
        assert_eq!(out.items[4].parent.as_deref(), Some("Pool"));
        assert_eq!(out.choices.len(), 1);
        assert_eq!((out.choices[0].head, out.choices[0].body), ((6, 6), (6, 10)));
        assert!(out.units.contains(&(4, 5)));
        assert_eq!(out.code[&5], ["x", "/", "100", ";"]);
        assert!(!out.code.contains_key(&1));
    }

    #[test]
    fn reports_a_broken_file() {
        assert!(outline("fn (").broken);
    }
}
